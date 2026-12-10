//! Multiple Constant Multiplication (MCM) synthesis with 0-cost `SHL` and 1-cost `ADD`/`SUB`.
//!
//! Model:
//! - Initial register `r_0 = 1` (representing `1 * x`).
//! - Each operation computes `r_t = (r_a << sa) + sign * (r_b << sb)` with
//!   `0 <= sa, sb <= max_shift` and `sign in {+1, -1}` (cost = 1).
//! - Each output computes `target = ±(r_j << s)` or `0` (cost = 0).
//!
//! Algorithm:
//! 1. Canonicalize every non-zero target `t` to its positive odd fundamental `|t| >> tz(|t|)`.
//! 2. Fast pure-integer `Hcub`-style cumulative-benefit heuristic with CSD fallback for a
//!    guaranteed valid strictly-left-shift upper bound `ub`.
//! 3. Exact iterative-deepening branch-and-bound with optimality-preserving target absorption,
//!    exact Meet-In-The-Middle backward-1 intersection when `budget == rem.len() + 1`, and an
//!    uncapped `A`-op relaxation lower-bound proof so `proved_optimal = true` is only set when
//!    mathematically certified.

use rustc_hash::{FxHashMap, FxHashSet};

use super::{McmCircuit, McmOp, McmOutput};

/// Internal gate description before indexing into `McmOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RawOp {
    lhs_val: i64,
    lhs_shift: u32,
    rhs_val: i64,
    rhs_shift: u32,
    sign: i8,
    value: i64,
}

impl RawOp {
    #[inline]
    fn new(lhs_val: i64, lhs_shift: u32, rhs_val: i64, rhs_shift: u32, sign: i8, value: i64) -> Self {
        Self { lhs_val, lhs_shift, rhs_val, rhs_shift, sign, value }
    }
}

#[derive(Debug, Clone, Copy)]
struct SearchCfg {
    max_shift: u32,
    val_cap: i64,
}

const MAX_SAFE_SHIFT: u32 = 61;
const EXACT_NODE_BUDGET: usize = 60_000;

#[inline]
fn search_value_cap(max_target: i64, max_shift: u32) -> i64 {
    let shift_cap = max_shift.min(20);
    let base = max_target.max(1) as i128;
    let by_target = base.saturating_mul(16).max(1i128 << (shift_cap + 2));
    by_target.min((i64::MAX / 4) as i128) as i64
}

#[inline]
fn canonicalize_target(t: i64) -> (u64, u32, i8) {
    if t == 0 {
        return (0, 0, 0);
    }
    let abs = t.unsigned_abs();
    let tz = abs.trailing_zeros();
    (abs >> tz, tz, if t < 0 { -1 } else { 1 })
}

#[inline]
fn odd_part_u128(v: u128) -> u128 {
    debug_assert!(v > 0);
    v >> v.trailing_zeros()
}

#[inline]
fn checked_shl_pos(val: i128, shift: u32) -> Option<i128> {
    if shift >= 120 {
        return None;
    }
    let res = val.checked_shl(shift)?;
    if (res >> shift) == val && res > 0 { Some(res) } else { None }
}

/// Attempts to form odd `target > 0` in 1 strictly-left-shift op from `basis`.
fn find_lshift_op_for_target(basis: &[i64], target: i64, max_shift: u32) -> Option<RawOp> {
    let t = target as i128;
    let s_max = max_shift.min(MAX_SAFE_SHIFT);

    for (i, &a_val) in basis.iter().enumerate() {
        let a = a_val as i128;
        for &b_val in &basis[i..] {
            let b = b_val as i128;
            if a + b == t {
                return Some(RawOp::new(a_val, 0, b_val, 0, 1, target));
            }
            if a - b == t {
                return Some(RawOp::new(a_val, 0, b_val, 0, -1, target));
            }
            if b - a == t {
                return Some(RawOp::new(b_val, 0, a_val, 0, -1, target));
            }

            let pairs = if a_val == b_val {
                [(a_val, b_val), (0, 0)]
            } else {
                [(a_val, b_val), (b_val, a_val)]
            };
            for (x_val, y_val) in pairs {
                if x_val == 0 {
                    continue;
                }
                let x = x_val as i128;
                let y = y_val as i128;
                for s in 1..=s_max {
                    let Some(x_sh) = checked_shl_pos(x, s) else { break };
                    if x_sh + y == t {
                        return Some(RawOp::new(x_val, s, y_val, 0, 1, target));
                    }
                    if x_sh - y == t {
                        return Some(RawOp::new(x_val, s, y_val, 0, -1, target));
                    }
                    if y - x_sh == t {
                        return Some(RawOp::new(y_val, 0, x_val, s, -1, target));
                    }
                    if x_sh > t + y {
                        break;
                    }
                }
            }
        }
    }
    None
}

/// Checks if odd `target > 0` is reachable in 1 Voronenko-Püschel A-op (with free right shift).
fn can_make_a_op(basis: &[i64], target: i64, max_shift: u32) -> bool {
    let t = target as u128;
    let s_max = max_shift.min(MAX_SAFE_SHIFT);

    for (i, &a_val) in basis.iter().enumerate() {
        let a = a_val as u128;
        for &b_val in &basis[i..] {
            let b = b_val as u128;
            if odd_part_u128(a + b) == t {
                return true;
            }
            let diff = a.abs_diff(b);
            if diff > 0 && odd_part_u128(diff) == t {
                return true;
            }
            let pairs = if a_val == b_val { [(a, b), (0, 0)] } else { [(a, b), (b, a)] };
            for (x, y) in pairs {
                if x == 0 {
                    continue;
                }
                for s in 1..=s_max {
                    let Some(x_sh) = x.checked_shl(s) else { break };
                    if x_sh + y == t || x_sh.abs_diff(y) == t {
                        return true;
                    }
                    if x_sh > t + y {
                        break;
                    }
                }
            }
        }
    }
    false
}

/// Generates all new odd fundamentals reachable in 1 strictly-left-shift op from `basis`.
fn gen_lshift_succs(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    cfg: SearchCfg,
) -> Vec<(i64, RawOp)> {
    let mut seen: FxHashSet<i64> = FxHashSet::default();
    let mut out: Vec<(i64, RawOp)> = Vec::new();
    let s_max = cfg.max_shift.min(MAX_SAFE_SHIFT);
    let cap = cfg.val_cap as i128;

    let mut try_push = |v: i128, op: RawOp| {
        if v > 1 && v <= cap && (v & 1) == 1 {
            let vi = v as i64;
            if !basis_set.contains(&vi) && seen.insert(vi) {
                out.push((vi, op));
            }
        }
    };

    for (i, &a_val) in basis.iter().enumerate() {
        for &b_val in &basis[i..] {
            let pairs = if a_val == b_val {
                [(a_val, b_val), (0, 0)]
            } else {
                [(a_val, b_val), (b_val, a_val)]
            };
            for (x_val, y_val) in pairs {
                if x_val == 0 {
                    continue;
                }
                let x = x_val as i128;
                let y = y_val as i128;
                for s in 1..=s_max {
                    let Some(x_sh) = checked_shl_pos(x, s) else { break };
                    let sum = x_sh + y;
                    if sum <= cap {
                        try_push(sum, RawOp::new(x_val, s, y_val, 0, 1, sum as i64));
                    }
                    if x_sh > y {
                        let d = x_sh - y;
                        if d <= cap {
                            try_push(d, RawOp::new(x_val, s, y_val, 0, -1, d as i64));
                        }
                    } else if y > x_sh {
                        let d = y - x_sh;
                        if d <= cap {
                            try_push(d, RawOp::new(y_val, 0, x_val, s, -1, d as i64));
                        }
                    }
                    if x_sh > cap + y {
                        break;
                    }
                }
            }
        }
    }

    out.sort_unstable_by_key(|(v, _)| *v);
    out
}

/// Generates all new odd fundamentals reachable in 1 A-op (including free right shift).
fn gen_a_op_succs(basis: &[i64], basis_set: &FxHashSet<i64>, cfg: SearchCfg) -> Vec<i64> {
    let mut seen: FxHashSet<i64> = FxHashSet::default();
    let s_max = cfg.max_shift.min(MAX_SAFE_SHIFT);
    let cap = cfg.val_cap as u128;

    let mut try_push = |v: u128| {
        if v > 1 && v <= cap {
            let vi = v as i64;
            if !basis_set.contains(&vi) {
                seen.insert(vi);
            }
        }
    };

    for (i, &a_val) in basis.iter().enumerate() {
        let a = a_val as u128;
        for &b_val in &basis[i..] {
            let b = b_val as u128;
            try_push(odd_part_u128(a + b));
            let diff = a.abs_diff(b);
            if diff > 0 {
                try_push(odd_part_u128(diff));
            }
            let pairs = if a_val == b_val { [(a, b), (0, 0)] } else { [(a, b), (b, a)] };
            for (x, y) in pairs {
                if x == 0 {
                    continue;
                }
                for s in 1..=s_max {
                    let Some(x_sh) = x.checked_shl(s) else { break };
                    try_push(x_sh + y);
                    let d = x_sh.abs_diff(y);
                    if d > 0 {
                        try_push(d);
                    }
                    if x_sh > cap + y {
                        break;
                    }
                }
            }
        }
    }

    let mut out: Vec<i64> = seen.into_iter().collect();
    out.sort_unstable();
    out
}

/// Computes ALL positive odd `w` such that `target` can be formed in 1 op using `w` and
/// either an element of `basis` or `w` itself.
fn backward_1_candidates(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    target: i64,
    cfg: SearchCfg,
    allow_rshift: bool,
    out: &mut FxHashSet<i64>,
) {
    let t = target as i128;
    let s_max = cfg.max_shift.min(MAX_SAFE_SHIFT);
    let cap = cfg.val_cap as i128;

    let mut add = |w: i128| {
        if w > 1 && w <= cap && (w & 1) == 1 {
            let wi = w as i64;
            if !basis_set.contains(&wi) {
                out.insert(wi);
            }
        }
    };

    for s in 1..=s_max {
        let p = 1i128 << s;
        if p - 1 > t {
            break;
        }
        if t % (p + 1) == 0 {
            add(t / (p + 1));
        }
        if p > 1 && t % (p - 1) == 0 {
            add(t / (p - 1));
        }
    }

    for &a_val in basis {
        let a = a_val as i128;
        let sum = t + a;
        let tz_sum = sum.trailing_zeros();
        if tz_sum >= 1 && tz_sum <= s_max {
            add(sum >> tz_sum);
        }
        let diff = (t - a).abs();
        if diff > 0 {
            let tz_diff = diff.trailing_zeros();
            if tz_diff >= 1 && tz_diff <= s_max {
                add(diff >> tz_diff);
            }
        }

        for s in 1..=s_max {
            let Some(a_sh) = checked_shl_pos(a, s) else { break };
            add(t + a_sh);
            let d = (t - a_sh).abs();
            if d > 0 {
                add(d);
            }
            if a_sh > cap + t {
                break;
            }
        }

        if allow_rshift {
            for r in 1..=(s_max + 2).min(MAX_SAFE_SHIFT) {
                let Some(t_sh) = checked_shl_pos(t, r) else { break };
                if t_sh > cap + a {
                    break;
                }
                add(t_sh + a);
                let d = (t_sh - a).abs();
                if d > 0 {
                    add(d);
                }
            }
        }
    }
}

fn absorb_lshift_targets(
    basis: &mut Vec<i64>,
    basis_set: &mut FxHashSet<i64>,
    rem: &mut Vec<i64>,
    ops: &mut Vec<RawOp>,
    max_shift: u32,
) {
    loop {
        let mut progressed = false;
        let mut i = 0;
        while i < rem.len() {
            let t = rem[i];
            if basis_set.contains(&t) {
                rem.swap_remove(i);
                progressed = true;
                continue;
            }
            if let Some(op) = find_lshift_op_for_target(basis, t, max_shift) {
                basis.push(t);
                basis_set.insert(t);
                ops.push(op);
                rem.swap_remove(i);
                progressed = true;
            } else {
                i += 1;
            }
        }
        if !progressed {
            break;
        }
    }
}

fn absorb_a_op_targets(
    basis: &mut Vec<i64>,
    basis_set: &mut FxHashSet<i64>,
    rem: &mut Vec<i64>,
    max_shift: u32,
) {
    loop {
        let mut progressed = false;
        let mut i = 0;
        while i < rem.len() {
            let t = rem[i];
            if basis_set.contains(&t) {
                rem.swap_remove(i);
                progressed = true;
                continue;
            }
            if can_make_a_op(basis, t, max_shift) {
                basis.push(t);
                basis_set.insert(t);
                rem.swap_remove(i);
                progressed = true;
            } else {
                i += 1;
            }
        }
        if !progressed {
            break;
        }
    }
}

/// Exact IDFS for strictly-left-shift circuits of length `<= budget`.
fn idfs_lshift(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    rem: &[i64],
    ops: &[RawOp],
    budget: usize,
    cfg: SearchCfg,
    nodes_left: &mut usize,
) -> Option<Vec<RawOp>> {
    if *nodes_left == 0 {
        return None;
    }
    *nodes_left -= 1;

    let mut cur_basis = basis.to_vec();
    let mut cur_set = basis_set.clone();
    let mut cur_rem = rem.to_vec();
    let mut cur_ops = ops.to_vec();

    let ops_before = cur_ops.len();
    absorb_lshift_targets(&mut cur_basis, &mut cur_set, &mut cur_rem, &mut cur_ops, cfg.max_shift);
    let used = cur_ops.len() - ops_before;
    if used > budget {
        return None;
    }
    let rem_budget = budget - used;

    if cur_rem.is_empty() {
        return Some(cur_ops);
    }
    if rem_budget <= cur_rem.len() {
        return None;
    }

    if rem_budget == cur_rem.len() + 1 {
        let mut cands: FxHashSet<i64> = FxHashSet::default();
        for &t in &cur_rem {
            backward_1_candidates(&cur_basis, &cur_set, t, cfg, false, &mut cands);
        }
        for w in cands {
            if let Some(op_w) = find_lshift_op_for_target(&cur_basis, w, cfg.max_shift) {
                let mut nb = cur_basis.clone();
                let mut ns = cur_set.clone();
                let mut nr = cur_rem.clone();
                let mut no = cur_ops.clone();
                nb.push(w);
                ns.insert(w);
                no.push(op_w);
                absorb_lshift_targets(&mut nb, &mut ns, &mut nr, &mut no, cfg.max_shift);
                if nr.is_empty() && no.len() <= cur_ops.len() + rem_budget {
                    return Some(no);
                }
            }
        }
        return None;
    }

    let mut bwd: FxHashSet<i64> = FxHashSet::default();
    for &t in &cur_rem {
        backward_1_candidates(&cur_basis, &cur_set, t, cfg, false, &mut bwd);
    }
    let mut succs = gen_lshift_succs(&cur_basis, &cur_set, cfg);
    succs.sort_unstable_by_key(|(v, _)| (!bwd.contains(v), *v));

    for (w, op_w) in succs {
        if *nodes_left == 0 {
            return None;
        }
        cur_basis.push(w);
        cur_set.insert(w);
        cur_ops.push(op_w);
        if let Some(sol) = idfs_lshift(
            &cur_basis,
            &cur_set,
            &cur_rem,
            &cur_ops,
            rem_budget - 1,
            cfg,
            nodes_left,
        ) {
            return Some(sol);
        }
        cur_ops.pop();
        cur_set.remove(&w);
        cur_basis.pop();
    }
    None
}

/// Exact impossibility check in the A-op relaxation (with free right-shift).
fn exists_a_op_within(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    rem: &[i64],
    budget: usize,
    cfg: SearchCfg,
    nodes_left: &mut usize,
) -> Result<bool, ()> {
    if *nodes_left == 0 {
        return Err(());
    }
    *nodes_left -= 1;

    let mut cur_basis = basis.to_vec();
    let mut cur_set = basis_set.clone();
    let mut cur_rem = rem.to_vec();

    let len_before = cur_basis.len();
    absorb_a_op_targets(&mut cur_basis, &mut cur_set, &mut cur_rem, cfg.max_shift);
    let used = cur_basis.len() - len_before;
    if used > budget {
        return Ok(false);
    }
    let rem_budget = budget - used;

    if cur_rem.is_empty() {
        return Ok(true);
    }
    if rem_budget <= cur_rem.len() {
        return Ok(false);
    }

    if rem_budget == cur_rem.len() + 1 {
        let mut cands: FxHashSet<i64> = FxHashSet::default();
        for &t in &cur_rem {
            backward_1_candidates(&cur_basis, &cur_set, t, cfg, true, &mut cands);
        }
        for w in cands {
            if can_make_a_op(&cur_basis, w, cfg.max_shift) {
                let mut nb = cur_basis.clone();
                let mut ns = cur_set.clone();
                let mut nr = cur_rem.clone();
                nb.push(w);
                ns.insert(w);
                absorb_a_op_targets(&mut nb, &mut ns, &mut nr, cfg.max_shift);
                if nr.is_empty() {
                    return Ok(true);
                }
            }
        }
        return Ok(false);
    }

    for w in gen_a_op_succs(&cur_basis, &cur_set, cfg) {
        cur_basis.push(w);
        cur_set.insert(w);
        let res = exists_a_op_within(&cur_basis, &cur_set, &cur_rem, rem_budget - 1, cfg, nodes_left)?;
        cur_set.remove(&w);
        cur_basis.pop();
        if res {
            return Ok(true);
        }
    }
    Ok(false)
}

fn csd_weight(mut n: u64) -> u32 {
    let mut w = 0u32;
    while n > 0 {
        if (n & 1) == 1 {
            w += 1;
            n = if (n & 3) == 3 { (n >> 1) + 1 } else { n >> 1 };
        } else {
            n >>= 1;
        }
    }
    w
}

/// Emits a strictly-left-shift CSD chain for odd `target >= 3`, respecting `max_shift`.
fn emit_csd_target(
    basis: &mut Vec<i64>,
    basis_set: &mut FxHashSet<i64>,
    ops: &mut Vec<RawOp>,
    target: i64,
    max_shift: u32,
) {
    if basis_set.contains(&target) {
        return;
    }
    let mut digits: Vec<(u32, i8)> = Vec::new();
    let mut n = target as u64;
    let mut pos = 0u32;
    while n > 0 {
        if (n & 1) == 1 {
            if (n & 3) == 3 {
                digits.push((pos, -1));
                n = (n >> 1) + 1;
            } else {
                digits.push((pos, 1));
                n >>= 1;
            }
        } else {
            n >>= 1;
        }
        pos += 1;
    }

    let &(msb_pos, _) = digits.last().expect("positive target has CSD digits");
    let mut cur_val: i128 = 1;
    let mut cur_bit = msb_pos;

    for &(d_pos, d_sign) in digits.iter().rev().skip(1) {
        let mut gap = cur_bit - d_pos;
        while gap > max_shift {
            let (step, sh) = if max_shift == 0 {
                (1u32, 0u32)
            } else {
                let s = max_shift.min(gap - 1).max(1);
                (s, s - 1)
            };
            let next_val = cur_val << step;
            let next_i64 = next_val as i64;
            if basis_set.insert(next_i64) {
                ops.push(RawOp::new(cur_val as i64, sh, cur_val as i64, sh, 1, next_i64));
                basis.push(next_i64);
            }
            cur_val = next_val;
            gap -= step;
        }

        let next_val = if d_sign == 1 { (cur_val << gap) + 1 } else { (cur_val << gap) - 1 };
        let next_i64 = next_val as i64;
        if basis_set.insert(next_i64) {
            ops.push(RawOp::new(cur_val as i64, gap, 1, 0, d_sign, next_i64));
            basis.push(next_i64);
        }
        cur_val = next_val;
        cur_bit = d_pos;
    }
    debug_assert_eq!(cur_val as i64, target);
}

fn can_pair_with_new(basis: &[i64], new_w: i64, target: i64, max_shift: u32) -> bool {
    let w = new_w as i128;
    let t = target as i128;
    let s_max = max_shift.min(MAX_SAFE_SHIFT);

    for s in 1..=s_max {
        let Some(w_sh) = checked_shl_pos(w, s) else { break };
        if w_sh + w == t || w_sh - w == t {
            return true;
        }
        if w_sh - w > t {
            break;
        }
    }

    for &a_val in basis {
        let a = a_val as i128;
        for (x, y) in [(w, a), (a, w)] {
            for s in 1..=s_max {
                let Some(x_sh) = checked_shl_pos(x, s) else { break };
                if x_sh + y == t || (x_sh - y).abs() == t {
                    return true;
                }
                if x_sh > t + y {
                    break;
                }
            }
        }
    }
    false
}

/// Pure-integer Hcub-style heuristic synthesizer (strictly left-shift).
fn synthesize_hcub(req_odds: &[i64], max_shift: u32) -> Vec<RawOp> {
    let mut basis: Vec<i64> = vec![1];
    let mut basis_set: FxHashSet<i64> = FxHashSet::default();
    basis_set.insert(1);
    let mut rem: Vec<i64> = req_odds.to_vec();
    let mut ops: Vec<RawOp> = Vec::new();

    let max_target = req_odds.iter().copied().max().unwrap_or(1);
    let cfg = SearchCfg { max_shift, val_cap: search_value_cap(max_target, max_shift) };
    let use_graph = max_shift >= 1 && max_target <= (1i64 << 40);

    while !rem.is_empty() {
        absorb_lshift_targets(&mut basis, &mut basis_set, &mut rem, &mut ops, max_shift);
        if rem.is_empty() {
            break;
        }

        if !use_graph || basis.len() > 40 {
            let next_t = rem.remove(0);
            emit_csd_target(&mut basis, &mut basis_set, &mut ops, next_t, max_shift);
            continue;
        }

        let succs = gen_lshift_succs(&basis, &basis_set, cfg);
        if succs.is_empty() {
            let next_t = rem.remove(0);
            emit_csd_target(&mut basis, &mut basis_set, &mut ops, next_t, max_shift);
            continue;
        }

        let mut bwd_hits: FxHashMap<i64, u64> = FxHashMap::default();
        for &t in &rem {
            let mut local: FxHashSet<i64> = FxHashSet::default();
            backward_1_candidates(&basis, &basis_set, t, cfg, false, &mut local);
            for w in local {
                *bwd_hits.entry(w).or_insert(0) += 1;
            }
        }

        // Phase 1: direct distance-2 candidates (w in succs ∩ backward_1).
        let mut best_cand: Option<(u64, i64, RawOp)> = None;
        for &(w, op_w) in &succs {
            if let Some(&hits) = bwd_hits.get(&w) {
                let mut sb = basis.clone();
                let mut ss = basis_set.clone();
                let mut sr = rem.clone();
                let mut so = Vec::new();
                sb.push(w);
                ss.insert(w);
                absorb_lshift_targets(&mut sb, &mut ss, &mut sr, &mut so, max_shift);
                let absorbed = (rem.len() - sr.len()) as u64;
                let mut dist2_bonus = 0u64;
                for &t in &sr {
                    let mut loc = FxHashSet::default();
                    backward_1_candidates(&sb, &ss, t, cfg, false, &mut loc);
                    if loc.iter().any(|c| find_lshift_op_for_target(&sb, *c, max_shift).is_some()) {
                        dist2_bonus += 1;
                    }
                }
                let score = absorbed * 1_000_000 + hits * 10_000 + dist2_bonus * 1_000;
                if best_cand.is_none_or(|(bs, bw, _)| score > bs || (score == bs && w < bw)) {
                    best_cand = Some((score, w, op_w));
                }
            }
        }

        if let Some((_, w, op_w)) = best_cand {
            basis.push(w);
            basis_set.insert(w);
            ops.push(op_w);
            continue;
        }

        // Phase 2: Hcub distance-3 overlap.
        let bwd_vec: Vec<i64> = bwd_hits.keys().copied().collect();
        let mut best_d3: Option<(u64, i64, RawOp)> = None;
        for &(w, op_w) in &succs[..succs.len().min(600)] {
            let mut hits_d3 = 0u64;
            for &bw in &bwd_vec {
                if can_pair_with_new(&basis, w, bw, max_shift) {
                    hits_d3 += bwd_hits[&bw];
                }
            }
            if hits_d3 > 0 {
                let score = hits_d3 * 1_000;
                if best_d3.is_none_or(|(bs, bw, _)| score > bs || (score == bs && w < bw)) {
                    best_d3 = Some((score, w, op_w));
                }
            }
        }

        if let Some((_, w, op_w)) = best_d3 {
            basis.push(w);
            basis_set.insert(w);
            ops.push(op_w);
            continue;
        }

        // Phase 3: CSD fallback for lowest-CSD-weight remaining target.
        let best_idx = rem
            .iter()
            .enumerate()
            .min_by_key(|&(_, &t)| (csd_weight(t as u64), t))
            .map(|(i, _)| i)
            .unwrap_or(0);
        let next_t = rem.remove(best_idx);
        emit_csd_target(&mut basis, &mut basis_set, &mut ops, next_t, max_shift);
    }

    ops
}

fn finalize_circuit(
    targets: &[i64],
    max_shift: u32,
    raw_ops: &[RawOp],
    proved_optimal: bool,
) -> McmCircuit {
    let mut val_to_reg: FxHashMap<i64, usize> = FxHashMap::default();
    val_to_reg.insert(1, 0);

    let mut ops: Vec<McmOp> = Vec::with_capacity(raw_ops.len());
    for raw in raw_ops {
        if val_to_reg.contains_key(&raw.value) {
            continue;
        }
        let dst = ops.len() + 1;
        ops.push(McmOp {
            dst,
            lhs: val_to_reg[&raw.lhs_val],
            lhs_shift: raw.lhs_shift,
            rhs: val_to_reg[&raw.rhs_val],
            rhs_shift: raw.rhs_shift,
            sign: raw.sign,
            value: raw.value,
        });
        val_to_reg.insert(raw.value, dst);
    }

    let output_map = targets
        .iter()
        .map(|&t| {
            let (odd, tz, sign) = canonicalize_target(t);
            if t == 0 {
                McmOutput { target: 0, reg: None, shift: 0, sign: 0 }
            } else {
                McmOutput { target: t, reg: Some(val_to_reg[&(odd as i64)]), shift: tz, sign }
            }
        })
        .collect();

    let op_count = ops.len();
    McmCircuit { targets: targets.to_vec(), max_shift, ops, output_map, op_count, proved_optimal }
}

/// Synthesizes a Multiple Constant Multiplication (MCM) circuit with free left shifts
/// (`0 <= shift <= max_shift`) and 1-cost signed add/sub gates.
pub fn synthesize_mcm_shl(
    targets: &[i64],
    max_shift: u32,
    max_ops: Option<usize>,
) -> McmCircuit {
    let mut odd_set: FxHashSet<i64> = FxHashSet::default();
    for &t in targets {
        let (odd, _, _) = canonicalize_target(t);
        if odd > 1 {
            odd_set.insert(odd as i64);
        }
    }
    let mut req_odds: Vec<i64> = odd_set.into_iter().collect();
    req_odds.sort_unstable();

    if req_odds.is_empty() {
        return finalize_circuit(targets, max_shift, &[], true);
    }

    let mut best_ops = synthesize_hcub(&req_odds, max_shift);
    let lb = req_odds.len();
    if best_ops.len() == lb {
        return finalize_circuit(targets, max_shift, &best_ops, true);
    }

    let max_target = *req_odds.last().unwrap_or(&1);
    let cfg = SearchCfg { max_shift, val_cap: search_value_cap(max_target, max_shift) };
    let default_exact_cap = (lb + 3).min(7);
    let search_cap = max_ops
        .map(|m| m.min(best_ops.len().saturating_sub(1)))
        .unwrap_or_else(|| default_exact_cap.min(best_ops.len().saturating_sub(1)));

    let mut proved_below = lb;
    let can_exact = (1..=20).contains(&max_shift) && max_target <= (1i64 << 24) && lb <= 6;

    if can_exact && search_cap >= lb {
        let init_basis = vec![1i64];
        let mut init_set = FxHashSet::default();
        init_set.insert(1i64);

        for budget in lb..=search_cap {
            let mut nodes = EXACT_NODE_BUDGET;
            if let Some(sol) = idfs_lshift(&init_basis, &init_set, &req_odds, &[], budget, cfg, &mut nodes) {
                best_ops = sol;
                break;
            }
            if nodes > 0 {
                let mut a_nodes = EXACT_NODE_BUDGET;
                let a_shift = max_shift.max((64 - (max_target as u64).leading_zeros()) + 2).min(20);
                let a_cfg = SearchCfg { max_shift: a_shift, val_cap: i64::MAX / 4 };
                if let Ok(false) = exists_a_op_within(&init_basis, &init_set, &req_odds, budget, a_cfg, &mut a_nodes) {
                    proved_below = budget + 1;
                }
            }
        }
    }

    let proved_optimal = best_ops.len() <= proved_below;
    finalize_circuit(targets, max_shift, &best_ops, proved_optimal)
}
