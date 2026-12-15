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
//! 2. Fast pure-integer upper-bound portfolio: Hcub cumulative-benefit heuristic + backward
//!    `2^k ± 1` factorization / periodic bit-block decomposition beam search with CSD fallback.
//! 3. Strictly admissible lower bounds (`uncovered_odd_targets`, CSD non-zero digit growth bound
//!    `w_CSD(u ± v) <= w_CSD(u) + w_CSD(v)`, and exact `(2^s ± 1)` divisor lookahead) plus
//!    canonical transposition table and deterministic root-parallel IDA* with uncapped A-op
//!    relaxation impossibility proofs so `proved_optimal = true` is NEVER falsely claimed.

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
    fn new(
        lhs_val: i64,
        lhs_shift: u32,
        rhs_val: i64,
        rhs_shift: u32,
        sign: i8,
        value: i64,
    ) -> Self {
        Self {
            lhs_val,
            lhs_shift,
            rhs_val,
            rhs_shift,
            sign,
            value,
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct SearchCfg {
    max_shift: u32,
    val_cap: i64,
}

const MAX_SAFE_SHIFT: u32 = 61;

#[inline]
fn search_value_cap(max_target: i64, max_shift: u32) -> i64 {
    let shift_cap = max_shift.min(28);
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
    if (res >> shift) == val && res > 0 {
        Some(res)
    } else {
        None
    }
}

/// Exact number of non-zero digits in the Canonical Signed Digit (CSD / NAF) representation of `n`.
///
/// By Reitwiesner's theorem, `csd_weight(n)` is the minimum number of signed powers of 2 summing
/// to `n`, hence strictly subadditive under shift-add/sub:
/// `csd_weight(odd((u << sa) ± (v << sb))) <= csd_weight(u) + csd_weight(v)`.
/// Computed in O(1) via Reitwiesner's bitwise NAF identity `((n + (n >> 1)) ^ (n >> 1)).count_ones()`.
#[inline]
pub(crate) fn csd_weight(n: u64) -> u32 {
    if n < (1u64 << 63) {
        let xh = n >> 1;
        ((n + xh) ^ xh).count_ones()
    } else {
        let xh = (n as u128) >> 1;
        (((n as u128) + xh) ^ xh).count_ones()
    }
}

/// Strictly admissible lower bound `ceil(log2(max_rem_csd / max_basis_csd))` in pure integers.
#[inline]
fn csd_ops_lb(max_basis_csd: u32, max_rem_csd: u32) -> usize {
    if max_rem_csd <= max_basis_csd {
        return 0;
    }
    let mut cap = max_basis_csd.max(1);
    let mut k = 0usize;
    while cap < max_rem_csd {
        cap = cap.saturating_mul(2);
        k += 1;
    }
    k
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
                    let Some(x_sh) = checked_shl_pos(x, s) else {
                        break;
                    };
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

/// Checks if odd `target > 0` is reachable in 1 Voronenko-Püschel A-op using `new_w`
/// combined with either itself or an element of `basis` (O(|basis| * max_shift)).
fn can_make_a_op_with_new(basis: &[i64], new_w: i64, target: i64, max_shift: u32) -> bool {
    let w = new_w as u128;
    let t = target as u128;
    let s_max = max_shift.min(MAX_SAFE_SHIFT);

    for s in 1..=s_max {
        let Some(w_sh) = w.checked_shl(s) else { break };
        if w_sh + w == t || w_sh - w == t {
            return true;
        }
        if w_sh - w > t {
            break;
        }
    }

    for &a_val in basis {
        let a = a_val as u128;
        if odd_part_u128(a + w) == t {
            return true;
        }
        let diff = a.abs_diff(w);
        if diff > 0 && odd_part_u128(diff) == t {
            return true;
        }
        for (x, y) in [(w, a), (a, w)] {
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
    false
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
            let pairs = if a_val == b_val {
                [(a, b), (0, 0)]
            } else {
                [(a, b), (b, a)]
            };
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
                    let Some(x_sh) = checked_shl_pos(x, s) else {
                        break;
                    };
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
            let pairs = if a_val == b_val {
                [(a, b), (0, 0)]
            } else {
                [(a, b), (b, a)]
            };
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

/// Computes positive odd `w` such that `target` can be formed in 1 op using `w` and
/// either an element of `basis` or `w` itself, with optional `(max_w_csd, target_csd)` filter.
fn backward_1_candidates(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    target: i64,
    cfg: SearchCfg,
    allow_rshift: bool,
    csd_filter: Option<(u32, u32)>,
    out: &mut FxHashSet<i64>,
) {
    let t = target as i128;
    let s_max = cfg.max_shift.min(MAX_SAFE_SHIFT);
    let cap = cfg.val_cap as i128;
    let max_w_csd = csd_filter.map_or(u32::MAX, |(m, _)| m);
    let target_csd = csd_filter.map_or(0, |(_, tc)| tc);

    let mut add_with_min = |w: i128, min_w_csd: u32| {
        if w > 1 && w <= cap && (w & 1) == 1 {
            let wi = w as i64;
            if !basis_set.contains(&wi) {
                if max_w_csd == u32::MAX && min_w_csd == 0 {
                    out.insert(wi);
                } else {
                    let wc = csd_weight(wi as u64);
                    if wc <= max_w_csd && wc >= min_w_csd {
                        out.insert(wi);
                    }
                }
            }
        }
    };

    let min_self_csd = target_csd.div_ceil(2);
    for s in 1..=s_max {
        let p = 1i128 << s;
        if p - 1 > t {
            break;
        }
        if t % (p + 1) == 0 {
            add_with_min(t / (p + 1), min_self_csd);
        }
        if p > 1 && t % (p - 1) == 0 {
            add_with_min(t / (p - 1), min_self_csd);
        }
    }

    for &a_val in basis {
        let min_w_csd = if let Some((mw, tc)) = csd_filter {
            let a_csd = csd_weight(a_val as u64);
            if mw.saturating_add(a_csd) < tc {
                continue;
            }
            tc.saturating_sub(a_csd)
        } else {
            0
        };
        let a = a_val as i128;
        let sum = t + a;
        let tz_sum = sum.trailing_zeros();
        if tz_sum >= 1 && (allow_rshift || tz_sum <= s_max) {
            add_with_min(sum >> tz_sum, min_w_csd);
        }
        let diff = (t - a).abs();
        if diff > 0 {
            let tz_diff = diff.trailing_zeros();
            if tz_diff >= 1 && (allow_rshift || tz_diff <= s_max) {
                add_with_min(diff >> tz_diff, min_w_csd);
            }
        }

        for s in 1..=s_max {
            let Some(a_sh) = checked_shl_pos(a, s) else {
                break;
            };
            add_with_min(t + a_sh, min_w_csd);
            let d = (t - a_sh).abs();
            if d > 0 {
                add_with_min(d, min_w_csd);
            }
            if a_sh > cap + t {
                break;
            }
        }

        if allow_rshift {
            let max_basis = basis.iter().copied().max().unwrap_or(1) as i128;
            let succ_cap = checked_shl_pos(max_basis, s_max)
                .map_or(cap, |sh| sh.saturating_add(max_basis).min(cap));
            for r in 1..=MAX_SAFE_SHIFT {
                let Some(t_sh) = checked_shl_pos(t, r) else {
                    break;
                };
                if t_sh > succ_cap + a {
                    break;
                }
                add_with_min(t_sh + a, min_w_csd);
                let d = (t_sh - a).abs();
                if d > 0 {
                    add_with_min(d, min_w_csd);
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

mod heuristics;
mod search;

use heuristics::synthesize_upper_bound;
use search::{
    admissible_root_lb, build_target_metas, prove_no_a_op_within, search_exact_lshift, SearchCtx,
};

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
                McmOutput {
                    target: 0,
                    reg: None,
                    shift: 0,
                    sign: 0,
                }
            } else {
                McmOutput {
                    target: t,
                    reg: Some(val_to_reg[&(odd as i64)]),
                    shift: tz,
                    sign,
                }
            }
        })
        .collect();

    let op_count = ops.len();
    McmCircuit {
        targets: targets.to_vec(),
        max_shift,
        ops,
        output_map,
        op_count,
        proved_optimal,
    }
}

/// Synthesizes an MCM circuit with full control over exact search budget and root-level
/// parallelism (guaranteed bit-for-bit identical between `parallel = true` and `parallel = false`).
pub fn synthesize_mcm_shl_with_options(
    targets: &[i64],
    max_shift: u32,
    max_ops: Option<usize>,
    max_nodes: Option<usize>,
    parallel: bool,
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

    let (metas, meta_map) = build_target_metas(&req_odds);
    let lb = admissible_root_lb(&req_odds, &metas);

    let mut best_ops = synthesize_upper_bound(&req_odds, max_shift);
    if best_ops.len() <= lb {
        return finalize_circuit(targets, max_shift, &best_ops, true);
    }

    let max_target = *req_odds.last().unwrap_or(&1);
    let cfg = SearchCfg {
        max_shift,
        val_cap: search_value_cap(max_target, max_shift),
    };
    let gap = best_ops.len().saturating_sub(lb);
    let default_exact_cap = if req_odds.len() <= 6 {
        (req_odds.len() + 5).max(lb + 2)
    } else {
        lb + 3
    };
    let search_cap = max_ops
        .map(|m| m.min(best_ops.len().saturating_sub(1)))
        .unwrap_or_else(|| default_exact_cap.min(best_ops.len().saturating_sub(1)));

    let mut proved_below = lb;
    let can_exact = (1..=28).contains(&max_shift)
        && max_target <= (1i64 << 28)
        && (req_odds.len() <= 6 || (req_odds.len() <= 16 && (gap <= 4 || max_nodes.is_some())));

    if can_exact && search_cap >= lb {
        let target_bits = 64 - (max_target as u64).leading_zeros();
        let a_shift = max_shift.max(target_bits + 2).min(28);
        let a_cfg = SearchCfg {
            max_shift: a_shift,
            val_cap: i64::MAX / 4,
        };

        let l_ctx = SearchCtx {
            cfg,
            metas: &metas,
            meta_map: &meta_map,
            max_nodes,
        };
        let a_ctx = SearchCtx {
            cfg: a_cfg,
            metas: &metas,
            meta_map: &meta_map,
            max_nodes,
        };

        for budget in lb..=search_cap {
            if prove_no_a_op_within(&req_odds, budget, a_ctx, parallel) {
                proved_below = budget + 1;
                continue;
            }
            let (sol, _completed) = search_exact_lshift(&req_odds, budget, l_ctx, parallel);
            if let Some(ops) = sol {
                best_ops = ops;
                break;
            }
        }
    }

    let proved_optimal = best_ops.len() <= proved_below;
    finalize_circuit(targets, max_shift, &best_ops, proved_optimal)
}

/// Synthesizes an MCM circuit with explicit control over root-level parallelism
/// (guaranteed bit-for-bit identical between `parallel = true` and `parallel = false`).
pub fn synthesize_mcm_shl_with_parallel(
    targets: &[i64],
    max_shift: u32,
    max_ops: Option<usize>,
    parallel: bool,
) -> McmCircuit {
    synthesize_mcm_shl_with_options(targets, max_shift, max_ops, None, parallel)
}

/// Synthesizes a Multiple Constant Multiplication (MCM) circuit with free left shifts
/// (`0 <= shift <= max_shift`) and 1-cost signed add/sub gates.
pub fn synthesize_mcm_shl(targets: &[i64], max_shift: u32, max_ops: Option<usize>) -> McmCircuit {
    synthesize_mcm_shl_with_parallel(targets, max_shift, max_ops, true)
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;
    use crate::verify_mcm_circuit;

    const HEVC_8: [i64; 4] = [89, 75, 50, 18];
    const HEVC_16: [i64; 8] = [90, 87, 80, 70, 57, 43, 25, 9];
    const HEVC_32: [i64; 16] = [
        90, 90, 88, 85, 82, 78, 73, 67, 61, 54, 46, 38, 31, 22, 13, 4,
    ];

    #[test]
    fn mcm_699051_and_periodic_constants_exact_optimal() {
        let t0 = Instant::now();
        let c = synthesize_mcm_shl(&[699051], 24, None);
        let ms = t0.elapsed().as_millis();
        verify_mcm_circuit(&c).unwrap();
        let c_seq = synthesize_mcm_shl_with_parallel(&[699051], 24, None, false);
        assert_eq!(c, c_seq, "699051 parallel != sequential");
        println!(
            "[mcm] 699051 (0xAAAAB): ops={}, proved_optimal={}, time={}ms",
            c.op_count, c.proved_optimal, ms
        );
        assert_eq!(c.op_count, 5, "699051 optimal is 5 ops");
        assert!(c.proved_optimal, "699051 must be proved_optimal");
        assert!(
            ms < 5_000,
            "699051 must synthesize in < 5000ms, took {ms}ms"
        );

        let cases: &[(&str, i64, u32, usize)] = &[
            ("0x55555", 349_525, 24, 4),
            ("0x155555", 1_398_101, 24, 5),
            ("0xAAAAAB", 11_184_811, 24, 5),
            ("12509", 12_509, 24, 4),
        ];
        for &(name, val, sh, expected_max_ops) in cases {
            let s0 = Instant::now();
            let par = synthesize_mcm_shl_with_parallel(&[val], sh, None, true);
            let elapsed = s0.elapsed().as_millis();
            let seq = synthesize_mcm_shl_with_parallel(&[val], sh, None, false);
            verify_mcm_circuit(&par).unwrap();
            assert_eq!(par, seq, "{name} parallel != sequential");
            println!(
                "[mcm] {name} ({val}): ops={}, proved_optimal={}, time={}ms",
                par.op_count, par.proved_optimal, elapsed
            );
            assert!(
                par.op_count <= expected_max_ops,
                "{name} expected <= {expected_max_ops} ops, got {}",
                par.op_count
            );
            assert!(par.proved_optimal, "{name} must be proved_optimal");
        }
    }

    #[test]
    fn mcm_hevc_8_16_32_exact_optimal() {
        let cases: &[(&str, &[i64], usize)] = &[
            ("HEVC 8-pt", &HEVC_8, 4),
            ("HEVC 16-pt", &HEVC_16, 8),
            ("HEVC 32-pt", &HEVC_32, 13),
        ];
        for &(name, targets, expected_ops) in cases {
            let t0 = Instant::now();
            let par = synthesize_mcm_shl_with_parallel(targets, 12, None, true);
            let ms = t0.elapsed().as_millis();
            let seq = synthesize_mcm_shl_with_parallel(targets, 12, None, false);
            verify_mcm_circuit(&par).unwrap();
            assert_eq!(par, seq, "{name} parallel != sequential");
            println!(
                "[mcm] {name}: ops={}, proved_optimal={}, time={}ms",
                par.op_count, par.proved_optimal, ms
            );
            assert_eq!(par.op_count, expected_ops, "{name} op count mismatch");
            assert!(par.proved_optimal, "{name} must be proved_optimal");
        }
    }

    /// Unpruned exact BFS oracle over the A-op graph (free right-shift, `max_shift = 12`,
    /// intermediate cap `4096`) for all odd targets in `1..=511`.
    fn unpruned_bfs_lower_bounds_511(max_shift: u32) -> [usize; 512] {
        let mut opt = [usize::MAX; 512];
        opt[1] = 0;
        let cfg = SearchCfg {
            max_shift,
            val_cap: 4096,
        };

        // Depth 1: all 1-op reachable odd values from [1].
        let mut b1_set = FxHashSet::default();
        b1_set.insert(1i64);
        let d1 = gen_a_op_succs(&[1], &b1_set, cfg);
        for &w1 in &d1 {
            if w1 <= 511 {
                opt[w1 as usize] = opt[w1 as usize].min(1);
            }
        }

        // Depth 2: all 2-op reachable odd values from [1, w1].
        let mut d2_bases: Vec<(i64, i64)> = Vec::new();
        let mut d2_seen: FxHashSet<(i64, i64)> = FxHashSet::default();
        for &w1 in &d1 {
            let b = [1i64, w1];
            let mut bs = FxHashSet::default();
            bs.insert(1);
            bs.insert(w1);
            for w2 in gen_a_op_succs(&b, &bs, cfg) {
                if w2 <= 511 {
                    opt[w2 as usize] = opt[w2 as usize].min(2);
                }
                if w2 <= 1024 && w1 <= 1024 {
                    let pair = if w1 < w2 { (w1, w2) } else { (w2, w1) };
                    if d2_seen.insert(pair) {
                        d2_bases.push(pair);
                    }
                }
            }
        }

        // Depth 3: mark every odd t <= 511 reachable in 1 op from any 2-op basis [1, w1, w2].
        for (w1, w2) in d2_bases {
            let b = [1i64, w1, w2];
            for t in (3..=511usize).step_by(2) {
                if opt[t] > 3 && can_make_a_op(&b, t as i64, max_shift) {
                    opt[t] = 3;
                }
            }
        }
        // Any odd t <= 511 still MAX requires >= 4 ops (and max for 9-bit is 4).
        for t in (3..=511usize).step_by(2) {
            if opt[t] == usize::MAX {
                opt[t] = 4;
            }
        }
        opt
    }

    #[test]
    fn exhaustive_admissibility_1_to_511() {
        let oracle = unpruned_bfs_lower_bounds_511(12);
        let mut verified_count = 0usize;
        let mut proved_count = 0usize;
        let mut false_proved = 0usize;

        for n in 1..=511i64 {
            let c = synthesize_mcm_shl_with_parallel(&[n], 12, None, false);
            verify_mcm_circuit(&c).unwrap_or_else(|e| panic!("verify failed on {n}: {e}"));
            verified_count += 1;

            let (odd, _, _) = canonicalize_target(n);
            let true_lb = oracle[odd as usize];
            assert!(
                c.op_count >= true_lb,
                "n={n} (odd={odd}): synthesized {} ops < A-op oracle lb {true_lb}",
                c.op_count
            );
            if c.proved_optimal {
                proved_count += 1;
                if c.op_count > true_lb {
                    false_proved += 1;
                }
            }
        }

        println!(
            "[mcm] exhaustive 1..=511: verified={verified_count}/511, proved_optimal={proved_count}/511, false_proved={false_proved}"
        );
        assert_eq!(verified_count, 511);
        assert_eq!(
            false_proved, 0,
            "MUST have 0 false proved_optimal on 1..=511"
        );
        assert_eq!(proved_count, 511, "all 1..=511 should be proved optimal");
    }

    #[test]
    fn parallel_matches_sequential_multi_target() {
        let suites: &[(&[i64], u32)] = &[
            (&[713, 1245, 2039], 12),
            (&[713, 1435, 2039], 12),
            (&[699_051], 24),
            (&[12_509], 24),
            (&HEVC_32, 12),
        ];
        for &(targets, sh) in suites {
            let par = synthesize_mcm_shl_with_parallel(targets, sh, None, true);
            let seq = synthesize_mcm_shl_with_parallel(targets, sh, None, false);
            verify_mcm_circuit(&par).unwrap();
            assert_eq!(par, seq, "parallel != sequential for {targets:?}");
        }
    }
}
