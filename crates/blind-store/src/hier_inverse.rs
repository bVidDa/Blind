//! Wave 69: Hierarchical `CALL`-Lift Inverse Program Synthesis (`inverse_search_hier`).
//!
//! Recovers a depth-1 hierarchical `CALL` TIPL PID from exact or partial/wildcard (`None`)
//! I/O pairs `(x_i, y_i)` in `N^W` using 3 complementary synthesis paths:
//! 1. **`PrimeBodyLift`** (no `k = 1` pair needed): scans `PrimeAtlas` L0 prime bodies
//!    (`bw <= W - 1`, fast `u64` iteration `B^k`), handling `a * b` (`PID 260675`),
//!    clamped subtraction `a - k * b` (`PID 126013`), guarded `CALL` (`div/mod`), and wildcards.
//! 2. **`K1MitmLift`**: when any pair has `x_i[timer] == 1`, delegates body transition recovery
//!    to `inverse_search_primes_partial` (depth 1/2/3 MITM).
//! 3. **`MatrixPowerLift`** (no `k = 1` pair needed for composite `D0` linear bodies):
//!    - 1D exponential (`y[v] = c^k * x[v]`): exact integer `k`-th root `c >= 2`,
//!      synthesizes `[[c]]` via `blind_core::d0::synthesize_matrix`, places scratch vars in
//!      free/wildcard coords, wraps in `Call(t)`.
//!    - 2D linear (`M^k v`, e.g. Fibonacci/Lucas): searches small non-negative `2x2` integer
//!      matrices (`0..=3`, non-degenerate), synthesizes `M` via `synthesize_matrix`, wraps in `Call(t)`.
//!
//! MANDATORY 100% LITERAL VERIFICATION: encodes the `Call` AST via `blind_codec::encode`
//! under `Limits::default()`, analyzes & evaluates via `Pool` respecting `order`, and checks
//! ALL known output coordinates on ALL pairs before returning. Zero floating-point arithmetic.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::d0::{synthesize_matrix, NatMatrix};
use blind_core::literal::{step_ops_nat, try_step_ops_u64};
use blind_core::Pool;
use blind_ir::{lower_tree, CompactOp};
use smallvec::{smallvec, SmallVec};

use crate::prime_atlas::{parse_limits_kind, PrimeAtlas};
use crate::prime_inverse::{
    decode_atlas_primes, generate_permutations, inverse_search_primes_partial, remap_ops,
    DecodedPrime, PartialIoPair, MAX_PERM_WIDTH,
};
use crate::prime_inverse_tensor::compact_to_node;

const MAX_2X2_ENTRY: u64 = 3;

/// Result returned by [`inverse_search_hier`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HierInverseResult {
    pub found: bool,
    pub pid: Option<String>,
    /// Canonical variable order returned by `blind_codec::encode`:
    /// `order[canonical_idx] == input_coord_idx`.
    pub order: Vec<u32>,
    pub kind: String,
    pub timer: Option<usize>,
    pub guard: Option<usize>,
    pub counter: Option<usize>,
    pub body_pid: Option<String>,
    pub verified_pairs: usize,
    pub candidates_checked: usize,
}

impl HierInverseResult {
    fn not_found(candidates_checked: usize) -> Self {
        Self {
            found: false,
            pid: None,
            order: Vec::new(),
            kind: "None".to_string(),
            timer: None,
            guard: None,
            counter: None,
            body_pid: None,
            verified_pairs: 0,
            candidates_checked,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct HeaderCand {
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
}

struct HierCtx<'a> {
    pool: Pool,
    pairs: &'a [PartialIoPair],
    width: usize,
    candidates_checked: usize,
}

impl<'a> HierCtx<'a> {
    fn new(pairs: &'a [PartialIoPair], width: usize) -> Self {
        Self {
            pool: Pool::default(),
            pairs,
            width,
            candidates_checked: 0,
        }
    }

    /// Encode a single `Node::Call` AST under `Limits::default()`, analyze via `Pool`, and
    /// literally evaluate on ALL pairs respecting `order` across every known output coordinate.
    fn encode_and_verify_call(
        &mut self,
        hdr: HeaderCand,
        body_ops: &[CompactOp],
    ) -> Option<(Nat, Vec<u32>)> {
        if body_ops.is_empty() {
            return None;
        }
        let mut g_vec: SmallVec<[u32; 2]> = SmallVec::new();
        if let Some(g) = hdr.guard {
            g_vec.push(g as u32);
        }
        let mut c_vec: SmallVec<[u32; 2]> = SmallVec::new();
        if let Some(c) = hdr.counter {
            c_vec.push(c as u32);
        }
        let call_node = Node::Call {
            header: Row::new(smallvec![hdr.timer as u32], g_vec, c_vec),
            body: body_ops.iter().map(compact_to_node).collect(),
        };
        let limits = Limits::default();
        let (pid, order) = encode(&[call_node], &limits).ok()?;
        let ir = self.pool.analyze(&pid, &limits, None).ok()?;
        if ir.width != order.len() || order.iter().any(|&v| (v as usize) >= self.width) {
            return None;
        }
        let mut in_order = vec![false; self.width];
        for &v in &order {
            if in_order[v as usize] {
                return None;
            }
            in_order[v as usize] = true;
        }
        let one = Nat::ONE;
        for pair in self.pairs {
            for (v, &used) in in_order.iter().enumerate() {
                if !used && pair.output[v].is_some_and(|want| want != pair.input[v]) {
                    return None;
                }
            }
            let init_nat: Vec<Nat> = order
                .iter()
                .map(|&v| Nat::from_u64(pair.input[v as usize]))
                .collect();
            let res = self.pool.evaluate(&ir, &init_nat, &one, None).ok()?;
            if res.values.len() != order.len() {
                return None;
            }
            for (ci, &raw_v) in order.iter().enumerate() {
                if let Some(want) = pair.output[raw_v as usize] {
                    if res.values[ci].to_u64() != Some(want) {
                        return None;
                    }
                }
            }
        }
        Some((pid, order))
    }

    fn finish(
        &self,
        pid: Nat,
        order: Vec<u32>,
        kind: &str,
        hdr: HeaderCand,
        body_pid: Option<String>,
    ) -> HierInverseResult {
        HierInverseResult {
            found: true,
            pid: Some(pid.to_decimal_string()),
            order,
            kind: kind.to_string(),
            timer: Some(hdr.timer),
            guard: hdr.guard,
            counter: hdr.counter,
            body_pid,
            verified_pairs: self.pairs.len(),
            candidates_checked: self.candidates_checked,
        }
    }
}

fn validated_width(pairs: &[PartialIoPair]) -> Option<usize> {
    let w = pairs.first()?.input.len();
    if w < 2
        || pairs
            .iter()
            .any(|p| p.input.len() != w || p.output.len() != w)
    {
        return None;
    }
    Some(w)
}

fn collect_header_candidates(
    pairs: &[PartialIoPair],
    width: usize,
    max_timer: u64,
    allow_guarded: bool,
) -> Vec<HeaderCand> {
    let mut out = Vec::new();
    // 1. Unguarded headers: every known y[t] == 0, some x[t] > 0, all x[t] <= max_timer.
    for t in 0..width {
        let all_le = pairs.iter().all(|p| p.input[t] <= max_timer);
        let any_pos = pairs.iter().any(|p| p.input[t] > 0);
        let all_drained = pairs.iter().all(|p| p.output[t].is_none_or(|y| y == 0));
        if !(all_le && any_pos && all_drained) {
            continue;
        }
        // Check candidate counters c != t where known y[c] == x[c] + x[t] (and observed increasing).
        for c in 0..width {
            if c == t {
                continue;
            }
            let fits_counter = pairs.iter().all(|p| {
                p.output[c]
                    .is_none_or(|yc| p.input[c].checked_add(p.input[t]) == Some(yc))
            });
            let observed_inc = pairs
                .iter()
                .any(|p| p.input[t] > 0 && p.output[c] == p.input[c].checked_add(p.input[t]));
            if fits_counter && observed_inc {
                out.push(HeaderCand {
                    timer: t,
                    guard: None,
                    counter: Some(c),
                });
            }
        }
        out.push(HeaderCand {
            timer: t,
            guard: None,
            counter: None,
        });
    }

    if !allow_guarded {
        return out;
    }

    // 2. Guarded headers: y[t] <= x[t]; if y[t] > 0 then y[g] == 0; if x[g] == 0 then noop.
    for t in 0..width {
        if !pairs.iter().all(|p| p.input[t] <= max_timer) {
            continue;
        }
        for g in 0..width {
            if g == t {
                continue;
            }
            let any_active = pairs.iter().any(|p| p.input[t] > 0 && p.input[g] > 0);
            if !any_active {
                continue;
            }
            let valid_guard = pairs.iter().all(|p| {
                let t_ok = p.output[t].is_none_or(|yt| yt <= p.input[t]);
                let early_stop_ok = p
                    .output[t]
                    .is_none_or(|yt| yt == 0 || p.output[g].is_none_or(|yg| yg == 0));
                let zero_guard_noop = p.input[g] > 0
                    || p.input[t] == 0
                    || (0..width).all(|v| p.output[v].is_none_or(|yv| yv == p.input[v]));
                t_ok && early_stop_ok && zero_guard_noop
            });
            if !valid_guard {
                continue;
            }
            for c in 0..width {
                if c == t || c == g {
                    continue;
                }
                let fits_c = pairs.iter().all(|p| match (p.output[t], p.output[c]) {
                    (Some(yt), Some(yc)) => {
                        yc >= p.input[c] && (yc - p.input[c]) == (p.input[t] - yt)
                    }
                    (None, Some(yc)) => yc >= p.input[c] && (yc - p.input[c]) <= p.input[t],
                    _ => true,
                });
                let obs_c = pairs
                    .iter()
                    .any(|p| p.output[c].is_some_and(|yc| yc > p.input[c]));
                if fits_c && obs_c {
                    out.push(HeaderCand {
                        timer: t,
                        guard: Some(g),
                        counter: Some(c),
                    });
                }
            }
            out.push(HeaderCand {
                timer: t,
                guard: Some(g),
                counter: None,
            });
        }
    }
    out
}

fn check_call_outputs_u64(
    hdr: HeaderCand,
    perm: &[u32],
    pair: &PartialIoPair,
    k: u64,
    done: u64,
    loc: &[u64],
) -> bool {
    pair.output[hdr.timer].is_none_or(|yt| yt == k - done)
        && hdr
            .counter
            .is_none_or(|c| pair.output[c].is_none_or(|yc| pair.input[c].checked_add(done) == Some(yc)))
        && perm
            .iter()
            .enumerate()
            .all(|(i, &v)| pair.output[v as usize].is_none_or(|yv| loc[i] == yv))
}

fn eval_prime_body_call_pairs(
    ops: &[CompactOp],
    perm: &[u32],
    hdr: HeaderCand,
    pairs: &[PartialIoPair],
) -> bool {
    let bw = perm.len();
    let guard_local = hdr.guard.and_then(|g| perm.iter().position(|&v| v == g as u32));
    for pair in pairs {
        let k = pair.input[hdr.timer];
        let mut buf = [0u64; MAX_PERM_WIDTH];
        let loc = &mut buf[..bw];
        for (i, &v) in perm.iter().enumerate() {
            loc[i] = pair.input[v as usize];
        }
        let guard_init_zero = hdr.guard.is_some_and(|g| pair.input[g] == 0);
        let (mut done, mut overflowed) = (0u64, false);
        if k > 0 && !guard_init_zero {
            for _ in 0..k {
                if guard_local.is_some_and(|gl| loc[gl] == 0) {
                    break;
                }
                if !try_step_ops_u64(ops, loc) {
                    overflowed = true;
                    break;
                }
                done += 1;
            }
        }
        if !overflowed {
            if !check_call_outputs_u64(hdr, perm, pair, k, done, loc) {
                return false;
            }
        } else {
            let mut wide: SmallVec<[Nat; MAX_PERM_WIDTH]> = perm
                .iter()
                .map(|&v| Nat::from_u64(pair.input[v as usize]))
                .collect();
            let mut wdone = 0u64;
            for _ in 0..k {
                if guard_local.is_some_and(|gl| wide[gl].is_zero()) {
                    break;
                }
                step_ops_nat(ops, &mut wide);
                wdone += 1;
            }
            let ok = pair.output[hdr.timer].is_none_or(|yt| yt == k - wdone)
                && hdr.counter.is_none_or(|c| {
                    pair.output[c].is_none_or(|yc| pair.input[c].checked_add(wdone) == Some(yc))
                })
                && perm.iter().enumerate().all(|(i, &v)| {
                    pair.output[v as usize].is_none_or(|yv| wide[i].to_u64() == Some(yv))
                });
            if !ok {
                return false;
            }
        }
    }
    true
}

fn try_prime_body_lift(
    primes: &[DecodedPrime],
    hdr: HeaderCand,
    avail: &[u32],
    ctx: &mut HierCtx<'_>,
) -> Option<HierInverseResult> {
    if avail.is_empty() || primes.is_empty() {
        return None;
    }
    let mut required: SmallVec<[u32; 8]> = SmallVec::new();
    for &v in avail {
        let changed = ctx
            .pairs
            .iter()
            .any(|p| p.output[v as usize].is_some_and(|y| y != p.input[v as usize]));
        if changed {
            required.push(v);
        }
    }
    // If guarded call stops early (y[t] > 0) on any pair, the body must touch guard.
    if let Some(g) = hdr.guard {
        let early_stop = ctx
            .pairs
            .iter()
            .any(|p| p.input[g] > 0 && p.output[hdr.timer].is_some_and(|yt| yt > 0));
        if early_stop && !required.contains(&(g as u32)) {
            required.push(g as u32);
        }
    }
    let max_bw = avail.len().min(MAX_PERM_WIDTH);
    if required.len() > max_bw {
        return None;
    }
    let optional: Vec<u32> = avail
        .iter()
        .copied()
        .filter(|v| !required.contains(v))
        .collect();
    if optional.len() > 8 {
        return None;
    }

    // Enumerate subsets containing `required`, ordered by increasing subset size `bw`.
    let n_opt = optional.len();
    for bw in required.len().max(1)..=max_bw {
        let need_opt = bw - required.len();
        if need_opt > n_opt {
            continue;
        }
        let has_primes_of_bw = primes.iter().any(|p| p.width == bw);
        if !has_primes_of_bw {
            continue;
        }
        let mut subsets: Vec<Vec<u32>> = Vec::new();
        for mask in 0u32..(1u32 << n_opt) {
            if mask.count_ones() as usize != need_opt {
                continue;
            }
            let mut sub: Vec<u32> = required.iter().copied().collect();
            for (i, &v) in optional.iter().enumerate() {
                if ((mask >> i) & 1) != 0 {
                    sub.push(v);
                }
            }
            sub.sort_unstable();
            subsets.push(sub);
        }
        for sub in &subsets {
            let mut perms = Vec::new();
            generate_permutations(sub, &mut perms);
            for p in primes.iter().filter(|p| p.width == bw) {
                for perm in &perms {
                    ctx.candidates_checked += 1;
                    if !eval_prime_body_call_pairs(&p.ops, perm, hdr, ctx.pairs) {
                        continue;
                    }
                    let mapped = remap_ops(&p.ops, perm);
                    if let Some((pid, order)) = ctx.encode_and_verify_call(hdr, &mapped) {
                        return Some(ctx.finish(
                            pid,
                            order,
                            "PrimeBodyLift",
                            hdr,
                            Some(p.pid.to_string()),
                        ));
                    }
                }
            }
        }
    }
    None
}

fn try_k1_mitm_lift(
    atlas: &PrimeAtlas,
    hdr: HeaderCand,
    avail: &[u32],
    ctx: &mut HierCtx<'_>,
) -> Option<HierInverseResult> {
    if avail.is_empty() {
        return None;
    }
    let proj_k1: Vec<(Vec<u64>, Vec<Option<u64>>)> = ctx
        .pairs
        .iter()
        .filter(|p| {
            p.input[hdr.timer] == 1
                && hdr.guard.is_none_or(|g| p.input[g] > 0)
                && p.output[hdr.timer].is_none_or(|yt| yt == 0)
        })
        .map(|p| {
            let inp = avail.iter().map(|&v| p.input[v as usize]).collect();
            let out = avail.iter().map(|&v| p.output[v as usize]).collect();
            (inp, out)
        })
        .collect();
    if proj_k1.is_empty() {
        return None;
    }
    let res = inverse_search_primes_partial(atlas, &proj_k1, 3);
    ctx.candidates_checked += res.candidates_checked.max(1);
    let body_pid_str = res.pid?;
    let body_pid = Nat::from_decimal_str(&body_pid_str).ok()?;
    let (_, l0_limits) = parse_limits_kind(atlas.limits_kind());
    let nodes = decode(&body_pid, &l0_limits, None).ok()?;
    let ir = lower_tree(&nodes).ok()?;
    let body_local = ir.flat_ops()?;
    if ir.width > avail.len() {
        return None;
    }
    let mapped = remap_ops(body_local, &avail[..ir.width]);
    let (pid, order) = ctx.encode_and_verify_call(hdr, &mapped)?;
    Some(ctx.finish(pid, order, "K1MitmLift", hdr, Some(body_pid_str)))
}

/// Exact integer `k`-th root `c >= 2` such that `c^k == val` (zero floats).
fn exact_int_kth_root(val: u64, k: u64) -> Option<u64> {
    if k == 0 || val < 2 {
        return None;
    }
    if k == 1 {
        return Some(val);
    }
    if k >= 64 {
        return None;
    }
    let exp = k as u32;
    let target = u128::from(val);
    let (mut lo, mut hi) = (2u128, u128::from(val));
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        match mid.checked_pow(exp) {
            Some(p) if p == target => return u64::try_from(mid).ok(),
            Some(p) if p < target => lo = mid + 1,
            _ => hi = mid - 1,
        }
    }
    None
}

fn mat2_mul(a: [[u128; 2]; 2], b: [[u128; 2]; 2]) -> Option<[[u128; 2]; 2]> {
    let mut out = [[0u128; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let p0 = a[i][0].checked_mul(b[0][j])?;
            let p1 = a[i][1].checked_mul(b[1][j])?;
            out[i][j] = p0.checked_add(p1)?;
        }
    }
    Some(out)
}

fn mat2_pow_vec(m: [[u64; 2]; 2], mut k: u64, v: [u64; 2]) -> Option<[u128; 2]> {
    let mut base = [
        [u128::from(m[0][0]), u128::from(m[0][1])],
        [u128::from(m[1][0]), u128::from(m[1][1])],
    ];
    let mut acc = [[1u128, 0], [0, 1]];
    while k > 0 {
        if (k & 1) != 0 {
            acc = mat2_mul(acc, base)?;
        }
        k >>= 1;
        if k > 0 {
            base = mat2_mul(base, base)?;
        }
    }
    let w0 = acc[0][0]
        .checked_mul(u128::from(v[0]))?
        .checked_add(acc[0][1].checked_mul(u128::from(v[1]))?)?;
    let w1 = acc[1][0]
        .checked_mul(u128::from(v[0]))?
        .checked_add(acc[1][1].checked_mul(u128::from(v[1]))?)?;
    Some([w0, w1])
}

/// Find free/scratch coordinates in `avail \ principal`, preferring all-wildcard (`None`) coords.
fn collect_scratch_vars(
    pairs: &[PartialIoPair],
    avail: &[u32],
    principal: &[u32],
    timer: usize,
) -> Option<Vec<u32>> {
    let mut wild_only = Vec::new();
    let mut zero_out = Vec::new();
    for &u in avail {
        if principal.contains(&u) {
            continue;
        }
        let ui = u as usize;
        let all_none = pairs.iter().all(|p| p.output[ui].is_none());
        if all_none {
            wild_only.push(u);
            continue;
        }
        let ok_scratch = pairs.iter().all(|p| {
            if p.input[timer] == 0 {
                p.output[ui].is_none_or(|y| y == p.input[ui])
            } else {
                p.output[ui].is_none_or(|y| y == 0)
            }
        });
        if ok_scratch {
            zero_out.push(u);
            continue;
        }
        // Not a scratch var: must be unchanged on all pairs!
        let unchanged = pairs
            .iter()
            .all(|p| p.output[ui].is_none_or(|y| y == p.input[ui]));
        if !unchanged {
            return None;
        }
    }
    wild_only.extend(zero_out);
    Some(wild_only)
}

fn try_wrap_matrix_synthesis(
    mat: &NatMatrix,
    principal: &[u32],
    scratch: &[u32],
    hdr: HeaderCand,
    ctx: &mut HierCtx<'_>,
) -> Option<HierInverseResult> {
    let syn = synthesize_matrix(mat, None).ok()?;
    if scratch.len() < syn.auxiliaries {
        return None;
    }
    let mut map = Vec::with_capacity(syn.width);
    map.extend_from_slice(principal);
    map.extend_from_slice(&scratch[..syn.auxiliaries]);
    let mapped = remap_ops(&syn.ops, &map);
    let (pid, order) = ctx.encode_and_verify_call(hdr, &mapped)?;
    Some(ctx.finish(
        pid,
        order,
        "MatrixPowerLift",
        hdr,
        Some(syn.pid.to_decimal_string()),
    ))
}

fn try_matrix_power_lift(
    hdr: HeaderCand,
    avail: &[u32],
    ctx: &mut HierCtx<'_>,
) -> Option<HierInverseResult> {
    if hdr.guard.is_some() || avail.is_empty() {
        return None;
    }
    let t = hdr.timer;

    // 3A. 1D Exponential: y[v] = c^k * x[v] with integer c >= 2.
    for &v in avail {
        let vi = v as usize;
        let Some(scratch) = collect_scratch_vars(ctx.pairs, avail, &[v], t) else {
            continue;
        };
        let inferred_c = ctx.pairs.iter().find_map(|p| {
            let (k, xv) = (p.input[t], p.input[vi]);
            let yv = p.output[vi]?;
            (k >= 1 && xv > 0 && yv > xv && yv % xv == 0)
                .then(|| exact_int_kth_root(yv / xv, k))
                .flatten()
        });
        let Some(c) = inferred_c.filter(|&c| c >= 2) else {
            continue;
        };
        let all_match = ctx.pairs.iter().all(|p| {
            p.output[vi].is_none_or(|yv| {
                u32::try_from(p.input[t]).ok().and_then(|exp| {
                    u128::from(c)
                        .checked_pow(exp)
                        .and_then(|ck| ck.checked_mul(u128::from(p.input[vi])))
                }) == Some(u128::from(yv))
            })
        });
        if !all_match {
            continue;
        }
        ctx.candidates_checked += 1;
        let mat = NatMatrix::from_dense(1, 1, vec![Nat::from_u64(c)]);
        if let Some(res) = try_wrap_matrix_synthesis(&mat, &[v], &scratch, hdr, ctx) {
            return Some(res);
        }
    }

    // 3B. 2D Linear M^k v over small non-negative 2x2 matrices (entries 0..=3, non-degenerate).
    if avail.len() < 2 {
        return None;
    }
    let mut mats: Vec<(u64, [[u64; 2]; 2])> = Vec::with_capacity(256);
    for a in 0..=MAX_2X2_ENTRY {
        for b in 0..=MAX_2X2_ENTRY {
            for c in 0..=MAX_2X2_ENTRY {
                for d in 0..=MAX_2X2_ENTRY {
                    if (b == 0 && c == 0)
                        || (a + b == 0)
                        || (c + d == 0)
                        || (a + c == 0)
                        || (b + d == 0)
                    {
                        continue;
                    }
                    mats.push((a + b + c + d, [[a, b], [c, d]]));
                }
            }
        }
    }
    mats.sort_by_key(|&(sum, m)| (sum, m));

    for i in 0..avail.len() {
        for j in (i + 1)..avail.len() {
            let (v0, v1) = (avail[i], avail[j]);
            let any_change = ctx.pairs.iter().any(|p| {
                p.output[v0 as usize].is_some_and(|y| y != p.input[v0 as usize])
                    || p.output[v1 as usize].is_some_and(|y| y != p.input[v1 as usize])
            });
            if !any_change {
                continue;
            }
            let Some(scratch) = collect_scratch_vars(ctx.pairs, avail, &[v0, v1], t) else {
                continue;
            };
            for &(_, m) in &mats {
                ctx.candidates_checked += 1;
                let matches = ctx.pairs.iter().all(|p| {
                    mat2_pow_vec(m, p.input[t], [p.input[v0 as usize], p.input[v1 as usize]])
                        .is_some_and(|[w0, w1]| {
                            p.output[v0 as usize].is_none_or(|y0| u128::from(y0) == w0)
                                && p.output[v1 as usize].is_none_or(|y1| u128::from(y1) == w1)
                        })
                });
                if !matches {
                    continue;
                }
                let mat = NatMatrix::from_dense(
                    2,
                    2,
                    vec![
                        Nat::from_u64(m[0][0]),
                        Nat::from_u64(m[0][1]),
                        Nat::from_u64(m[1][0]),
                        Nat::from_u64(m[1][1]),
                    ],
                );
                if let Some(res) = try_wrap_matrix_synthesis(&mat, &[v0, v1], &scratch, hdr, ctx) {
                    return Some(res);
                }
            }
        }
    }
    None
}

/// Hierarchical `CALL`-Lift Inverse Program Synthesis over [`PrimeAtlas`] with wildcard (`None`)
/// output support and mandatory 100% literal verification via `Pool`.
#[must_use]
pub fn inverse_search_hier(
    atlas: &PrimeAtlas,
    pairs: &[PartialIoPair],
    max_timer: u64,
    allow_guarded: bool,
) -> HierInverseResult {
    let Some(width) = validated_width(pairs) else {
        return HierInverseResult::not_found(0);
    };
    let headers = collect_header_candidates(pairs, width, max_timer, allow_guarded);
    if headers.is_empty() {
        return HierInverseResult::not_found(0);
    }

    let (_, l0_limits) = parse_limits_kind(atlas.limits_kind());
    let primes = decode_atlas_primes(atlas, &l0_limits);
    let mut ctx = HierCtx::new(pairs, width);

    // Stage 1: PrimeBodyLift across all candidate headers (fastest & needs no k=1).
    for &hdr in &headers {
        let avail: Vec<u32> = (0..width as u32)
            .filter(|&v| v as usize != hdr.timer && hdr.counter != Some(v as usize))
            .collect();
        if let Some(res) = try_prime_body_lift(&primes, hdr, &avail, &mut ctx) {
            return res;
        }
    }

    // Stage 2: K1MitmLift when any pair has x[t] == 1 (depth 1/2/3 MITM).
    for &hdr in &headers {
        let avail: Vec<u32> = (0..width as u32)
            .filter(|&v| v as usize != hdr.timer && hdr.counter != Some(v as usize))
            .collect();
        if let Some(res) = try_k1_mitm_lift(atlas, hdr, &avail, &mut ctx) {
            return res;
        }
    }

    // Stage 3: MatrixPowerLift (1D exponentials c^k * x and 2D linear recurrences M^k v).
    for &hdr in &headers {
        if hdr.guard.is_some() {
            continue;
        }
        let avail: Vec<u32> = (0..width as u32)
            .filter(|&v| v as usize != hdr.timer && hdr.counter != Some(v as usize))
            .collect();
        if let Some(res) = try_matrix_power_lift(hdr, &avail, &mut ctx) {
            return res;
        }
    }

    HierInverseResult::not_found(ctx.candidates_checked)
}
