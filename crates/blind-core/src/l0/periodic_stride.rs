//! Unified Axiom 13 (`NegativeRegimeLock`, `p = 1`) & Axiom 14 (`MultiPhaseQuasiAffine`, `p >= 1`):
//! **`PeriodicAffineStride`**.
//!
//! Proves `state[stop_var] > 0` for all `t >= 0` and provides exact `O(1)` evaluation whenever,
//! after `prefix_steps` literal passes (`0..=64`), the trajectory enters a `period`-step
//! (`1..=16`) affine ray `T^{prefix + k*p + r}(init) = T^r(s0 + k*d)` with `d >= 0`, `d != 0`,
//! where every guard polarity (`Zero` vs `Pos`) and delta branch (`LeftLeRight` vs `RightLeLeft`)
//! is algebraically invariant for ALL `k >= 0`, and `T^r(s0 + k*d)[sv] > 0` for all `0 <= r < p`.
//!
//! Soundness guarantee: 100% zero-float exact `Nat`/`SignedInt` algebra. The independent
//! micro-verifier `verify_periodic_stride_cert` never invokes discovery and checks every prefix
//! step, every intermediate guard/delta invariant, every pass-boundary positivity condition, and
//! the exact closure equations `L_p(s0) == s0 + d` and `L_p(d) == d`.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::CompactOp;
use serde::Serialize;

use crate::literal::{check_state_budget, step_ops_nat};
use crate::proof_cert::ProofError;
use crate::types::{EvalError, EvalResult, StopResult};

/// Maximum `prefix_steps` accepted by discovery and independent verification.
pub const MAX_STRIDE_PREFIX: usize = 64;

/// Maximum `period` accepted by discovery and independent verification.
pub const MAX_STRIDE_PERIOD: usize = 16;

/// Maximum register width supported by `PeriodicAffineStride`.
pub const MAX_STRIDE_WIDTH: usize = 16;

/// Maximum flat instruction count supported by `PeriodicAffineStride`.
pub const MAX_STRIDE_OPS: usize = 48;

const DETECT_BIT_HEADROOM: u64 = 512;
const VERIFY_BIT_HEADROOM: u64 = 16_384;

/// Exact comparison polarity for a true delta instruction `op.sources = [a, b]` (`a != b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum DeltaBranch {
    /// `x[a] <= x[b]` for all `k >= 0` (drain `a`, subtract from `b`).
    LeftLeRight,
    /// `x[b] <= x[a]` for all `k >= 0` (drain `b`, subtract from `a`).
    RightLeLeft,
}

/// Exact per-instruction branch witness inside a `PeriodicAffineStride` cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum StrideOpChoice {
    /// Guard `op.guard_slice()[guard_idx]` is identically `0` for all `k >= 0` (op never fires).
    GuardZero { guard_idx: usize },
    /// All guards (if any) are `> 0` for all `k >= 0`, and op is a single-source or self-delta move.
    FireLinear,
    /// All guards (if any) are `> 0` for all `k >= 0`, and true delta takes `DeltaBranch`.
    FireDelta(DeltaBranch),
}

/// Independently verifiable `PeriodicAffineStride` certificate (Axioms 13 & 14).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PeriodicAffineStrideCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub period: usize,
    pub base_state: Vec<String>,
    pub stride: Vec<String>,
    pub choices: Vec<Vec<StrideOpChoice>>,
}

/// Validate that all register indices referenced by `ops` are strictly `< width`.
#[inline]
fn ops_in_bounds(ops: &[CompactOp], width: usize) -> bool {
    ops.iter().all(|op| {
        op.src_slice().iter().all(|&v| (v as usize) < width)
            && op.guard_slice().iter().all(|&g| (g as usize) < width)
            && op.target_slice().iter().all(|&t| (t as usize) < width)
    })
}

#[inline]
fn guards_all_pos(op: &CompactOp, a: &[SignedInt], b: &[SignedInt]) -> bool {
    op.guard_slice()
        .iter()
        .all(|&g| a[g as usize].is_positive() && !b[g as usize].is_negative())
}

#[inline]
fn affine_add_budget(a: &Nat, b: &Nat, k: &Nat, budget: &BitBudget) -> Result<Nat, EvalError> {
    let val = if b.is_zero() {
        a.clone()
    } else {
        a.add_ref(&k.checked_mul_budget(b, budget)?)
    };
    budget.check_value_bits(val.bit_len())?;
    Ok(val)
}

fn apply_linear_move(op: &CompactOp, a: &mut [SignedInt], b: &mut [SignedInt]) {
    let s = op.sources[0] as usize;
    let amt_a = core::mem::replace(&mut a[s], SignedInt::ZERO);
    let amt_b = core::mem::replace(&mut b[s], SignedInt::ZERO);
    for &t in op.target_slice() {
        let ti = t as usize;
        a[ti] = a[ti].add_ref(&amt_a);
        b[ti] = b[ti].add_ref(&amt_b);
    }
}

#[inline]
fn apply_delta_branch(
    op: &CompactOp,
    branch: DeltaBranch,
    a: &mut [SignedInt],
    b: &mut [SignedInt],
) {
    let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
    let (sm, bg) = match branch {
        DeltaBranch::LeftLeRight => (u, v),
        DeltaBranch::RightLeLeft => (v, u),
    };
    let amt_a = core::mem::replace(&mut a[sm], SignedInt::ZERO);
    let amt_b = core::mem::replace(&mut b[sm], SignedInt::ZERO);
    a[bg] = a[bg].sub_ref(&amt_a);
    b[bg] = b[bg].sub_ref(&amt_b);
    for &t in op.target_slice() {
        let ti = t as usize;
        a[ti] = a[ti].add_ref(&amt_a);
        b[ti] = b[ti].add_ref(&amt_b);
    }
}

/// Synthesize exact per-pass/per-op branch choices for candidate `(s0, d, period)`.
///
/// Propagates `L_{r,i}(s0 + k*d) = a_{r,i} + k * b_{r,i}` across `period` passes, returning
/// `Some((choices, phase_boundaries))` iff every guard, delta, pass-boundary `sv_opt` check,
/// and the closure equations `L_p(s0) == s0 + d` and `L_p(d) == d` hold identically for all `k >= 0`.
#[allow(clippy::type_complexity)]
fn synthesize_stride_choices(
    ops: &[CompactOp],
    width: usize,
    s0: &[Nat],
    d: &[Nat],
    period: usize,
    sv_opt: Option<usize>,
) -> Option<(Vec<Vec<StrideOpChoice>>, Vec<(Vec<Nat>, Vec<Nat>)>)> {
    let mut a: Vec<SignedInt> = s0.iter().map(SignedInt::from_nat).collect();
    let mut b: Vec<SignedInt> = d.iter().map(SignedInt::from_nat).collect();
    let mut choices = Vec::with_capacity(period);
    let mut boundaries = Vec::with_capacity(period);

    for _ in 0..period {
        if let Some(sv) = sv_opt {
            if !a[sv].is_positive() || b[sv].is_negative() {
                return None;
            }
        }
        let a_nat: Vec<Nat> = a.iter().map(SignedInt::to_nat).collect::<Option<_>>()?;
        let b_nat: Vec<Nat> = b.iter().map(SignedInt::to_nat).collect::<Option<_>>()?;
        boundaries.push((a_nat, b_nat));

        let mut pass_choices = Vec::with_capacity(ops.len());
        for op in ops {
            if let Some((gi, _)) = op
                .guard_slice()
                .iter()
                .enumerate()
                .find(|&(_, &g)| a[g as usize].is_zero() && b[g as usize].is_zero())
            {
                pass_choices.push(StrideOpChoice::GuardZero { guard_idx: gi });
                continue;
            }
            for &g in op.guard_slice() {
                let gu = g as usize;
                if !a[gu].is_positive() || b[gu].is_negative() {
                    return None;
                }
            }
            if !op.is_delta() || op.sources[0] == op.sources[1] {
                apply_linear_move(op, &mut a, &mut b);
                pass_choices.push(StrideOpChoice::FireLinear);
            } else {
                let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
                let diff_a = a[v].sub_ref(&a[u]);
                let diff_b = b[v].sub_ref(&b[u]);
                let branch = if !diff_a.is_negative() && !diff_b.is_negative() {
                    DeltaBranch::LeftLeRight
                } else if !diff_a.is_positive() && !diff_b.is_positive() {
                    DeltaBranch::RightLeLeft
                } else {
                    return None;
                };
                apply_delta_branch(op, branch, &mut a, &mut b);
                pass_choices.push(StrideOpChoice::FireDelta(branch));
            }
        }
        choices.push(pass_choices);
    }

    for v in 0..width {
        let exp_a = SignedInt::from_nat(&s0[v].add_ref(&d[v]));
        let exp_b = SignedInt::from_nat(&d[v]);
        if a[v] != exp_a || b[v] != exp_b {
            return None;
        }
    }
    Some((choices, boundaries))
}

/// Trace all exact `(a_{r,i}, b_{r,i})` `Nat` states across `period` passes for a verified cert.
/// Returns `pass_states[r][i]` for `0 <= r < period` and `0 <= i <= ops.len()`.
#[allow(clippy::type_complexity)]
pub(crate) fn trace_stride_states(
    ops: &[CompactOp],
    width: usize,
    s0: &[Nat],
    d: &[Nat],
    choices: &[Vec<StrideOpChoice>],
) -> Option<Vec<Vec<(Vec<Nat>, Vec<Nat>)>>> {
    if width == 0 || s0.len() != width || d.len() != width || !ops_in_bounds(ops, width) {
        return None;
    }
    let mut a: Vec<SignedInt> = s0.iter().map(SignedInt::from_nat).collect();
    let mut b: Vec<SignedInt> = d.iter().map(SignedInt::from_nat).collect();
    let mut out = Vec::with_capacity(choices.len());

    let snap = |av: &[SignedInt], bv: &[SignedInt]| -> Option<(Vec<Nat>, Vec<Nat>)> {
        Some((
            av.iter().map(SignedInt::to_nat).collect::<Option<_>>()?,
            bv.iter().map(SignedInt::to_nat).collect::<Option<_>>()?,
        ))
    };

    for pass_choices in choices {
        if pass_choices.len() != ops.len() {
            return None;
        }
        let mut states = Vec::with_capacity(ops.len() + 1);
        states.push(snap(&a, &b)?);
        for (op, &choice) in ops.iter().zip(pass_choices) {
            match choice {
                StrideOpChoice::GuardZero { .. } => {}
                StrideOpChoice::FireLinear => apply_linear_move(op, &mut a, &mut b),
                StrideOpChoice::FireDelta(br) => apply_delta_branch(op, br, &mut a, &mut b),
            }
            states.push(snap(&a, &b)?);
        }
        out.push(states);
    }
    Some(out)
}

/// Parse a canonical decimal `Nat` vector (rejecting leading zeros like `"01"`, signs, or garbage).
fn parse_canonical_nat_vec(strs: &[String], expected_len: usize, bit_cap: u64) -> Option<Vec<Nat>> {
    if strs.len() != expected_len {
        return None;
    }
    let mut out = Vec::with_capacity(expected_len);
    for s in strs {
        let n = Nat::from_decimal_str(s).ok()?;
        if n.to_decimal_string() != *s || n.bit_len() > bit_cap {
            return None;
        }
        out.push(n);
    }
    Some(out)
}

/// Completely independent exact algebraic micro-verifier for `PeriodicAffineStrideCert`.
///
/// Re-checks every condition from scratch using only `Nat` / `SignedInt` and `step_ops_nat`:
/// 1. Bounds & canonical decimal parsing for `base_state` (`s0`) and nonzero `stride` (`d`).
/// 2. Literal prefix simulation `0..=prefix_steps`, verifying `x[sv] > 0` throughout and `T^{prefix}(init) == s0`.
/// 3. Exact symbolic linear propagation `L_{r,i}(s0 + k*d) = a + k*b` across all `period` passes:
///    - Pass boundary `a[sv] > 0 && b[sv] >= 0` for every `0 <= r < period`.
///    - Every `GuardZero` guard has `a[g] == 0 && b[g] == 0`.
///    - Every firing op has all guards `a[g] > 0 && b[g] >= 0`.
///    - Every `FireDelta` has `(a[bg] - a[sm]) >= 0 && (b[bg] - b[sm]) >= 0`.
/// 4. Exact closure `a_end == s0 + d` and `b_end == d`.
pub fn verify_periodic_stride_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    cert: &PeriodicAffineStrideCert,
) -> Result<(), ProofError> {
    let err = ProofError::InvalidPeriodicStrideCertificate;
    if width == 0 || initial.len() != width || stop_var >= width {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    if cert.stop_var != stop_var
        || width > MAX_STRIDE_WIDTH
        || ops.is_empty()
        || ops.len() > MAX_STRIDE_OPS
        || !ops_in_bounds(ops, width)
        || cert.prefix_steps > MAX_STRIDE_PREFIX
        || cert.period == 0
        || cert.period > MAX_STRIDE_PERIOD
        || cert.choices.len() != cert.period
        || cert.choices.iter().any(|p| p.len() != ops.len())
    {
        return Err(err);
    }

    let init_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    let bit_cap = init_bits.saturating_add(VERIFY_BIT_HEADROOM);
    let s0 = parse_canonical_nat_vec(&cert.base_state, width, bit_cap).ok_or(err.clone())?;
    let d = parse_canonical_nat_vec(&cert.stride, width, bit_cap).ok_or(err.clone())?;
    if d.iter().all(Nat::is_zero) {
        return Err(err);
    }

    // 1. Literal prefix verification: x[sv] > 0 at every pass 0..=prefix_steps and T^{prefix}(init) == s0.
    let mut st = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
        if st[stop_var].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
            return Err(err);
        }
    }
    if st != s0 {
        return Err(err);
    }

    // 2. Independent symbolic affine propagation across `cert.period` passes.
    let mut a: Vec<SignedInt> = s0.iter().map(SignedInt::from_nat).collect();
    let mut b: Vec<SignedInt> = d.iter().map(SignedInt::from_nat).collect();

    for pass_choices in &cert.choices {
        if !a[stop_var].is_positive() || b[stop_var].is_negative() {
            return Err(err);
        }
        for (op, &choice) in ops.iter().zip(pass_choices) {
            match choice {
                StrideOpChoice::GuardZero { guard_idx } => {
                    if guard_idx >= op.nguard as usize {
                        return Err(err);
                    }
                    let g = op.guard_slice()[guard_idx] as usize;
                    if !a[g].is_zero() || !b[g].is_zero() {
                        return Err(err);
                    }
                }
                StrideOpChoice::FireLinear => {
                    if (op.is_delta() && op.sources[0] != op.sources[1])
                        || !guards_all_pos(op, &a, &b)
                    {
                        return Err(err);
                    }
                    apply_linear_move(op, &mut a, &mut b);
                }
                StrideOpChoice::FireDelta(branch) => {
                    if !op.is_delta()
                        || op.sources[0] == op.sources[1]
                        || !guards_all_pos(op, &a, &b)
                    {
                        return Err(err);
                    }
                    let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (sm, bg) = match branch {
                        DeltaBranch::LeftLeRight => (u, v),
                        DeltaBranch::RightLeLeft => (v, u),
                    };
                    if a[bg].sub_ref(&a[sm]).is_negative() || b[bg].sub_ref(&b[sm]).is_negative() {
                        return Err(err);
                    }
                    apply_delta_branch(op, branch, &mut a, &mut b);
                }
            }
        }
    }

    // 3. Closure verification: M_p * s0 == s0 + d AND M_p * d == d.
    for v in 0..width {
        let exp_a = SignedInt::from_nat(&s0[v].add_ref(&d[v]));
        let exp_b = SignedInt::from_nat(&d[v]);
        if a[v] != exp_a || b[v] != exp_b {
            return Err(err);
        }
    }
    Ok(())
}

/// Check the fast 3-point nonnegative arithmetic progression condition:
/// `s1 >= s0`, `s1 != s0`, and `s0 + s2 == 2 * s1` componentwise.
fn extract_monotone_stride(s0: &[Nat], s1: &[Nat], s2: &[Nat]) -> Option<Vec<Nat>> {
    let mut nonzero = false;
    let mut d = Vec::with_capacity(s0.len());
    for ((v0, v1), v2) in s0.iter().zip(s1).zip(s2) {
        let diff = v1.sub_checked(v0)?;
        if v1.add_ref(&diff) != *v2 {
            return None;
        }
        if !diff.is_zero() {
            nonzero = true;
        }
        d.push(diff);
    }
    nonzero.then_some(d)
}

struct DiscoveredStride {
    prefix_steps: usize,
    period: usize,
    s0: Vec<Nat>,
    d: Vec<Nat>,
    choices: Vec<Vec<StrideOpChoice>>,
    boundaries: Vec<(Vec<Nat>, Vec<Nat>)>,
    traj: Vec<Vec<Nat>>,
}

fn discover_periodic_stride(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv_opt: Option<usize>,
    max_prefix: usize,
    max_period: usize,
) -> Option<DiscoveredStride> {
    if width == 0
        || width > MAX_STRIDE_WIDTH
        || initial.len() != width
        || ops.is_empty()
        || ops.len() > MAX_STRIDE_OPS
        || !ops_in_bounds(ops, width)
    {
        return None;
    }
    if sv_opt.is_some_and(|sv| sv >= width || initial[sv].is_zero()) {
        return None;
    }

    let init_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    let bit_cap = init_bits.saturating_add(DETECT_BIT_HEADROOM);
    let max_sim = max_prefix + 2 * max_period;

    let mut traj = Vec::with_capacity(max_sim + 1);
    let mut st = initial.to_vec();
    traj.push(st.clone());

    for t in 1..=max_sim {
        step_ops_nat(ops, &mut st);
        if sv_opt.is_some_and(|sv| st[sv].is_zero()) {
            return None;
        }
        if st.iter().any(|v| v.bit_len() > bit_cap) {
            return None;
        }
        traj.push(st.clone());

        let max_p = max_period.min(t / 2);
        for p in 1..=max_p {
            let t0 = t - 2 * p;
            if t0 > max_prefix {
                continue;
            }
            let Some(d) = extract_monotone_stride(&traj[t0], &traj[t0 + p], &traj[t]) else {
                continue;
            };
            if let Some((choices, boundaries)) =
                synthesize_stride_choices(ops, width, &traj[t0], &d, p, sv_opt)
            {
                let s0 = traj[t0].clone();
                return Some(DiscoveredStride {
                    prefix_steps: t0,
                    period: p,
                    s0,
                    d,
                    choices,
                    boundaries,
                    traj,
                });
            }
        }
    }
    None
}

/// Discover and independently micro-verify a `PeriodicAffineStrideCert` proving `state[stop_var] > 0`
/// for all `t >= 0`.
#[must_use]
pub fn try_prove_never_periodic_stride(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<PeriodicAffineStrideCert> {
    let found = discover_periodic_stride(
        ops,
        width,
        initial,
        Some(stop_var),
        MAX_STRIDE_PREFIX,
        MAX_STRIDE_PERIOD,
    )?;
    let cert = PeriodicAffineStrideCert {
        stop_var,
        prefix_steps: found.prefix_steps,
        period: found.period,
        base_state: found.s0.iter().map(Nat::to_decimal_string).collect(),
        stride: found.d.iter().map(Nat::to_decimal_string).collect(),
        choices: found.choices,
    };
    verify_periodic_stride_cert(ops, width, initial, stop_var, &cert)
        .ok()
        .map(|()| cert)
}

/// Evaluate `T^{steps}(initial)` in `O(1)` exact arithmetic via a verified `PeriodicAffineStride`
/// lock: `T^{t0 + k*p + r}(init) = T^r(s0 + k*d)`, respecting `BitBudget` and `stop_variable`.
pub fn try_eval_periodic_stride(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || initial.len() != width || steps.is_zero() {
        return Ok(None);
    }
    check_state_budget(initial, budget)?;
    if let Some(sv) = stop_variable {
        if sv >= width {
            return Ok(None);
        }
        if initial[sv].is_zero() {
            return Ok(Some(EvalResult {
                values: initial.to_vec(),
                steps: Nat::ZERO,
                first_zero: StopResult::Found(Nat::ZERO),
                terminated: true,
            }));
        }
    }

    let Some(found) = discover_periodic_stride(
        ops,
        width,
        initial,
        stop_variable,
        MAX_STRIDE_PREFIX,
        MAX_STRIDE_PERIOD,
    ) else {
        return Ok(None);
    };

    let t0_nat = Nat::from_u64(found.prefix_steps as u64);
    if steps <= &t0_nat {
        let t_u = steps.to_usize().unwrap();
        for st in &found.traj[1..=t_u] {
            check_state_budget(st, budget)?;
        }
        return Ok(Some(EvalResult {
            values: found.traj[t_u].clone(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }

    for st in &found.traj[1..=found.prefix_steps] {
        check_state_budget(st, budget)?;
    }
    let rem = steps.sub_checked(&t0_nat).unwrap();
    let (k, r) = rem.div_rem_u64(found.period as u64);

    if let Some(km1) = k.sub_u64_checked(1) {
        for (a_r, b_r) in &found.boundaries {
            for (av, bv) in a_r.iter().zip(b_r) {
                let _ = affine_add_budget(av, bv, &km1, budget)?;
            }
        }
    }

    let mut sk = Vec::with_capacity(width);
    for (base_v, stride_v) in found.s0.iter().zip(&found.d) {
        sk.push(affine_add_budget(base_v, stride_v, &k, budget)?);
    }
    for _ in 0..r {
        step_ops_nat(ops, &mut sk);
        check_state_budget(&sk, budget)?;
    }

    Ok(Some(EvalResult {
        values: sk,
        steps: steps.clone(),
        first_zero: StopResult::Never,
        terminated: false,
    }))
}
