//! Unified Axiom 13 (`NegativeRegimeLock`, `p = 1`) & Axiom 14 (`MultiPhaseQuasiAffine`, `p >= 1`):
//! **`PeriodicAffineStride`**.
//!
//! Proves `state[stop_var] > 0` for all `t >= 0` and provides exact `O(1)` evaluation whenever,
//! after `prefix_steps` literal passes (`0..=64`), the trajectory enters a `period`-step
//! (`1..=64`) affine ray `T^{prefix + k*p + r}(init) = T^r(s0 + k*d)` with `d >= 0`, `d != 0`,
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

use crate::l0::cone_algebra::split_core_and_sinks;
use crate::literal::{check_state_budget, step_ops_nat, try_step_ops_u64};
use crate::proof_cert::ProofError;
use crate::types::{EvalError, EvalResult, StopResult};

pub const MAX_STRIDE_PREFIX: usize = 64;
pub const MAX_STRIDE_PERIOD: usize = 64;
pub const MAX_STRIDE_WIDTH: usize = 16;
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

#[inline]
fn apply_linear_move(op: &CompactOp, a: &mut [SignedInt], b: &mut [SignedInt]) {
    let s = op.sources[0] as usize;
    let (amt_a, amt_b) = (
        core::mem::replace(&mut a[s], SignedInt::ZERO),
        core::mem::replace(&mut b[s], SignedInt::ZERO),
    );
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
    let (sm, bg) = if branch == DeltaBranch::LeftLeRight {
        (u, v)
    } else {
        (v, u)
    };
    let (amt_a, amt_b) = (
        core::mem::replace(&mut a[sm], SignedInt::ZERO),
        core::mem::replace(&mut b[sm], SignedInt::ZERO),
    );
    a[bg] = a[bg].sub_ref(&amt_a);
    b[bg] = b[bg].sub_ref(&amt_b);
    for &t in op.target_slice() {
        let ti = t as usize;
        a[ti] = a[ti].add_ref(&amt_a);
        b[ti] = b[ti].add_ref(&amt_b);
    }
}

struct CoreStrideSynthesis {
    choices: Vec<Vec<StrideOpChoice>>,
    boundaries: Vec<(Vec<Nat>, Vec<Nat>)>,
    d_non_sink: Vec<Nat>,
    sink_u: Vec<Nat>,
    sink_du: Vec<Nat>,
}

/// Synthesize exact per-pass/per-op branch choices over ALL ops for core-projected stride
/// `(s0, d_core, period)` (`d_core >= 0`, including `d_core == 0` for linear-sink cycles),
/// proving branch invariance for all `k >= 0` and extracting nonnegative sink increments `(u_s, du_s)`.
#[allow(clippy::too_many_arguments)]
fn synthesize_stride_choices_core(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    is_sink: &[bool],
    s0: &[Nat],
    d_core: &[Nat],
    period: usize,
    sv_opt: Option<usize>,
) -> Option<CoreStrideSynthesis> {
    if let Some(sv) = sv_opt {
        if is_sink[sv] && s0[sv].is_zero() {
            return None;
        }
    }
    let mut d_non_sink = vec![Nat::ZERO; width];
    for (&cv, dc) in core_vars.iter().zip(d_core) {
        d_non_sink[cv] = dc.clone();
    }
    let mut a: Vec<SignedInt> = (0..width)
        .map(|v| {
            if is_sink[v] {
                SignedInt::ZERO
            } else {
                SignedInt::from_nat(&s0[v])
            }
        })
        .collect();
    let mut b: Vec<SignedInt> = (0..width)
        .map(|v| {
            if is_sink[v] {
                SignedInt::ZERO
            } else {
                SignedInt::from_nat(&d_non_sink[v])
            }
        })
        .collect();
    let (mut choices, mut boundaries) = (Vec::with_capacity(period), Vec::with_capacity(period));
    for _ in 0..period {
        if sv_opt.is_some_and(|sv| !is_sink[sv] && (!a[sv].is_positive() || b[sv].is_negative())) {
            return None;
        }
        let mut ba = Vec::with_capacity(width);
        let mut bb = Vec::with_capacity(width);
        for v in 0..width {
            if is_sink[v] {
                ba.push(Nat::ZERO);
                bb.push(Nat::ZERO);
            } else {
                ba.push(a[v].to_nat()?);
                bb.push(b[v].to_nat()?);
            }
        }
        boundaries.push((ba, bb));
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
            if !guards_all_pos(op, &a, &b) {
                return None;
            }
            if !op.is_delta() || op.sources[0] == op.sources[1] {
                apply_linear_move(op, &mut a, &mut b);
                pass_choices.push(StrideOpChoice::FireLinear);
            } else {
                let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
                let (da, db) = (a[v].sub_ref(&a[u]), b[v].sub_ref(&b[u]));
                let branch = if !da.is_negative() && !db.is_negative() {
                    DeltaBranch::LeftLeRight
                } else if !da.is_positive() && !db.is_positive() {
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
        if !is_sink[v]
            && (a[v] != SignedInt::from_nat(&s0[v].add_ref(&d_non_sink[v]))
                || b[v] != SignedInt::from_nat(&d_non_sink[v]))
        {
            return None;
        }
    }
    let mut sink_u = Vec::with_capacity(sink_vars.len());
    let mut sink_du = Vec::with_capacity(sink_vars.len());
    for &sv in sink_vars {
        sink_u.push(a[sv].to_nat()?);
        sink_du.push(b[sv].to_nat()?);
    }
    Some(CoreStrideSynthesis {
        choices,
        boundaries,
        d_non_sink,
        sink_u,
        sink_du,
    })
}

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
    let snap = |av: &[SignedInt], bv: &[SignedInt]| -> Option<(Vec<Nat>, Vec<Nat>)> {
        Some((
            av.iter().map(SignedInt::to_nat).collect::<Option<_>>()?,
            bv.iter().map(SignedInt::to_nat).collect::<Option<_>>()?,
        ))
    };
    choices
        .iter()
        .map(|pass_choices| {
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
            Some(states)
        })
        .collect()
}

fn parse_canonical_nat_vec(strs: &[String], expected_len: usize, bit_cap: u64) -> Option<Vec<Nat>> {
    if strs.len() != expected_len {
        return None;
    }
    strs.iter()
        .map(|s| {
            Nat::from_decimal_str(s)
                .ok()
                .filter(|n| n.to_decimal_string() == *s && n.bit_len() <= bit_cap)
        })
        .collect()
}

/// Independently verify a `PeriodicAffineStrideCert` in exact `Nat`/`SignedInt` arithmetic.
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
        || !(1..=MAX_STRIDE_PERIOD).contains(&cert.period)
        || cert.choices.len() != cert.period
        || cert.choices.iter().any(|p| p.len() != ops.len())
    {
        return Err(err);
    }
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(VERIFY_BIT_HEADROOM);
    let s0 = parse_canonical_nat_vec(&cert.base_state, width, bit_cap).ok_or(err.clone())?;
    let d = parse_canonical_nat_vec(&cert.stride, width, bit_cap).ok_or(err.clone())?;
    if d.iter().all(Nat::is_zero) {
        return Err(err);
    }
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
                    let (sm, bg) = if branch == DeltaBranch::LeftLeRight {
                        (u, v)
                    } else {
                        (v, u)
                    };
                    if a[bg].sub_ref(&a[sm]).is_negative() || b[bg].sub_ref(&b[sm]).is_negative() {
                        return Err(err);
                    }
                    apply_delta_branch(op, branch, &mut a, &mut b);
                }
            }
        }
    }
    for v in 0..width {
        if a[v] != SignedInt::from_nat(&s0[v].add_ref(&d[v])) || b[v] != SignedInt::from_nat(&d[v])
        {
            return Err(err);
        }
    }
    Ok(())
}

/// Zero-alloc `u64` 3-point nonnegative arithmetic progression check on `core_vars`.
fn extract_core_stride_u64(
    s0: &[u64],
    s1: &[u64],
    s2: &[u64],
    core_vars: &[usize],
    allow_zero_core: bool,
) -> Option<Vec<Nat>> {
    let mut nz = false;
    for &v in core_vars {
        let (v0, v1, v2) = (s0[v], s1[v], s2[v]);
        if v1 < v0 || v2 < v1 || (v2 - v1) != (v1 - v0) {
            return None;
        }
        nz |= v1 > v0;
    }
    (nz || allow_zero_core).then(|| {
        core_vars
            .iter()
            .map(|&v| Nat::from_u64(s1[v] - s0[v]))
            .collect()
    })
}

/// Fast 3-point nonnegative arithmetic progression check on `core_vars`: `s1 >= s0`, `s0 + s2 == 2*s1`.
fn extract_core_stride_nat(
    s0: &[Nat],
    s1: &[Nat],
    s2: &[Nat],
    core_vars: &[usize],
    allow_zero_core: bool,
) -> Option<Vec<Nat>> {
    if !core_vars.iter().all(|&v| s1[v] >= s0[v] && s2[v] >= s1[v]) {
        return None;
    }
    if !allow_zero_core && !core_vars.iter().any(|&v| s1[v] > s0[v]) {
        return None;
    }
    core_vars
        .iter()
        .map(|&v| {
            s1[v]
                .sub_checked(&s0[v])
                .filter(|d| s1[v].add_ref(d) == s2[v])
        })
        .collect()
}

struct DiscoveredStride {
    prefix_steps: usize,
    period: usize,
    s0: Vec<Nat>,
    d_non_sink: Vec<Nat>,
    sink_vars: Vec<usize>,
    sink_u: Vec<Nat>,
    sink_du: Vec<Nat>,
    choices: Vec<Vec<StrideOpChoice>>,
    boundaries: Vec<(Vec<Nat>, Vec<Nat>)>,
    traj: Vec<Vec<Nat>>,
}

fn accept_core_synthesis(
    syn: CoreStrideSynthesis,
    allow_quad_sinks: bool,
) -> Option<CoreStrideSynthesis> {
    if !allow_quad_sinks {
        if syn.sink_du.iter().any(|du| !du.is_zero()) {
            return None;
        }
        let any_nz =
            syn.d_non_sink.iter().any(|v| !v.is_zero()) || syn.sink_u.iter().any(|u| !u.is_zero());
        if !any_nz {
            return None;
        }
    }
    Some(syn)
}

#[allow(clippy::too_many_arguments)]
fn discover_periodic_stride(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv_opt: Option<usize>,
    max_prefix: usize,
    max_period: usize,
    allow_quad_sinks: bool,
) -> Option<DiscoveredStride> {
    if !(1..=MAX_STRIDE_WIDTH).contains(&width)
        || initial.len() != width
        || !(1..=MAX_STRIDE_OPS).contains(&ops.len())
        || !ops_in_bounds(ops, width)
        || sv_opt.is_some_and(|sv| sv >= width || initial[sv].is_zero())
    {
        return None;
    }
    let (core_vars, sink_vars, _) = split_core_and_sinks(ops, width);
    if core_vars.is_empty() {
        return None;
    }
    let is_sink: Vec<bool> = (0..width).map(|v| sink_vars.contains(&v)).collect();
    let allow_zero_core = allow_quad_sinks || !sink_vars.is_empty();
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(DETECT_BIT_HEADROOM);
    let max_sim = max_prefix + 2 * max_period;
    let to_nat = |r: &[u64]| r.iter().copied().map(Nat::from_u64).collect::<Vec<_>>();

    // Phase 1: fast zero-Nat-alloc `u64` simulation up to `max_sim` (falls back to `Nat` on overflow).
    let (mut traj_u, mut overflow_t): (Vec<[u64; MAX_STRIDE_WIDTH]>, Option<usize>) =
        (Vec::new(), None);
    if initial.iter().all(|v| v.to_u64().is_some()) {
        let mut st_u = [0u64; MAX_STRIDE_WIDTH];
        for (i, v) in initial.iter().enumerate() {
            st_u[i] = v.to_u64().unwrap();
        }
        traj_u.reserve(max_sim + 1);
        traj_u.push(st_u);
        for t in 1..=max_sim {
            let mut next_u = st_u;
            if !try_step_ops_u64(ops, &mut next_u[..width]) {
                overflow_t = Some(t);
                break;
            }
            if sv_opt.is_some_and(|sv| next_u[sv] == 0)
                || (!allow_quad_sinks && next_u[..width] == st_u[..width])
            {
                return None;
            }
            st_u = next_u;
            traj_u.push(st_u);
        }
        if overflow_t.is_none() {
            let t_end = traj_u.len() - 1;
            let chk = |i: usize, p: usize| {
                extract_core_stride_u64(
                    &traj_u[i][..width],
                    &traj_u[i + p][..width],
                    &traj_u[i + 2 * p][..width],
                    &core_vars,
                    allow_zero_core,
                )
            };
            for p in 1..=max_period.min(t_end / 2) {
                let ta = max_prefix.min(t_end - 2 * p);
                if chk(ta, p).is_none() {
                    continue;
                }
                for t0 in 0..=ta {
                    if let Some(d_core) = chk(t0, p) {
                        let s0 = to_nat(&traj_u[t0][..width]);
                        if let Some(syn) = synthesize_stride_choices_core(
                            ops, width, &core_vars, &sink_vars, &is_sink, &s0, &d_core, p, sv_opt,
                        )
                        .and_then(|s| accept_core_synthesis(s, allow_quad_sinks))
                        {
                            let traj = traj_u[..=t0].iter().map(|r| to_nat(&r[..width])).collect();
                            return Some(DiscoveredStride {
                                prefix_steps: t0,
                                period: p,
                                s0,
                                d_non_sink: syn.d_non_sink,
                                sink_vars,
                                sink_u: syn.sink_u,
                                sink_du: syn.sink_du,
                                choices: syn.choices,
                                boundaries: syn.boundaries,
                                traj,
                            });
                        }
                    }
                }
            }
            return None;
        }
    }

    let (start_t, mut traj) = if let Some(ov_t) = overflow_t {
        (
            ov_t,
            traj_u.into_iter().map(|r| to_nat(&r[..width])).collect(),
        )
    } else {
        (1, vec![initial.to_vec()])
    };
    let mut st = traj.last().unwrap().clone();
    for _ in start_t..=max_sim {
        step_ops_nat(ops, &mut st);
        if sv_opt.is_some_and(|sv| st[sv].is_zero()) {
            return None;
        }
        if st.iter().any(|v| v.bit_len() > bit_cap) {
            break;
        }
        traj.push(st.clone());
    }
    let t_end = traj.len().saturating_sub(1);
    for p in 1..=max_period.min(t_end / 2) {
        let ta = max_prefix.min(t_end - 2 * p);
        if extract_core_stride_nat(
            &traj[ta],
            &traj[ta + p],
            &traj[ta + 2 * p],
            &core_vars,
            allow_zero_core,
        )
        .is_none()
        {
            continue;
        }
        for t0 in 0..=ta {
            if let Some(d_core) = extract_core_stride_nat(
                &traj[t0],
                &traj[t0 + p],
                &traj[t0 + 2 * p],
                &core_vars,
                allow_zero_core,
            ) {
                let s0 = traj[t0].clone();
                if let Some(syn) = synthesize_stride_choices_core(
                    ops, width, &core_vars, &sink_vars, &is_sink, &s0, &d_core, p, sv_opt,
                )
                .and_then(|s| accept_core_synthesis(s, allow_quad_sinks))
                {
                    return Some(DiscoveredStride {
                        prefix_steps: t0,
                        period: p,
                        s0,
                        d_non_sink: syn.d_non_sink,
                        sink_vars,
                        sink_u: syn.sink_u,
                        sink_du: syn.sink_du,
                        choices: syn.choices,
                        boundaries: syn.boundaries,
                        traj,
                    });
                }
            }
        }
    }
    None
}

/// Discover and independently micro-verify a `PeriodicAffineStrideCert`.
#[must_use]
pub fn try_prove_never_periodic_stride(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<PeriodicAffineStrideCert> {
    let f = discover_periodic_stride(
        ops,
        width,
        initial,
        Some(stop_var),
        MAX_STRIDE_PREFIX,
        MAX_STRIDE_PERIOD,
        false,
    )?;
    let mut full_stride = f.d_non_sink;
    for (&sv, u) in f.sink_vars.iter().zip(&f.sink_u) {
        full_stride[sv] = u.clone();
    }
    let cert = PeriodicAffineStrideCert {
        stop_var,
        prefix_steps: f.prefix_steps,
        period: f.period,
        base_state: f.s0.iter().map(Nat::to_decimal_string).collect(),
        stride: full_stride.iter().map(Nat::to_decimal_string).collect(),
        choices: f.choices,
    };
    verify_periodic_stride_cert(ops, width, initial, stop_var, &cert)
        .ok()
        .map(|()| cert)
}

/// Evaluate `T^{steps}(initial)` in `O(1)` exact arithmetic via a verified `PeriodicAffineStride`
/// (including core-projected cycles and quadratic passive-sink accumulators `x_s + q*u_s + C(q,2)*du_s`).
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
        true,
    ) else {
        return Ok(None);
    };

    let t0_nat = Nat::from_u64(found.prefix_steps as u64);
    let pfx_n = if steps <= &t0_nat {
        steps.to_usize().unwrap()
    } else {
        found.prefix_steps
    };
    for st in &found.traj[1..=pfx_n] {
        check_state_budget(st, budget)?;
    }
    if steps <= &t0_nat {
        return Ok(Some(EvalResult {
            values: found.traj[pfx_n].clone(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }
    let (k, r) = steps
        .sub_checked(&t0_nat)
        .unwrap()
        .div_rem_u64(found.period as u64);
    if let Some(km1) = k.sub_u64_checked(1) {
        for (a_r, b_r) in &found.boundaries {
            for (av, bv) in a_r.iter().zip(b_r) {
                let _ = affine_add_budget(av, bv, &km1, budget)?;
            }
        }
    }
    let mut sk: Vec<Nat> = found
        .s0
        .iter()
        .zip(&found.d_non_sink)
        .map(|(a, b)| affine_add_budget(a, b, &k, budget))
        .collect::<Result<_, _>>()?;
    let k_choose_2 = if found.sink_du.iter().any(|du| !du.is_zero()) && k >= Nat::from_u64(2) {
        let km1 = k.sub_u64_checked(1).unwrap();
        let (hk, rk) = k.div_rem_u64(2);
        let c2 = if rk == 0 {
            hk.checked_mul_budget(&km1, budget)?
        } else {
            let hkm1 = km1.div_rem_u64(2).0;
            k.checked_mul_budget(&hkm1, budget)?
        };
        Some(c2)
    } else {
        None
    };
    for (si, &sv) in found.sink_vars.iter().enumerate() {
        let mut val = affine_add_budget(&found.s0[sv], &found.sink_u[si], &k, budget)?;
        if let Some(ref c2) = k_choose_2 {
            if !found.sink_du[si].is_zero() {
                let quad = c2.checked_mul_budget(&found.sink_du[si], budget)?;
                val = val.add_ref(&quad);
                budget.check_value_bits(val.bit_len())?;
            }
        }
        sk[sv] = val;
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
