//! Exact `Macro-Step` CPS/Minsky Linear Counter-Drain Accelerator & 4-Stage L0 Screening Funnel.
//!
//! 1. **Exact `Macro-Step` Accelerator (`detect_macro_step` / `macro_step_eval`)**:
//!    Symbolically verifies periodic `p`-pass blocks (`1 <= p <= 8`) where every guard and
//!    2-source delta decision stays invariant across `q` consecutive blocks and the per-block
//!    state increment is an exact constant signed vector `delta` with at least one draining
//!    counter `delta[c] < 0`. Compresses `q = floor((state[c] - exit_threshold) / d)` full
//!    `p`-pass blocks into ONE exact `O(1)` `Nat` jump (`state' = state + q * delta`, total
//!    steps `q * p`), guaranteeing 100% bit-for-bit parity with literal `step_ops_nat`.
//! 2. **4-Stage L0 Screening Funnel (`run_funnel_screen`)**:
//!    - Stage 1: `< 15 ns` bitmask `MonotoneSubTuring` fast-path vs `ZeroTestCapable` split.
//!    - Stage 2: Fast algebraic/topology closure (`PureD0`..`ResourceLoop*`) vs frontier.
//!    - Stage 3: Semantic `QuotientCache` deduplication & automatic cross-PID duality detection.
//!    - Stage 4: Deep-path `Macro-Step` acceleration screen on `GeneralL0` survivors.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp};
use serde::Serialize;

use crate::census::{classify_region_engine, EngineClass};
use crate::l0::fast_census::classify_decoded_l0_stack;
use crate::l0::relay_fusion::{
    classify_ops_monotonicity, classify_stack_ops_monotonicity, decode_l0_u64_stack,
    MonotonicityClass,
};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::quotient_cache::{compute_quotient_hash, QuotientCache};
use crate::types::{EvalError, StopResult};

/// Maximum periodic block length probed by [`detect_macro_step`].
pub const MAX_MACRO_PERIOD: usize = 8;

/// Verified exact `O(1)` linear counter-drain macro-step jump certificate (`1 <= period <= 8`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroStepAccel {
    pub period: usize,
    pub delta: Vec<SignedInt>,
    pub drain_var: usize,
    pub drain_rate: Nat,
    pub exit_threshold: Nat,
    pub max_blocks: Nat,
    pub total_steps: Nat,
    pass_end_affine: Vec<Vec<(SignedInt, SignedInt)>>,
}

fn affine_checked(
    base: &Nat,
    slope: &SignedInt,
    k: &Nat,
    budget: &BitBudget,
) -> Result<Nat, EvalError> {
    let inv = || EvalError::InvalidInput("macro_step: invalid affine step".into());
    let val = if slope.is_zero() || k.is_zero() {
        base.clone()
    } else if slope.is_positive() {
        let mag = slope.to_nat().ok_or_else(inv)?;
        base.add_ref(&mag.checked_mul_budget(k, budget)?)
    } else {
        let mag = slope.neg_ref().to_nat().ok_or_else(inv)?;
        let sub = mag.checked_mul_budget(k, budget)?;
        base.sub_checked(&sub).ok_or_else(inv)?
    };
    budget.check_value_bits(val.bit_len())?;
    Ok(val)
}

impl MacroStepAccel {
    /// Maximum number of full `p`-pass blocks `q <= self.max_blocks` guaranteed to keep
    /// `state[stop_var] > 0` at every intermediate pass boundary `1..=(q * period)`.
    #[must_use]
    pub fn max_blocks_keeping_nonzero(&self, stop_var: usize) -> Nat {
        let mut cap = self.max_blocks.clone();
        for pass_state in &self.pass_end_affine {
            let Some((c_m, d_m)) = pass_state.get(stop_var) else {
                return Nat::ZERO;
            };
            if !c_m.is_positive() {
                return Nat::ZERO;
            }
            if d_m.is_negative() {
                let drop = d_m.neg_ref().to_nat().unwrap_or(Nat::ONE);
                let rem = c_m.sub_ref(&SignedInt::ONE).to_nat().unwrap_or(Nat::ZERO);
                cap = cap.min(rem.div_rem(&drop).0.add_u64(1));
            }
        }
        cap
    }

    /// Apply `blocks` (`<= self.max_blocks`) compressed `p`-pass blocks in `O(width)` exact `Nat` ops.
    #[must_use]
    pub fn apply_blocks(&self, state: &[Nat], blocks: &Nat) -> Option<Vec<Nat>> {
        self.apply_blocks_budget(state, blocks, &BitBudget::unbounded())
            .ok()
    }

    /// Apply `blocks` (`<= self.max_blocks`) compressed `p`-pass blocks under `BitBudget`,
    /// checking `pass_end_affine` at `k = 0` and `k = blocks - 1` plus the final state.
    pub fn apply_blocks_budget(
        &self,
        state: &[Nat],
        blocks: &Nat,
        budget: &BitBudget,
    ) -> Result<Vec<Nat>, EvalError> {
        let inv = || EvalError::InvalidInput("macro_step apply_blocks_budget: invalid args".into());
        if state.len() != self.delta.len() || blocks > &self.max_blocks {
            return Err(inv());
        }
        if blocks.is_zero() {
            check_state_budget(state, budget)?;
            return Ok(state.to_vec());
        }
        let last_k = blocks.sub_u64_checked(1).unwrap();
        for pass_state in &self.pass_end_affine {
            for (c_m, d_m) in pass_state {
                let c = c_m.to_nat().ok_or_else(inv)?;
                budget.check_value_bits(c.bit_len())?;
                if !last_k.is_zero() && !d_m.is_zero() {
                    let _ = affine_checked(&c, d_m, &last_k, budget)?;
                }
            }
        }
        let mut next = Vec::with_capacity(state.len());
        for (sv, dv) in state.iter().zip(&self.delta) {
            next.push(affine_checked(sv, dv, blocks, budget)?);
        }
        check_state_budget(&next, budget)?;
        Ok(next)
    }
}

/// Result of running [`macro_step_eval`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroStepEvalResult {
    pub state: Vec<Nat>,
    pub steps: Nat,
    pub macro_jumps: u64,
    pub macro_steps_skipped: Nat,
    pub literal_steps: u64,
    pub hit_stop_var: bool,
    pub fixed_point: bool,
}

#[inline]
fn tighten_nat_bound(bound: &mut Option<Nat>, candidate: Nat) {
    if bound.as_ref().is_none_or(|cur| candidate < *cur) {
        *bound = Some(candidate);
    }
}

/// Symbolically verify whether a `p`-pass block starting at `s0` with candidate step vector `delta`
/// preserves every guard & delta branch decision for `q >= 2` consecutive blocks, returning the
/// exact maximal verified `MacroStepAccel`.
fn verify_block_symbolically(
    ops: &[CompactOp],
    width: usize,
    s0: &[Nat],
    sp: &[Nat],
    period: usize,
    delta: Vec<SignedInt>,
) -> Option<MacroStepAccel> {
    let mut u_c: Vec<SignedInt> = s0.iter().map(SignedInt::from_nat).collect();
    let mut u_d: Vec<SignedInt> = delta.clone();
    let mut max_q: Option<Nat> = None;
    let mut pass_end_affine: Vec<Vec<(SignedInt, SignedInt)>> = Vec::with_capacity(period);

    for _pass in 0..period {
        for op in ops {
            // 1. Check guards at `k = 0`.
            if let Some(&g) = op
                .guard_slice()
                .iter()
                .find(|&&g| u_c[g as usize].is_zero())
            {
                if !u_d[g as usize].is_zero() {
                    return None;
                }
                continue;
            }
            for &g in op.guard_slice() {
                let gu = g as usize;
                if u_d[gu].is_negative() {
                    let drop = u_d[gu].neg_ref().to_nat()?;
                    let rem = u_c[gu].sub_ref(&SignedInt::ONE).to_nat()?;
                    tighten_nat_bound(&mut max_q, rem.div_rem(&drop).0.add_u64(1));
                }
            }
            // 2. Execute 1-source or 2-source delta symbolically on affine registers `(u_c, u_d)`.
            let (fc, fd) = if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let s = op.sources[0] as usize;
                (
                    core::mem::replace(&mut u_c[s], SignedInt::ZERO),
                    core::mem::replace(&mut u_d[s], SignedInt::ZERO),
                )
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let flow_a = match u_c[a].cmp(&u_c[b]) {
                    core::cmp::Ordering::Less => true,
                    core::cmp::Ordering::Greater => false,
                    core::cmp::Ordering::Equal => u_d[a] <= u_d[b],
                };
                let (lo, hi) = if flow_a { (a, b) } else { (b, a) };
                let slack_c = u_c[hi].sub_ref(&u_c[lo]);
                let slack_d = u_d[hi].sub_ref(&u_d[lo]);
                if slack_c.is_negative() {
                    return None;
                }
                if slack_d.is_negative() {
                    let drop = slack_d.neg_ref().to_nat()?;
                    let sc = slack_c.to_nat()?;
                    tighten_nat_bound(&mut max_q, sc.div_rem(&drop).0.add_u64(1));
                }
                let flow = (
                    core::mem::replace(&mut u_c[lo], SignedInt::ZERO),
                    core::mem::replace(&mut u_d[lo], SignedInt::ZERO),
                );
                (u_c[hi], u_d[hi]) = (slack_c, slack_d);
                flow
            };
            for &t in op.target_slice() {
                let tu = t as usize;
                u_c[tu] = u_c[tu].add_ref(&fc);
                u_d[tu] = u_d[tu].add_ref(&fd);
            }
            if max_q.as_ref().is_some_and(|mq| *mq < Nat::from_u64(2)) {
                return None;
            }
        }
        pass_end_affine.push(u_c.iter().cloned().zip(u_d.iter().cloned()).collect());
    }

    // 3. Exact end-of-block linear invariance check:
    //    `u_end(k) == (s0 + delta) + k * delta` for every coordinate `0..width`.
    for v in 0..width {
        if u_d[v] != delta[v] || u_c[v] != SignedInt::from_nat(&sp[v]) {
            return None;
        }
    }

    // 4. Enforce non-negativity of `s0 + q * delta` on every draining counter and pick limiting `c`.
    let mut drain_var: Option<usize> = None;
    let mut drain_rate = Nat::ZERO;
    let mut best_drain_q: Option<Nat> = None;
    for (v, dv) in delta.iter().enumerate().take(width) {
        if dv.is_negative() {
            let rate = dv.neg_ref().to_nat()?;
            if rate.is_zero() {
                return None;
            }
            let q_v = s0[v].div_rem(&rate).0;
            tighten_nat_bound(&mut max_q, q_v.clone());
            if best_drain_q.as_ref().is_none_or(|best| q_v < *best) {
                best_drain_q = Some(q_v);
                drain_var = Some(v);
                drain_rate = rate;
            }
        }
    }
    let drain_var = drain_var?;
    let q = max_q?;
    if q < Nat::from_u64(2) {
        return None;
    }

    let consumed = drain_rate.mul_ref(&q);
    let exit_threshold = s0[drain_var].sub_checked(&consumed)?;
    let total_steps = q.mul_ref(&Nat::from_u64(period as u64));

    Some(MacroStepAccel {
        period,
        delta,
        drain_var,
        drain_rate,
        exit_threshold,
        max_blocks: q,
        total_steps,
        pass_end_affine,
    })
}

fn detect_macro_step_inner(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    max_p: usize,
    budget: Option<&BitBudget>,
) -> Result<Option<MacroStepAccel>, EvalError> {
    if let Some(b) = budget {
        check_state_budget(initial, b)?;
    }
    if width == 0 || ops.is_empty() || initial.len() != width || max_p == 0 {
        return Ok(None);
    }
    let max_p = max_p.min(MAX_MACRO_PERIOD);
    let mut cur = initial.to_vec();
    for p in 1..=max_p {
        step_ops_nat(ops, &mut cur);
        if let Some(b) = budget {
            check_state_budget(&cur, b)?;
        }
        let delta: Vec<SignedInt> = (0..width)
            .map(|v| SignedInt::from_nat(&cur[v]).sub_ref(&SignedInt::from_nat(&initial[v])))
            .collect();
        if delta.iter().any(SignedInt::is_negative) {
            if let Some(accel) = verify_block_symbolically(ops, width, initial, &cur, p, delta) {
                return Ok(Some(accel));
            }
        } else if cur == initial {
            break;
        }
    }
    Ok(None)
}

/// Detect an exact periodic linear counter-drain loop (`1 <= p <= 8`) starting at `state`
/// that can compress `q >= 2` full `p`-pass blocks into ONE exact `O(1)` `Nat` jump.
#[must_use]
pub fn detect_macro_step(
    ops: &[CompactOp],
    width: usize,
    state: &[Nat],
    max_probe_steps: usize,
) -> Option<MacroStepAccel> {
    detect_macro_step_inner(ops, width, state, max_probe_steps, None)
        .ok()
        .flatten()
}

/// Budget-safe variant of [`detect_macro_step`] enforcing [`check_state_budget`] on `initial`
/// and every lazily probed state `1..=max_p`.
pub fn detect_macro_step_budget(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    max_p: usize,
    budget: &BitBudget,
) -> Result<Option<MacroStepAccel>, EvalError> {
    detect_macro_step_inner(ops, width, initial, max_p, Some(budget))
}

fn try_macro_jump(
    ops: &[CompactOp],
    width: usize,
    state: &[Nat],
    rem_steps: &Nat,
    stop_var: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<(Vec<Nat>, Nat)>, EvalError> {
    let probe_p = rem_steps
        .div_rem_u64(2)
        .0
        .to_u64()
        .map_or(MAX_MACRO_PERIOD, |h| (h as usize).min(MAX_MACRO_PERIOD));
    if probe_p == 0 {
        return Ok(None);
    }
    let Ok(Some(accel)) = detect_macro_step_budget(ops, width, state, probe_p, budget) else {
        return Ok(None);
    };
    let mut q = accel
        .max_blocks
        .clone()
        .min(rem_steps.div_rem_u64(accel.period as u64).0);
    if let Some(sv) = stop_var {
        q = q.min(accel.max_blocks_keeping_nonzero(sv));
    }
    if q < Nat::from_u64(2) {
        return Ok(None);
    }
    let next = accel.apply_blocks_budget(state, &q, budget)?;
    Ok(Some((next, q.mul_ref(&Nat::from_u64(accel.period as u64)))))
}

/// Bounded, budget-safe first-zero solver powered by exact `MacroStepAccel` jumps.
#[allow(clippy::too_many_arguments)]
pub fn try_first_zero_macro_step(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    max_steps: &Nat,
    stop_var: usize,
    budget: &BitBudget,
    max_literal_steps: usize,
    max_macro_jumps: usize,
) -> Result<Option<StopResult>, EvalError> {
    if width == 0 || initial.len() != width || stop_var >= width {
        return Ok(None);
    }
    check_state_budget(initial, budget)?;
    if initial[stop_var].is_zero() {
        return Ok(Some(StopResult::Found(Nat::ZERO)));
    }
    if max_steps.is_zero() {
        return Ok(Some(StopResult::UpTo(Nat::ZERO)));
    }
    let (mut state, mut steps) = (initial.to_vec(), Nat::ZERO);
    let (mut literal_steps, mut macro_jumps) = (0usize, 0usize);
    while steps < *max_steps {
        let rem = max_steps.sub_checked(&steps).unwrap_or(Nat::ZERO);
        if macro_jumps < max_macro_jumps {
            if let Some((next, jumped)) =
                try_macro_jump(ops, width, &state, &rem, Some(stop_var), budget)?
            {
                state = next;
                steps = steps.add_ref(&jumped);
                macro_jumps += 1;
                if state[stop_var].is_zero() {
                    return Ok(Some(StopResult::Found(steps)));
                }
                continue;
            }
        }
        if literal_steps >= max_literal_steps {
            return Ok(None);
        }
        let prev = state.clone();
        step_ops_nat(ops, &mut state);
        check_state_budget(&state, budget)?;
        steps = steps.add_u64(1);
        literal_steps += 1;
        if state[stop_var].is_zero() {
            return Ok(Some(StopResult::Found(steps)));
        }
        if state == prev {
            return Ok(Some(StopResult::Never));
        }
    }
    Ok(Some(StopResult::UpTo(steps)))
}

/// Exact macro-step accelerated evaluator over flat `L0` ops with 100% bit-for-bit parity
/// against literal `step_ops_nat` (including optional `stop_var` first-zero termination).
#[must_use]
pub fn macro_step_eval(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    max_steps: &Nat,
    stop_var: Option<usize>,
) -> MacroStepEvalResult {
    let mut out = MacroStepEvalResult {
        state: initial.to_vec(),
        steps: Nat::ZERO,
        macro_jumps: 0,
        macro_steps_skipped: Nat::ZERO,
        literal_steps: 0,
        hit_stop_var: false,
        fixed_point: false,
    };
    if width == 0 || out.state.len() != width {
        out.fixed_point = true;
        return out;
    }
    let unbounded = BitBudget::unbounded();
    while out.steps < *max_steps {
        if stop_var.is_some_and(|sv| sv < width && out.state[sv].is_zero()) {
            out.hit_stop_var = true;
            return out;
        }
        let rem = max_steps.sub_checked(&out.steps).unwrap_or(Nat::ZERO);
        if let Ok(Some((next, jumped))) =
            try_macro_jump(ops, width, &out.state, &rem, stop_var, &unbounded)
        {
            out.state = next;
            out.steps = out.steps.add_ref(&jumped);
            out.macro_steps_skipped = out.macro_steps_skipped.add_ref(&jumped);
            out.macro_jumps += 1;
            continue;
        }
        let prev = out.state.clone();
        step_ops_nat(ops, &mut out.state);
        out.steps = out.steps.add_u64(1);
        out.literal_steps += 1;
        if out.state == prev {
            out.hit_stop_var = stop_var.is_some_and(|sv| sv < width && out.state[sv].is_zero());
            if !out.hit_stop_var {
                out.steps = max_steps.clone();
            }
            out.fixed_point = true;
            return out;
        }
    }
    out.hit_stop_var = stop_var.is_some_and(|sv| sv < width && out.state[sv].is_zero());
    out
}

// ---------------------------------------------------------------------------
// 4-Stage L0 Screening Funnel (`run_funnel_screen`)
// ---------------------------------------------------------------------------

/// 4-stage L0 screening report (`MonotoneSubTuring` fast-path vs `ZeroTestCapable` deep-path).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct FunnelReport {
    pub start: u64,
    pub count: u64,
    pub stage1_monotone_fast: u64,
    pub stage1_zero_test: u64,
    pub stage2_topology_closed: u64,
    pub stage2_frontier_survivors: u64,
    pub stage3_unique_quotients: usize,
    pub stage3_cache_hits: u64,
    pub stage3_dualities_detected: u64,
    pub stage4_deep_probed: u64,
    pub stage4_macro_accelerated: u64,
    pub stage4_macro_steps_saved: u64,
    pub frontier_pids: Vec<u64>,
    pub general_l0_pids: Vec<u64>,
}

#[inline]
fn is_frontier_class(cls: EngineClass) -> bool {
    matches!(
        cls,
        EngineClass::SynchronizedPairL0
            | EngineClass::PostPass1PrefixL0
            | EngineClass::GradedKerFaceL0
            | EngineClass::OuterD0QuotientL0
            | EngineClass::ConeClosedL0
            | EngineClass::ParametricClosedL0
            | EngineClass::GeneralL0
    )
}

/// Run the 4-stage L0 screening funnel over `[start, start + count)` (`start >= 1`):
/// 1. `< 15 ns` bitmask `MonotoneSubTuring` vs `ZeroTestCapable` screen.
/// 2. Fast stack topology classification (`PureD0`..`ResourceLoop*` closed vs frontier).
/// 3. Semantic `QuotientCache` deduplication & cross-PID duality detection.
/// 4. Deep-path `MacroStep` counter-drain screening on unique `GeneralL0` survivors.
#[must_use]
pub fn run_funnel_screen(start: u64, count: u64) -> FunnelReport {
    let mut rep = FunnelReport {
        start,
        count,
        ..Default::default()
    };
    if count == 0 || start == 0 {
        rep.count = 0;
        return rep;
    }

    let lim = Limits::l0();
    let mut qcache = QuotientCache::new();
    let probe_steps = Nat::from_u64(64);
    let end = start.saturating_add(count);

    for pid in start..end {
        // Stage 1: `< 15 ns` stack-bitmask MonotoneSubTuring vs ZeroTestCapable screen.
        if let Some((stack_ops, len, width)) = decode_l0_u64_stack(pid) {
            let slice = &stack_ops[..len];
            if classify_stack_ops_monotonicity(slice) == MonotonicityClass::MonotoneSubTuring {
                rep.stage1_monotone_fast += 1;
                continue;
            }
            rep.stage1_zero_test += 1;

            // Stage 2: Fast stack topology classification before full IR lowering.
            let (has_d, has_g) = slice.iter().fold((false, false), |(d, g), op| {
                (d | (op.nsrc == 2), g | (op.nguard > 0))
            });
            if classify_decoded_l0_stack(slice, width, has_d, has_g)
                .is_some_and(|cls| !is_frontier_class(cls))
            {
                rep.stage2_topology_closed += 1;
                continue;
            }
        } else {
            // Wide or >32-op fallback.
            let Some(ir) = decode(&Nat::from_u64(pid), &lim, None)
                .ok()
                .and_then(|n| lower_tree(&n).ok())
            else {
                rep.stage1_zero_test += 1;
                rep.stage2_topology_closed += 1;
                continue;
            };
            let mono = ir
                .flat_ops()
                .map_or(MonotonicityClass::ZeroTestCapable, |ops| {
                    classify_ops_monotonicity(ops, ir.width)
                });
            if mono == MonotonicityClass::MonotoneSubTuring {
                rep.stage1_monotone_fast += 1;
                continue;
            }
            rep.stage1_zero_test += 1;
        }

        // Exact IR lowering for Stage-2 survivors / complex cases.
        let Some(ir) = decode(&Nat::from_u64(pid), &lim, None)
            .ok()
            .and_then(|n| lower_tree(&n).ok())
        else {
            rep.stage2_topology_closed += 1;
            continue;
        };
        let cls = classify_region_engine(&ir);
        if !is_frontier_class(cls) {
            rep.stage2_topology_closed += 1;
            continue;
        }

        rep.stage2_frontier_survivors += 1;
        rep.frontier_pids.push(pid);

        // Stage 3: Semantic QuotientCache deduplication & cross-PID duality detection.
        let qhash = compute_quotient_hash(&ir);
        let lookup = qcache.record_or_lookup(qhash, 0, pid.to_string(), cls.label(), None);
        if cls == EngineClass::GeneralL0 {
            rep.general_l0_pids.push(pid);
            if !lookup.is_hit() {
                if let Some(ops) = ir.flat_ops() {
                    rep.stage4_deep_probed += 1;
                    let (w, p0) = (ir.width, vec![Nat::from_u64(2); ir.width]);
                    let r0 = macro_step_eval(ops, w, &p0, &probe_steps, Some(0));
                    let r1 = (r0.macro_jumps == 0).then(|| {
                        let mut p1 = p0;
                        if w > 0 {
                            p1[0] = Nat::from_u64(5);
                        }
                        macro_step_eval(ops, w, &p1, &probe_steps, Some(0))
                    });
                    if r0.macro_jumps + r1.as_ref().map_or(0, |r| r.macro_jumps) > 0 {
                        rep.stage4_macro_accelerated += 1;
                        let skipped = r0
                            .macro_steps_skipped
                            .add_ref(&r1.map_or(Nat::ZERO, |r| r.macro_steps_skipped));
                        rep.stage4_macro_steps_saved = rep
                            .stage4_macro_steps_saved
                            .saturating_add(skipped.to_u64().unwrap_or(u64::MAX));
                    }
                }
            }
        }
    }

    let qstats = qcache.stats();
    rep.stage3_unique_quotients = qstats.entries;
    rep.stage3_cache_hits = qstats.hits;
    rep.stage3_dualities_detected = qstats.dualities_detected;
    rep
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::LimitError;

    fn mk(sources: [u32; 2], targets: [u32; 2], nsrc: u8, ntarget: u8) -> CompactOp {
        CompactOp {
            sources,
            guards: [0, 0],
            targets,
            nsrc,
            nguard: 0,
            ntarget,
        }
    }

    fn bits_budget(bits: u64) -> BitBudget {
        BitBudget {
            max_value_bits: Some(bits),
            ..BitBudget::default()
        }
    }

    fn is_bits<T>(r: &Result<T, EvalError>) -> bool {
        matches!(
            r,
            Err(EvalError::Budget(LimitError::ValueBitsExceeded { .. }))
        )
    }

    #[test]
    fn macro_step_budget_and_cap_safety() {
        let drain_ops = [mk([0, 1], [3, 1], 2, 2), mk([3, 0], [2, 2], 1, 2)];
        let s0 = [100u64, 1, 0, 0].map(Nat::from_u64);
        let (def, b1, b7) = (BitBudget::default(), bits_budget(1), bits_budget(7));
        assert!(is_bits(&detect_macro_step_budget(
            &drain_ops, 4, &s0, 4, &b1
        )));
        let accel = detect_macro_step_budget(&drain_ops, 4, &s0, 4, &def)
            .unwrap()
            .unwrap();
        assert!(is_bits(&accel.apply_blocks_budget(
            &s0,
            &accel.max_blocks,
            &b7
        )));
        let t200 = Nat::from_u64(200);
        assert!(is_bits(&try_first_zero_macro_step(
            &drain_ops, 4, &s0, &t200, 0, &b7, 32, 8
        )));

        let swap = [
            mk([0, 0], [2, 0], 1, 1),
            mk([1, 0], [0, 0], 1, 1),
            mk([2, 0], [1, 0], 1, 1),
        ];
        let (st, big_t) = ([3u64, 5, 0].map(Nat::from_u64), Nat::from_u128(1u128 << 96));
        assert_eq!(
            try_first_zero_macro_step(&swap, 3, &st, &big_t, 0, &def, 32, 8).unwrap(),
            None
        );
        let t5 = Nat::from_u64(5);
        assert_eq!(
            try_first_zero_macro_step(&swap, 3, &st, &t5, 0, &def, 32, 8).unwrap(),
            Some(StopResult::UpTo(t5))
        );
        let fix = [mk([0, 0], [1, 0], 1, 1), mk([1, 0], [0, 0], 1, 1)];
        assert_eq!(
            try_first_zero_macro_step(&fix, 2, &st[..2], &big_t, 0, &def, 16, 4).unwrap(),
            Some(StopResult::Never)
        );
    }

    #[test]
    fn macro_step_exact_busy_beaver_halts() {
        let (bgt, big_t, primes) = (
            BitBudget::default(),
            Nat::from_u128(1u128 << 96),
            [2u64, 3, 5, 7, 11, 13, 17, 19],
        );
        for (pid, expected) in [
            (282_099_293u64, 3_894u64),
            (259_927_990u64, 755_716_588u64),
            (713_655_646u64, 8_601_634_332u64),
        ] {
            let ir =
                lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
            let ops = ir.flat_ops().unwrap();
            let probe: Vec<Nat> = primes[..ir.width]
                .iter()
                .copied()
                .map(Nat::from_u64)
                .collect();
            let res = try_first_zero_macro_step(ops, ir.width, &probe, &big_t, 0, &bgt, 512, 256)
                .unwrap();
            assert_eq!(
                res,
                Some(StopResult::Found(Nat::from_u64(expected))),
                "PID {pid}"
            );
        }
    }
}
