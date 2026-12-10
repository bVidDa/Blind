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

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp};
use serde::Serialize;

use crate::census::{classify_region_engine, EngineClass};
use crate::l0::fast_census::classify_decoded_l0_stack;
use crate::l0::relay_fusion::{
    classify_ops_monotonicity, classify_stack_ops_monotonicity, decode_l0_u64_stack,
    MonotonicityClass,
};
use crate::literal::step_ops_nat;
use crate::pool::quotient_cache::{compute_quotient_hash, QuotientCache};

/// Maximum periodic block length probed by [`detect_macro_step`].
pub const MAX_MACRO_PERIOD: usize = 8;

/// Verified exact `O(1)` linear counter-drain macro-step jump certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroStepAccel {
    /// Block period `p` (`1 <= p <= 8`).
    pub period: usize,
    /// Exact signed per-block state increment vector (`len == width`).
    pub delta: Vec<SignedInt>,
    /// Primary limiting draining counter `c` with `delta[c] < 0`.
    pub drain_var: usize,
    /// Drain magnitude `d = -delta[c] > 0` per `p`-pass block.
    pub drain_rate: Nat,
    /// Exact threshold `state'[c] = state[c] - max_blocks * drain_rate` where the loop exits.
    pub exit_threshold: Nat,
    /// Maximum number of full `p`-pass blocks `q = floor((state[c] - exit_threshold) / d)`
    /// proved safe to compress into one `O(1)` jump (`>= 2`).
    pub max_blocks: Nat,
    /// Total literal passes compressed by taking `max_blocks` (`max_blocks * period`).
    pub total_steps: Nat,
    /// Symbolic affine `(c_m, d_m)` values at each internal pass boundary `m in 0..period`
    /// for exact `stop_var` zero-crossing protection.
    pass_end_affine: Vec<Vec<(SignedInt, SignedInt)>>,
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
                let safe = rem.div_rem(&drop).0.add_u64(1);
                if safe < cap {
                    cap = safe;
                }
            }
        }
        cap
    }

    /// Apply `blocks` (`<= self.max_blocks`) compressed `p`-pass blocks in `O(width)` exact `Nat` ops.
    #[must_use]
    pub fn apply_blocks(&self, state: &[Nat], blocks: &Nat) -> Option<Vec<Nat>> {
        if state.len() != self.delta.len() || blocks > &self.max_blocks {
            return None;
        }
        let mut next = Vec::with_capacity(state.len());
        for (sv, dv) in state.iter().zip(&self.delta) {
            if dv.is_zero() {
                next.push(sv.clone());
            } else if dv.is_positive() {
                let mag = dv.to_nat()?;
                next.push(sv.add_ref(&mag.mul_ref(blocks)));
            } else {
                let mag = dv.neg_ref().to_nat()?;
                let sub = mag.mul_ref(blocks);
                next.push(sv.sub_checked(&sub)?);
            }
        }
        Some(next)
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
    match bound {
        None => *bound = Some(candidate),
        Some(cur) => {
            if candidate < *cur {
                *cur = candidate;
            }
        }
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
            let mut inactive_guard: Option<usize> = None;
            for &g in op.guard_slice() {
                let gu = g as usize;
                if u_c[gu].is_zero() {
                    inactive_guard = Some(gu);
                    break;
                }
            }
            if let Some(gu) = inactive_guard {
                if !u_d[gu].is_zero() {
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
            if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let s = op.sources[0] as usize;
                let fc = core::mem::replace(&mut u_c[s], SignedInt::ZERO);
                let fd = core::mem::replace(&mut u_d[s], SignedInt::ZERO);
                for &t in op.target_slice() {
                    let tu = t as usize;
                    u_c[tu] = u_c[tu].add_ref(&fc);
                    u_d[tu] = u_d[tu].add_ref(&fd);
                }
            } else {
                let a = op.sources[0] as usize;
                let b = op.sources[1] as usize;
                // Choose branch valid at `k = 0` (breaking ties at `u_c[a] == u_c[b]` by `u_d`).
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
                let fc = core::mem::replace(&mut u_c[lo], SignedInt::ZERO);
                let fd = core::mem::replace(&mut u_d[lo], SignedInt::ZERO);
                u_c[hi] = slack_c;
                u_d[hi] = slack_d;
                for &t in op.target_slice() {
                    let tu = t as usize;
                    u_c[tu] = u_c[tu].add_ref(&fc);
                    u_d[tu] = u_d[tu].add_ref(&fd);
                }
            }

            if let Some(ref mq) = max_q {
                if *mq < Nat::from_u64(2) {
                    return None;
                }
            }
        }
        pass_end_affine.push(
            u_c.iter()
                .cloned()
                .zip(u_d.iter().cloned())
                .collect::<Vec<_>>(),
        );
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

/// Detect an exact periodic linear counter-drain loop (`1 <= p <= 8`) starting at `state`
/// that can compress `q >= 2` full `p`-pass blocks into ONE exact `O(1)` `Nat` jump.
#[must_use]
pub fn detect_macro_step(
    ops: &[CompactOp],
    width: usize,
    state: &[Nat],
    max_probe_steps: usize,
) -> Option<MacroStepAccel> {
    if width == 0 || ops.is_empty() || state.len() != width || max_probe_steps == 0 {
        return None;
    }
    let max_p = max_probe_steps.min(MAX_MACRO_PERIOD);
    let mut states: Vec<Vec<Nat>> = Vec::with_capacity(max_p + 1);
    states.push(state.to_vec());
    let mut cur = state.to_vec();
    for _ in 1..=max_p {
        step_ops_nat(ops, &mut cur);
        states.push(cur.clone());
    }

    for p in 1..=max_p {
        let mut delta = Vec::with_capacity(width);
        let mut has_drain = false;
        for v in 0..width {
            let d = SignedInt::from_nat(&states[p][v])
                .sub_ref(&SignedInt::from_nat(&states[0][v]));
            if d.is_negative() {
                has_drain = true;
            }
            delta.push(d);
        }
        if !has_drain {
            continue;
        }
        if let Some(accel) =
            verify_block_symbolically(ops, width, &states[0], &states[p], p, delta)
        {
            return Some(accel);
        }
    }
    None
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
    let mut state = initial.to_vec();
    let mut steps = Nat::ZERO;
    let mut macro_jumps = 0u64;
    let mut macro_steps_skipped = Nat::ZERO;
    let mut literal_steps = 0u64;

    if width == 0 || state.len() != width {
        return MacroStepEvalResult {
            state,
            steps,
            macro_jumps,
            macro_steps_skipped,
            literal_steps,
            hit_stop_var: false,
            fixed_point: true,
        };
    }

    while steps < *max_steps {
        if let Some(sv) = stop_var {
            if sv < width && state[sv].is_zero() {
                return MacroStepEvalResult {
                    state,
                    steps,
                    macro_jumps,
                    macro_steps_skipped,
                    literal_steps,
                    hit_stop_var: true,
                    fixed_point: false,
                };
            }
        }

        let rem_steps = max_steps.sub_checked(&steps).unwrap_or(Nat::ZERO);
        if rem_steps >= Nat::from_u64(2) {
            if let Some(accel) = detect_macro_step(ops, width, &state, MAX_MACRO_PERIOD) {
                let budget_blocks = rem_steps.div_rem_u64(accel.period as u64).0;
                let mut q = accel.max_blocks.clone().min(budget_blocks);
                if let Some(sv) = stop_var {
                    let safe_q = accel.max_blocks_keeping_nonzero(sv);
                    if safe_q < q {
                        q = safe_q;
                    }
                }
                if q >= Nat::from_u64(2) {
                    if let Some(next_state) = accel.apply_blocks(&state, &q) {
                        let jumped = q.mul_ref(&Nat::from_u64(accel.period as u64));
                        state = next_state;
                        steps = steps.add_ref(&jumped);
                        macro_steps_skipped = macro_steps_skipped.add_ref(&jumped);
                        macro_jumps += 1;
                        continue;
                    }
                }
            }
        }

        let prev = state.clone();
        step_ops_nat(ops, &mut state);
        steps = steps.add_u64(1);
        literal_steps += 1;

        if state == prev {
            // Reached an exact fixed point (e.g., halted Minsky machine).
            let hit = stop_var.is_some_and(|sv| sv < width && state[sv].is_zero());
            if !hit {
                steps = max_steps.clone();
            }
            return MacroStepEvalResult {
                state,
                steps,
                macro_jumps,
                macro_steps_skipped,
                literal_steps,
                hit_stop_var: hit,
                fixed_point: true,
            };
        }
    }

    let hit_stop_var = stop_var.is_some_and(|sv| sv < width && state[sv].is_zero());
    MacroStepEvalResult {
        state,
        steps,
        macro_jumps,
        macro_steps_skipped,
        literal_steps,
        hit_stop_var,
        fixed_point: false,
    }
}

// ---------------------------------------------------------------------------
// 4-Stage L0 Screening Funnel (`run_funnel_screen`)
// ---------------------------------------------------------------------------

/// 4-stage L0 screening report (`MonotoneSubTuring` fast-path vs `ZeroTestCapable` deep-path).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FunnelReport {
    pub start: u64,
    pub count: u64,
    /// Stage 1: PIDs statically proven `MonotoneSubTuring` (fast-path WSTS).
    pub stage1_monotone_fast: u64,
    /// Stage 1: PIDs classified `ZeroTestCapable` (forwarded to Stage 2).
    pub stage1_zero_test: u64,
    /// Stage 2: `ZeroTestCapable` PIDs closed immediately by algebraic/topology classification.
    pub stage2_topology_closed: u64,
    /// Stage 2: Frontier survivors forwarded to Stage 3 (`QuotientCache`).
    pub stage2_frontier_survivors: u64,
    /// Stage 3: Distinct semantic quotients among Stage-2 frontier survivors.
    pub stage3_unique_quotients: usize,
    /// Stage 3: Semantic `QuotientCache` hits among Stage-2 frontier survivors.
    pub stage3_cache_hits: u64,
    /// Stage 3: Cross-PID semantic dualities detected by `QuotientCache`.
    pub stage3_dualities_detected: u64,
    /// Stage 4: Unique `GeneralL0` deep-path candidates probed with `MacroStep`.
    pub stage4_deep_probed: u64,
    /// Stage 4: Deep-path candidates accelerated by at least one exact `MacroStep` jump.
    pub stage4_macro_accelerated: u64,
    /// Stage 4: Total literal steps skipped via exact `MacroStep` jumps during deep screening.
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
        stage1_monotone_fast: 0,
        stage1_zero_test: 0,
        stage2_topology_closed: 0,
        stage2_frontier_survivors: 0,
        stage3_unique_quotients: 0,
        stage3_cache_hits: 0,
        stage3_dualities_detected: 0,
        stage4_deep_probed: 0,
        stage4_macro_accelerated: 0,
        stage4_macro_steps_saved: 0,
        frontier_pids: Vec::new(),
        general_l0_pids: Vec::new(),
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
            let mut has_deltas = false;
            let mut has_guards = false;
            for op in slice {
                has_deltas |= op.nsrc == 2;
                has_guards |= op.nguard > 0;
            }
            let fast_cls = classify_decoded_l0_stack(slice, width, has_deltas, has_guards);
            if let Some(cls) = fast_cls {
                if !is_frontier_class(cls) {
                    rep.stage2_topology_closed += 1;
                    continue;
                }
            }
        } else {
            // Wide or >32-op fallback.
            let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
                rep.stage1_zero_test += 1;
                rep.stage2_topology_closed += 1;
                continue;
            };
            let Ok(ir) = lower_tree(&nodes) else {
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
        let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
            rep.stage2_topology_closed += 1;
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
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
                // Stage 4: Deep-path Macro-Step screening on unique GeneralL0 quotients.
                if let Some(ops) = ir.flat_ops() {
                    rep.stage4_deep_probed += 1;
                    let w = ir.width;
                    let p0 = vec![Nat::from_u64(2); w];
                    let mut p1 = vec![Nat::from_u64(2); w];
                    if w > 0 {
                        p1[0] = Nat::from_u64(5);
                    }
                    let r0 = macro_step_eval(ops, w, &p0, &probe_steps, Some(0));
                    let r1 = if r0.macro_jumps > 0 {
                        None
                    } else {
                        Some(macro_step_eval(ops, w, &p1, &probe_steps, Some(0)))
                    };
                    let jumps = r0.macro_jumps + r1.as_ref().map_or(0, |r| r.macro_jumps);
                    if jumps > 0 {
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
