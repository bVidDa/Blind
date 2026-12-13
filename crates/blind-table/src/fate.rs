//! Asymptotic fate classifier `G^(inf)(p, s)` for La Gran Tabla.
//!
//! Classifies each cell into `Fixed`, `Periodic(u32)`, `Halts(u32)`, `ProvedNever(String)`,
//! `Diverges`, or `Open` with zero oracle discrepancies using:
//! - Fast `u64` / `u128` orbit simulation with inline Brent cycle detection,
//! - Row-level `SupportGraph` and `NoReachableConsumer` short-circuits,
//! - Sound monotone/guarded-D0 ray divergence verification,
//! - Independently verified `prove_never_certificate` / `prove_never_region_certificate`
//!   and `Pool::first_zero_until` acceleration with per-row certificate reuse.

use blind_bigint::{BitBudget, Nat};
use blind_core::d0::{MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use blind_core::literal::{step_ops_nat, step_region_literal, try_step_ops_u128, try_step_ops_u64};
use blind_core::proof_cert::{prove_never_region_certificate, ProofAxiom};
use blind_core::{prove_never_certificate, Pool, StopResult};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

use crate::classify::FastHashMap;
use crate::godel::{GodelSieveWindow, OpNoOpFilter};

const DEFAULT_FATE_MAX_STEPS: u32 = 256;
const FAST_SIM_STEPS: u32 = 64;
const HIER_SIM_STEPS: u32 = 128;

/// Asymptotic fate classification `G^(inf)(p, s)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FateKind {
    Fixed,
    Periodic(u32),
    Halts(u32),
    ProvedNever(String),
    Diverges,
    Open,
}

impl FateKind {
    /// Canonical byte code for `TableWindowResult::codes` in `TableMode::Fate`.
    #[inline]
    #[must_use]
    pub const fn code(&self) -> u8 {
        match self {
            Self::Fixed => 0,
            Self::Periodic(_) => 1,
            Self::Halts(_) => 2,
            Self::ProvedNever(_) => 3,
            Self::Diverges => 4,
            Self::Open => 5,
        }
    }
}

/// Detailed fate classification result for a single `(p, s)` cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FateOutcome {
    pub kind: FateKind,
    pub magnitude: u8,
    pub detail: String,
}

impl FateOutcome {
    fn fixed(steps: u32) -> Self {
        Self {
            kind: FateKind::Fixed,
            magnitude: steps.min(255) as u8,
            detail: if steps == 0 {
                "Fixed point (immediate no-op)".to_string()
            } else {
                format!("Fixed point reached in {steps} step(s)")
            },
        }
    }

    fn periodic(period: u32) -> Self {
        Self {
            kind: FateKind::Periodic(period),
            magnitude: period.min(255) as u8,
            detail: format!("Periodic orbit of minimal period {period}"),
        }
    }

    fn halts(steps: u32) -> Self {
        Self {
            kind: FateKind::Halts(steps),
            magnitude: steps.min(255) as u8,
            detail: format!("Halts: variable 0 reaches 0 at step {steps}"),
        }
    }

    fn proved_never(axiom: String) -> Self {
        let detail = format!("ProvedNever via {axiom}");
        Self {
            kind: FateKind::ProvedNever(axiom),
            magnitude: 1,
            detail,
        }
    }

    fn diverges(reason: &str) -> Self {
        Self {
            kind: FateKind::Diverges,
            magnitude: 255,
            detail: format!("Diverges: {reason}"),
        }
    }

    fn open(steps: u32) -> Self {
        Self {
            kind: FateKind::Open,
            magnitude: 0,
            detail: format!("Open after {steps} step(s)"),
        }
    }
}

/// Per-row precomputed acceleration context amortized across all columns of the row.
pub struct RowFateCtx<'a> {
    pub ops: Option<&'a [CompactOp]>,
    pub region: Option<&'a RegionIr>,
    pub width: usize,
    pub filter: OpNoOpFilter,
    pub has_deltas: bool,
    pub has_guards: bool,
    pub var0_consumed: bool,
    pub d0_support: Option<SupportGraph>,
    pub cached_farkas: Vec<Vec<i64>>,
    pub cached_ir: Option<Arc<RegionIr>>,
}

impl<'a> RowFateCtx<'a> {
    #[must_use]
    pub fn from_flat(ops: &'a [CompactOp], width: usize) -> Self {
        let filter = OpNoOpFilter::from_flat_ops(ops, width);
        let has_deltas = ops.iter().any(CompactOp::is_delta);
        let has_guards = ops.iter().any(|o| o.nguard > 0);
        let var0_consumed = ops.iter().any(|o| o.src_slice().contains(&0));
        let d0_support = if !has_deltas && !has_guards && width > 0 && width <= 64 {
            let mat = NatMatrix::from_d0_ops(ops, width);
            Some(SupportGraph::new(SupportMatrix::from_nat_matrix(&mat)))
        } else {
            None
        };
        Self {
            ops: Some(ops),
            region: None,
            width,
            filter,
            has_deltas,
            has_guards,
            var0_consumed,
            d0_support,
            cached_farkas: Vec::new(),
            cached_ir: None,
        }
    }

    #[must_use]
    pub fn from_region(region: &'a RegionIr) -> Self {
        if let Some(ops) = region.flat_ops() {
            let mut ctx = Self::from_flat(ops, region.width);
            ctx.region = Some(region);
            return ctx;
        }
        Self {
            ops: None,
            region: Some(region),
            width: region.width,
            filter: OpNoOpFilter::from_flat_ops(&[], region.width),
            has_deltas: region.has_deltas,
            has_guards: region.has_guards,
            var0_consumed: true,
            d0_support: None,
            cached_farkas: Vec::new(),
            cached_ir: None,
        }
    }

    /// Classify a `u64` initial state (fast path for Gödel and small Morton coordinates).
    pub fn classify_u64(
        &mut self,
        x0: &[u64],
        max_steps: Option<u32>,
        pool: &mut Pool,
    ) -> FateOutcome {
        let limit = max_steps.unwrap_or(DEFAULT_FATE_MAX_STEPS).max(1);
        let width = self.width;
        if width == 0 {
            return FateOutcome::fixed(0);
        }
        let Some(ops) = self.ops else {
            let xn: Vec<Nat> = x0.iter().copied().map(Nat::from_u64).collect();
            return self.classify_nat(&xn, Some(limit), pool);
        };
        if ops.is_empty() {
            return FateOutcome::fixed(0);
        }

        // O(1) no-op short-circuit.
        if self.filter.enabled {
            let mut nz = 0u128;
            for (i, &v) in x0.iter().enumerate() {
                if v != 0 {
                    nz |= 1u128 << i;
                }
            }
            if self.filter.is_guaranteed_noop(nz) {
                return FateOutcome::fixed(0);
            }
        }

        let check_halt = x0[0] > 0;
        let fast_cap = limit.min(FAST_SIM_STEPS);
        match sim_flat_u64(ops, x0, fast_cap, check_halt) {
            SimResult::Outcome(o) => o,
            SimResult::OverflowAt {
                steps_done,
                state_u64,
            } => {
                self.finish_after_overflow(ops, x0, steps_done, &state_u64, limit, check_halt, pool)
            }
            SimResult::Unresolved { state_after } => {
                // Fast PureD0 SupportGraph exact decision before spending more steps.
                if check_halt {
                    if !self.var0_consumed {
                        return FateOutcome::proved_never("NoReachableConsumer".to_string());
                    }
                    if let Some(sg) = &mut self.d0_support {
                        let mask = mask_key_from_u64(x0);
                        match sg.first_zero(&mask, 0) {
                            StopResult::Never => {
                                return FateOutcome::proved_never("SupportGraph".to_string());
                            }
                            StopResult::Found(k) => {
                                let steps =
                                    k.to_u64().unwrap_or(u32::MAX as u64).min(u32::MAX as u64)
                                        as u32;
                                return FateOutcome::halts(steps);
                            }
                            StopResult::UpTo(_) => {}
                        }
                    }
                }

                // Extended u64 simulation up to `limit` (very fast: ~1-2 us).
                if limit > fast_cap {
                    match sim_flat_u64(ops, &state_after, limit - fast_cap, check_halt) {
                        SimResult::Outcome(o) => {
                            return adjust_outcome_offset(o, fast_cap);
                        }
                        SimResult::OverflowAt {
                            steps_done,
                            state_u64,
                        } => {
                            return self.finish_after_overflow(
                                ops,
                                x0,
                                fast_cap + steps_done,
                                &state_u64,
                                limit,
                                check_halt,
                                pool,
                            );
                        }
                        SimResult::Unresolved {
                            state_after: late_state,
                        } => {
                            return self.resolve_slow_u64(
                                ops,
                                x0,
                                &late_state,
                                limit,
                                check_halt,
                                pool,
                            );
                        }
                    }
                }

                self.resolve_slow_u64(ops, x0, &state_after, limit, check_halt, pool)
            }
        }
    }

    /// Classify an arbitrary-precision `Nat` initial state.
    pub fn classify_nat(
        &mut self,
        x0: &[Nat],
        max_steps: Option<u32>,
        pool: &mut Pool,
    ) -> FateOutcome {
        if let Some(x64) = x0.iter().map(Nat::to_u64).collect::<Option<Vec<u64>>>() {
            return self.classify_u64(&x64, max_steps, pool);
        }
        let limit = max_steps.unwrap_or(DEFAULT_FATE_MAX_STEPS).max(1);
        let width = self.width;
        if width == 0 {
            return FateOutcome::fixed(0);
        }
        let check_halt = !x0[0].is_zero();

        if let Some(ops) = self.ops {
            if ops.is_empty() {
                return FateOutcome::fixed(0);
            }
            if check_halt && !self.var0_consumed {
                // Check if immediately fixed (1 step).
                let mut y1 = x0.to_vec();
                step_ops_nat(ops, &mut y1);
                if y1 == x0 {
                    return FateOutcome::fixed(0);
                }
                return FateOutcome::proved_never("NoReachableConsumer".to_string());
            }
            // Fast PureD0 SupportGraph check.
            if check_halt {
                if let Some(sg) = &mut self.d0_support {
                    let mask = mask_key_from_nat(x0);
                    match sg.first_zero(&mask, 0) {
                        StopResult::Never => {
                            let mut y1 = x0.to_vec();
                            step_ops_nat(ops, &mut y1);
                            if y1 == x0 {
                                return FateOutcome::fixed(0);
                            }
                            return FateOutcome::proved_never("SupportGraph".to_string());
                        }
                        StopResult::Found(k) => {
                            let steps =
                                k.to_u64().unwrap_or(u32::MAX as u64).min(u32::MAX as u64) as u32;
                            return FateOutcome::halts(steps);
                        }
                        StopResult::UpTo(_) => {}
                    }
                }
            }
            // Bounded Nat simulation with Brent cycle detection.
            let budget = BitBudget {
                max_value_bits: Some(16_384),
                ..BitBudget::default()
            };
            let nat_cap = limit.min(HIER_SIM_STEPS);
            match sim_flat_nat(ops, x0, nat_cap, check_halt, &budget) {
                NatSimResult::Outcome(o) => return o,
                NatSimResult::Unresolved(late) => {
                    if !check_halt && !self.has_deltas {
                        if let Some(reason) = detect_d0_divergence_nat(ops, &late, self.has_guards)
                        {
                            return FateOutcome::diverges(reason);
                        }
                    }
                    if check_halt {
                        if let Some(o) = self.try_prove_never_flat(ops, x0, pool) {
                            return o;
                        }
                    }
                    return FateOutcome::open(nat_cap);
                }
            }
        }

        // Hierarchical `RegionIr` path.
        let Some(region) = self.region else {
            return FateOutcome::open(0);
        };
        let budget = BitBudget {
            max_value_bits: Some(16_384),
            ..BitBudget::default()
        };
        let sim_cap = limit.min(HIER_SIM_STEPS);
        let mut state = x0.to_vec();
        let mut tortoise = state.clone();
        let mut power = 1u32;
        let mut lam = 0u32;

        for step in 1..=sim_cap {
            let prev = state.clone();
            if step_region_literal(region, &mut state, &budget).is_err() {
                break;
            }
            if check_halt && state[0].is_zero() {
                return FateOutcome::halts(step);
            }
            if state == prev {
                return FateOutcome::fixed(step - 1);
            }
            lam += 1;
            if state == tortoise {
                return if lam == 1 {
                    FateOutcome::fixed(step - 1)
                } else {
                    FateOutcome::periodic(lam)
                };
            }
            if lam == power {
                tortoise.clone_from(&state);
                power = power.saturating_mul(2);
                lam = 0;
            }
        }

        if check_halt {
            if let Ok(StopResult::Found(k)) =
                pool.first_zero_until(region, x0, &Nat::from_u64(4096), 0)
            {
                let steps = k.to_u64().unwrap_or(u32::MAX as u64).min(u32::MAX as u64) as u32;
                return FateOutcome::halts(steps);
            }
            if let Some(cert) = prove_never_region_certificate(region, x0, 0, None) {
                return FateOutcome::proved_never(axiom_name(&cert.axiom));
            }
        }
        FateOutcome::open(sim_cap)
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_after_overflow(
        &mut self,
        ops: &[CompactOp],
        x0: &[u64],
        steps_done: u32,
        state_u64: &[u64],
        limit: u32,
        check_halt: bool,
        pool: &mut Pool,
    ) -> FateOutcome {
        let mut s128: Vec<u128> = state_u64.iter().copied().map(u128::from).collect();
        let mut tortoise = s128.clone();
        let mut power = 1u32;
        let mut lam = 0u32;
        let rem = limit.saturating_sub(steps_done).min(64);
        let mut prev = s128.clone();
        for step in 1..=rem {
            prev.copy_from_slice(&s128);
            if !try_step_ops_u128(ops, &mut s128) {
                break;
            }
            if check_halt && s128[0] == 0 {
                return FateOutcome::halts(steps_done + step);
            }
            if s128 == prev {
                return FateOutcome::fixed(steps_done + step - 1);
            }
            lam += 1;
            if s128 == tortoise {
                return if lam == 1 {
                    FateOutcome::fixed(steps_done + step - 1)
                } else {
                    FateOutcome::periodic(lam)
                };
            }
            if lam == power {
                tortoise.copy_from_slice(&s128);
                power = power.saturating_mul(2);
                lam = 0;
            }
        }
        let xn: Vec<Nat> = x0.iter().copied().map(Nat::from_u64).collect();
        let late_nat: Vec<Nat> = s128.iter().copied().map(Nat::from_u128).collect();
        if !check_halt && !self.has_deltas {
            if let Some(reason) = detect_d0_divergence_nat(ops, &late_nat, self.has_guards) {
                return FateOutcome::diverges(reason);
            }
        }
        if check_halt {
            if let Some(o) = self.try_prove_never_flat(ops, &xn, pool) {
                return o;
            }
        }
        FateOutcome::open(limit)
    }

    fn resolve_slow_u64(
        &mut self,
        ops: &[CompactOp],
        x0: &[u64],
        late_state: &[u64],
        limit: u32,
        check_halt: bool,
        pool: &mut Pool,
    ) -> FateOutcome {
        if check_halt {
            // Fast reuse of cached Farkas hyperplane certificates from earlier columns in this row!
            for y in &self.cached_farkas {
                if farkas_dot_pos_u64(y, x0) {
                    return FateOutcome::proved_never("FarkasDual".to_string());
                }
            }
            let xn: Vec<Nat> = x0.iter().copied().map(Nat::from_u64).collect();
            if let Some(o) = self.try_prove_never_flat(ops, &xn, pool) {
                return o;
            }
            return FateOutcome::open(limit);
        }

        // `x0[0] == 0`: check sound monotone / guarded-D0 divergence ray!
        if !self.has_deltas {
            if let Some(reason) = detect_d0_divergence_u64(ops, late_state, self.has_guards) {
                return FateOutcome::diverges(reason);
            }
        }
        FateOutcome::open(limit)
    }

    fn try_prove_never_flat(
        &mut self,
        ops: &[CompactOp],
        x0: &[Nat],
        pool: &mut Pool,
    ) -> Option<FateOutcome> {
        let width = self.width;
        if let Some(cert) = prove_never_certificate(ops, width, x0, 0, None) {
            if let ProofAxiom::FarkasDual { ref y, .. } = cert.axiom {
                if self.cached_farkas.len() < 4
                    && !self.cached_farkas.contains(y)
                    && is_universal_farkas(y, ops)
                {
                    self.cached_farkas.push(y.clone());
                }
            }
            return Some(FateOutcome::proved_never(axiom_name(&cert.axiom)));
        }
        // Fallback: fast Pool accelerator up to 4096 steps for delayed halting or Never proof.
        let ir = self
            .cached_ir
            .get_or_insert_with(|| region_from_flat_ops(ops.to_vec(), width));
        match pool.first_zero_until(ir, x0, &Nat::from_u64(4096), 0) {
            Ok(StopResult::Found(k)) => {
                let steps = k.to_u64().unwrap_or(u32::MAX as u64).min(u32::MAX as u64) as u32;
                Some(FateOutcome::halts(steps))
            }
            Ok(StopResult::Never) => Some(FateOutcome::proved_never("PoolAccelerator".to_string())),
            _ => None,
        }
    }
}

enum SimResult {
    Outcome(FateOutcome),
    OverflowAt {
        steps_done: u32,
        state_u64: Vec<u64>,
    },
    Unresolved {
        state_after: Vec<u64>,
    },
}

enum NatSimResult {
    Outcome(FateOutcome),
    Unresolved(Vec<Nat>),
}

fn sim_flat_u64(ops: &[CompactOp], x0: &[u64], limit: u32, check_halt: bool) -> SimResult {
    let mut state = x0.to_vec();
    let mut prev = x0.to_vec();
    let mut tortoise = x0.to_vec();
    let mut power = 1u32;
    let mut lam = 0u32;

    for step in 1..=limit {
        prev.copy_from_slice(&state);
        if !try_step_ops_u64(ops, &mut state) {
            return SimResult::OverflowAt {
                steps_done: step - 1,
                state_u64: prev,
            };
        }
        if check_halt && state[0] == 0 {
            return SimResult::Outcome(FateOutcome::halts(step));
        }
        if state == prev {
            return SimResult::Outcome(FateOutcome::fixed(step - 1));
        }
        lam += 1;
        if state == tortoise {
            return if lam == 1 {
                SimResult::Outcome(FateOutcome::fixed(step - 1))
            } else {
                SimResult::Outcome(FateOutcome::periodic(lam))
            };
        }
        if lam == power {
            tortoise.copy_from_slice(&state);
            power = power.saturating_mul(2);
            lam = 0;
        }
    }
    SimResult::Unresolved { state_after: state }
}

fn sim_flat_nat(
    ops: &[CompactOp],
    x0: &[Nat],
    limit: u32,
    check_halt: bool,
    budget: &BitBudget,
) -> NatSimResult {
    let mut state = x0.to_vec();
    let mut prev = x0.to_vec();
    let mut tortoise = x0.to_vec();
    let mut power = 1u32;
    let mut lam = 0u32;

    for step in 1..=limit {
        prev.clone_from(&state);
        step_ops_nat(ops, &mut state);
        if state
            .iter()
            .any(|v| budget.check_value_bits(v.bit_len()).is_err())
        {
            return NatSimResult::Unresolved(prev);
        }
        if check_halt && state[0].is_zero() {
            return NatSimResult::Outcome(FateOutcome::halts(step));
        }
        if state == prev {
            return NatSimResult::Outcome(FateOutcome::fixed(step - 1));
        }
        lam += 1;
        if state == tortoise {
            return if lam == 1 {
                NatSimResult::Outcome(FateOutcome::fixed(step - 1))
            } else {
                NatSimResult::Outcome(FateOutcome::periodic(lam))
            };
        }
        if lam == power {
            tortoise.clone_from(&state);
            power = power.saturating_mul(2);
            lam = 0;
        }
    }
    NatSimResult::Unresolved(state)
}

fn adjust_outcome_offset(o: FateOutcome, offset: u32) -> FateOutcome {
    match o.kind {
        FateKind::Halts(k) => FateOutcome::halts(offset.saturating_add(k)),
        FateKind::Fixed => {
            let total = offset.saturating_add(o.magnitude as u32);
            FateOutcome::fixed(total)
        }
        _ => o,
    }
}

/// Sound monotone/guarded-D0 ray divergence detector on `u64` states.
///
/// Proves unbounded divergence iff there exists period `L in 1..=16` such that:
/// 1. `x_{L} >= x_0` coordinatewise with `d = x_L - x_0 != 0`,
/// 2. If `has_guards`: support masks `supp(x_j) == supp(x_{L+j})` for all `0 <= j < L`,
///    and `supp(x_{2L}) == supp(x_L)` (locking the exact linear matrix `M_L` forever),
/// 3. `x_{2L} - x_L >= d` coordinatewise (`M_L d >= d != 0`), guaranteeing `x_{nL} >= x_0 + n*d -> inf`.
fn detect_d0_divergence_u64(
    ops: &[CompactOp],
    start: &[u64],
    has_guards: bool,
) -> Option<&'static str> {
    let max_l = 16usize;
    let mut traj: Vec<Vec<u64>> = Vec::with_capacity(max_l * 2 + 1);
    traj.push(start.to_vec());
    let mut cur = start.to_vec();
    for _ in 0..(max_l * 2) {
        if !try_step_ops_u64(ops, &mut cur) {
            break;
        }
        traj.push(cur.clone());
    }
    for l in 1..=max_l {
        if 2 * l >= traj.len() {
            break;
        }
        let s0 = &traj[0];
        let s1 = &traj[l];
        let s2 = &traj[2 * l];
        let mut any_strict = false;
        let mut mono = true;
        for i in 0..s0.len() {
            if s1[i] < s0[i] || s2[i] < s1[i] {
                mono = false;
                break;
            }
            let d1 = s1[i] - s0[i];
            let d2 = s2[i] - s1[i];
            if d2 < d1 {
                mono = false;
                break;
            }
            if d1 > 0 {
                any_strict = true;
            }
        }
        if !mono || !any_strict {
            continue;
        }
        if has_guards {
            let supp_ok = (0..=l).all(|j| {
                traj[j]
                    .iter()
                    .zip(traj[j + l].iter())
                    .all(|(&a, &b)| (a == 0) == (b == 0))
            });
            if !supp_ok {
                continue;
            }
        }
        return Some(if has_guards {
            "Guarded-D0 monotone ray"
        } else {
            "Pure-D0 monotone ray"
        });
    }
    None
}

fn detect_d0_divergence_nat(
    ops: &[CompactOp],
    start: &[Nat],
    has_guards: bool,
) -> Option<&'static str> {
    let max_l = 8usize;
    let mut traj: Vec<Vec<Nat>> = Vec::with_capacity(max_l * 2 + 1);
    traj.push(start.to_vec());
    let mut cur = start.to_vec();
    for _ in 0..(max_l * 2) {
        step_ops_nat(ops, &mut cur);
        traj.push(cur.clone());
    }
    for l in 1..=max_l {
        let s0 = &traj[0];
        let s1 = &traj[l];
        let s2 = &traj[2 * l];
        let mut any_strict = false;
        let mut mono = true;
        for i in 0..s0.len() {
            if s1[i] < s0[i] || s2[i] < s1[i] {
                mono = false;
                break;
            }
            let d1 = s1[i].sub_checked(&s0[i]).unwrap();
            let d2 = s2[i].sub_checked(&s1[i]).unwrap();
            if d2 < d1 {
                mono = false;
                break;
            }
            if !d1.is_zero() {
                any_strict = true;
            }
        }
        if !mono || !any_strict {
            continue;
        }
        if has_guards {
            let supp_ok = (0..=l).all(|j| {
                traj[j]
                    .iter()
                    .zip(traj[j + l].iter())
                    .all(|(a, b)| a.is_zero() == b.is_zero())
            });
            if !supp_ok {
                continue;
            }
        }
        return Some(if has_guards {
            "Guarded-D0 monotone ray"
        } else {
            "Pure-D0 monotone ray"
        });
    }
    None
}

#[inline]
fn is_universal_farkas(y: &[i64], ops: &[CompactOp]) -> bool {
    if y.is_empty() || y[0] <= 0 || y[1..].iter().any(|&v| v > 0) {
        return false;
    }
    for op in ops {
        let mut dot: i128 = 0;
        for &s in op.src_slice() {
            dot -= y[s as usize] as i128;
        }
        for &t in op.target_slice() {
            dot += y[t as usize] as i128;
        }
        if dot < 0 {
            return false;
        }
    }
    true
}

#[inline]
fn farkas_dot_pos_u64(y: &[i64], x: &[u64]) -> bool {
    if y.len() != x.len() {
        return false;
    }
    let mut sum: i128 = 0;
    for (&yi, &xi) in y.iter().zip(x.iter()) {
        let Some(p) = (yi as i128).checked_mul(xi as i128) else {
            return false;
        };
        let Some(s) = sum.checked_add(p) else {
            return false;
        };
        sum = s;
    }
    sum > 0
}

#[inline]
fn mask_key_from_u64(x: &[u64]) -> MaskKey {
    let mut bits = 0u64;
    for (i, &v) in x.iter().enumerate().take(64) {
        if v != 0 {
            bits |= 1u64 << i;
        }
    }
    MaskKey::from_u64(bits)
}

#[inline]
fn mask_key_from_nat(x: &[Nat]) -> MaskKey {
    let mut bits = 0u64;
    for (i, v) in x.iter().enumerate().take(64) {
        if !v.is_zero() {
            bits |= 1u64 << i;
        }
    }
    MaskKey::from_u64(bits)
}

fn axiom_name(axiom: &ProofAxiom) -> String {
    match axiom {
        ProofAxiom::NoReachableConsumer => "NoReachableConsumer".to_string(),
        ProofAxiom::FarkasDual { .. } => "FarkasDual".to_string(),
        ProofAxiom::ModularInvariant { .. } => "ModularInvariant".to_string(),
        ProofAxiom::RecurrentGuardLock { .. } => "RecurrentGuardLock".to_string(),
        ProofAxiom::OctagonInvariant(_) => "OctagonInvariant".to_string(),
        ProofAxiom::EuclideanDivisibility(_) => "EuclideanDivisibility".to_string(),
        ProofAxiom::GeometricSaturation(_) => "GeometricSaturation".to_string(),
        ProofAxiom::PeriodicOrbit(_) => "PeriodicOrbit".to_string(),
        ProofAxiom::PositiveRegimeLock(_) => "PositiveRegimeLock".to_string(),
        ProofAxiom::ConeRouterLock(_) => "ConeRouterLock".to_string(),
        ProofAxiom::PassModularInvariant { .. } => "PassModularInvariant".to_string(),
        ProofAxiom::PeriodicAffineStride(_) => "PeriodicAffineStride".to_string(),
        ProofAxiom::PassLinearInvariant(_) => "PassLinearInvariant".to_string(),
        ProofAxiom::ModularEpochReturn(_) => "ModularEpochReturn".to_string(),
        ProofAxiom::SinkProjected { .. } => "SinkProjected".to_string(),
        ProofAxiom::HierarchicalItsSummary(_) => "HierarchicalItsSummary".to_string(),
        ProofAxiom::HierarchicalMultiLocIts(_) => "HierarchicalMultiLocIts".to_string(),
        ProofAxiom::SemigroupGrowthWitness { .. } => "SemigroupGrowthWitness".to_string(),
    }
}

/// Evaluate fate for a single row across all `cols` columns in Gödel mode with deduplication.
pub fn eval_godel_row_fate(
    ctx: &mut RowFateCtx<'_>,
    sieve: &GodelSieveWindow,
    max_steps: Option<u32>,
    pool: &mut Pool,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
    fate_counts: &mut [u64; 6],
) -> (u64, u64) {
    let cols = sieve.cols;
    let width = ctx.width;
    if width == 0 {
        codes_out.fill(FateKind::Fixed.code());
        mags_out.fill(0);
        fate_counts[0] += cols as u64;
        return (cols as u64, 1);
    }

    let mut memo: FastHashMap<&[u64], (u8, u8)> = FastHashMap::default();
    let mut unique_evals = 0u64;

    for j in 0..cols {
        let slice = &sieve.vals[j * sieve.width..j * sieve.width + width];
        let (code, mag) = if let Some(&hit) = memo.get(slice) {
            hit
        } else {
            unique_evals += 1;
            let outcome = ctx.classify_u64(slice, max_steps, pool);
            let pair = (outcome.kind.code(), outcome.magnitude);
            memo.insert(slice, pair);
            pair
        };
        codes_out[j] = code;
        mags_out[j] = mag;
        fate_counts[code as usize] += 1;
    }

    (cols as u64, unique_evals)
}
