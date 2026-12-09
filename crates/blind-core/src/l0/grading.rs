use core::cmp::Ordering;

use blind_bigint::{BitBudget, Nat, SignedInt as Si};
use blind_ir::{
    classify_l0_topology, find_synchronized_pair, has_finite_prefix_to_covered, prune_dead_at_cut,
    prune_post_pass1, CompactOp, L0Topology,
};

use crate::d0::{GuardFlowPlan, MaskKey};
use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::phase::eval_l0_collaborative;
use crate::l0::resources::{eval_pure_d0, op_can_fire, reachable_from_state};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_LP_OPS: usize = 28;
const MAX_LP_VARS: usize = 28;
const MAX_LP_PIVOTS: usize = 256;
const MAX_RAT_BITS: u64 = 256;
const MAX_PEEL_LAYERS: usize = 4;

/// Exact rational number `num / den` (`den > 0`, `gcd(|num|, den) == 1`) with zero floats.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rat {
    num: Si,
    den: Nat,
}

impl Rat {
    const ZERO: Self = Self {
        num: Si::ZERO,
        den: Nat::ONE,
    };
    const ONE: Self = Self {
        num: Si::ONE,
        den: Nat::ONE,
    };

    #[inline]
    fn from_i64(v: i64) -> Self {
        Self {
            num: Si::from_i64(v),
            den: Nat::ONE,
        }
    }

    #[inline]
    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    #[inline]
    fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    fn normalize(num: Si, den: Nat) -> Self {
        if num.is_zero() {
            return Self::ZERO;
        }
        if den.is_one() {
            return Self { num, den };
        }
        let neg = num.is_negative();
        let abs_n = if neg {
            num.neg_ref().to_nat().unwrap()
        } else {
            num.to_nat().unwrap()
        };
        let g = abs_n.gcd(&den);
        if g.is_one() {
            return Self { num, den };
        }
        let qn = abs_n.div_rem(&g).0;
        let qd = den.div_rem(&g).0;
        let sn = if neg {
            Si::from_nat(&qn).neg_ref()
        } else {
            Si::from_nat(&qn)
        };
        Self { num: sn, den: qd }
    }

    fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if self.den == rhs.den {
            return Self::normalize(self.num.add_ref(&rhs.num), self.den.clone());
        }
        let n = self
            .num
            .mul_ref(&Si::from_nat(&rhs.den))
            .add_ref(&rhs.num.mul_ref(&Si::from_nat(&self.den)));
        Self::normalize(n, self.den.mul_ref(&rhs.den))
    }

    fn sub(&self, rhs: &Self) -> Self {
        if rhs.is_zero() {
            return self.clone();
        }
        self.add(&Self {
            num: rhs.num.neg_ref(),
            den: rhs.den.clone(),
        })
    }

    fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        Self::normalize(self.num.mul_ref(&rhs.num), self.den.mul_ref(&rhs.den))
    }

    fn div(&self, rhs: &Self) -> Self {
        debug_assert!(!rhs.is_zero());
        if self.is_zero() {
            return Self::ZERO;
        }
        let neg = rhs.num.is_negative();
        let rhs_abs = if neg {
            rhs.num.neg_ref().to_nat().unwrap()
        } else {
            rhs.num.to_nat().unwrap()
        };
        let mut n = self.num.mul_ref(&Si::from_nat(&rhs.den));
        if neg {
            n = n.neg_ref();
        }
        Self::normalize(n, self.den.mul_ref(&rhs_abs))
    }

    fn cmp_rat(&self, rhs: &Self) -> Ordering {
        if self.den == rhs.den {
            return self.num.cmp(&rhs.num);
        }
        let lhs_n = self.num.mul_ref(&Si::from_nat(&rhs.den));
        let rhs_n = rhs.num.mul_ref(&Si::from_nat(&self.den));
        lhs_n.cmp(&rhs_n)
    }

    #[inline]
    fn too_large(&self) -> bool {
        self.den.bit_len() > MAX_RAT_BITS
            || self.num.to_nat().map_or_else(
                || self.num.neg_ref().to_nat().unwrap().bit_len(),
                |n| n.bit_len(),
            ) > MAX_RAT_BITS
    }
}

/// Classification of the residual zero-loss face (`kerFace`) after iterative grading peels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KerFaceKind {
    /// Zero delta ops remain on the final zero-loss face (pure D0 / guarded D0).
    PureD0,
    /// Residual face is covered by an exact L0 topology solver (`Nonrenewable`/`FiniteSupply`/`ResourceLoop`/`SynchronizedPair`/`PostPass1`).
    CoveredL0,
    /// Residual face has strictly fewer ops/deltas, though still `GeneralL0`.
    ReducedDelta,
}

/// One certified rational grading layer `w in N^W` partitioning `ops` into `drain_ops` and `ker_ops`.
/// Precomputes `drain_mask`, `pruned_ker_ops`, `ker_d0_ops`, and reusable `GuardFlowPlan` so warm
/// `try_eval_graded` evaluations perform zero redundant pruning or `GuardFlowPlan` construction.
#[derive(Clone, Debug)]
pub struct GradingLayer {
    pub weights: Vec<Nat>,
    pub drain_ops: Vec<usize>,
    pub ker_ops: Vec<CompactOp>,
    pub all_deltas_drain: bool,
    pub strictly_positive_core: bool,
    pub(crate) drain_mask: Vec<bool>,
    pub(crate) pruned_ker_ops: Vec<CompactOp>,
    pub(crate) ker_d0_ops: Vec<CompactOp>,
    pub(crate) ker_guard_flow: Option<GuardFlowPlan>,
}

impl PartialEq for GradingLayer {
    fn eq(&self, other: &Self) -> bool {
        self.weights == other.weights
            && self.drain_ops == other.drain_ops
            && self.ker_ops == other.ker_ops
            && self.all_deltas_drain == other.all_deltas_drain
            && self.strictly_positive_core == other.strictly_positive_core
    }
}

impl Eq for GradingLayer {}

/// Compiled `Clone + Debug` rational grading & `kerFace` peeling plan (storable in `L0PlanCache`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GradingPlan {
    pub width: usize,
    pub layers: Vec<GradingLayer>,
    pub final_ker_ops: Vec<CompactOp>,
    pub final_kind: KerFaceKind,
}

impl GradingPlan {
    #[must_use]
    pub fn is_fully_covered(&self) -> bool {
        matches!(
            self.final_kind,
            KerFaceKind::PureD0 | KerFaceKind::CoveredL0
        )
    }
}

fn sum_weights(vars: &[u32], weights: &[Nat]) -> Option<Nat> {
    let mut acc = Nat::ZERO;
    for &v in vars {
        let idx = v as usize;
        if idx >= weights.len() {
            return None;
        }
        acc = acc.add_ref(&weights[idx]);
    }
    Some(acc)
}

/// Independently verify an exact integer grading vector `w in N^W` against every op.
#[must_use]
pub fn verify_grading(ops: &[CompactOp], width: usize, weights: &[Nat]) -> Option<GradingLayer> {
    if weights.len() != width || weights.iter().all(Nat::is_zero) {
        return None;
    }
    let mut drain_ops = Vec::new();
    let mut ker_ops = Vec::new();
    let mut consumed = vec![false; width];
    for (pc, &op) in ops.iter().enumerate() {
        for &s in op.src_slice() {
            if (s as usize) < width {
                consumed[s as usize] = true;
            }
        }
        let lhs = sum_weights(op.src_slice(), weights)?;
        let rhs = sum_weights(op.target_slice(), weights)?;
        if lhs < rhs {
            return None;
        }
        if lhs > rhs {
            drain_ops.push(pc);
        } else {
            ker_ops.push(op);
        }
    }
    if drain_ops.is_empty() {
        return None;
    }
    let all_deltas_drain = !ker_ops.iter().any(CompactOp::is_delta);
    let strictly_positive_core = (0..width).all(|v| !consumed[v] || !weights[v].is_zero());
    let mut drain_mask = vec![false; ops.len()];
    for &pc in &drain_ops {
        drain_mask[pc] = true;
    }
    let pruned_ker_ops = prune_dead_at_cut(&ker_ops, width);
    let ker_d0_ops: Vec<CompactOp> = if all_deltas_drain {
        ker_ops.clone()
    } else {
        ker_ops
            .iter()
            .copied()
            .filter(|op| !op.is_delta())
            .collect()
    };
    let ker_guard_flow =
        (!ker_d0_ops.is_empty()).then(|| GuardFlowPlan::new(ker_d0_ops.clone(), width));
    Some(GradingLayer {
        weights: weights.to_vec(),
        drain_ops,
        ker_ops,
        all_deltas_drain,
        strictly_positive_core,
        drain_mask,
        pruned_ker_ops,
        ker_d0_ops,
        ker_guard_flow,
    })
}

/// Find the unique maximal relative-interior rational grading `w in N^W` of the cone
/// `{ w >= 0 : A w >= 0 }` via exact rational simplex with Bland's anti-cycling rule.
#[must_use]
pub fn find_maximal_rational_grading(ops: &[CompactOp], width: usize) -> Option<GradingLayer> {
    let m = ops.len();
    if width == 0 || m == 0 || m > MAX_LP_OPS || width > 64 {
        return None;
    }
    let mut active_map = vec![usize::MAX; width];
    let mut act_vars = Vec::new();
    for op in ops {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            let idx = v as usize;
            if idx < width && active_map[idx] == usize::MAX {
                active_map[idx] = act_vars.len();
                act_vars.push(idx);
            }
        }
    }
    let n = act_vars.len();
    if n == 0 || n > MAX_LP_VARS {
        return None;
    }

    // Columns: t[0..n], z[0..n], s[0..m], r[0..m], u[0..m], q[0..n]
    // Rows:
    //   0..m       : -A(t + z) + s + r = 0  (basis = r)
    //   m..2m      : s + u = 1              (basis = u)
    //   2m..2m+n   : t + q = 1              (basis = q)
    let num_rows = 2 * m + n;
    let num_cols = 3 * n + 3 * m;
    let (off_z, off_s, off_r, off_u, off_q) = (n, 2 * n, 2 * n + m, 2 * n + 2 * m, 2 * n + 3 * m);

    let mut tab = vec![vec![Rat::ZERO; num_cols]; num_rows];
    let mut rhs = vec![Rat::ZERO; num_rows];
    let mut basis = vec![0usize; num_rows];
    let mut obj = vec![Rat::ZERO; num_cols];

    for (i, op) in ops.iter().enumerate() {
        let mut row_a = vec![0i64; n];
        for &s in op.src_slice() {
            if let Some(&j) = active_map.get(s as usize).filter(|&&j| j != usize::MAX) {
                row_a[j] += 1;
            }
        }
        for &t in op.target_slice() {
            if let Some(&j) = active_map.get(t as usize).filter(|&&j| j != usize::MAX) {
                row_a[j] -= 1;
            }
        }
        for (j, &aij) in row_a.iter().enumerate() {
            if aij != 0 {
                let neg_a = Rat::from_i64(-aij);
                tab[i][j] = neg_a.clone();
                tab[i][off_z + j] = neg_a;
            }
        }
        tab[i][off_s + i] = Rat::ONE;
        tab[i][off_r + i] = Rat::ONE;
        basis[i] = off_r + i;

        tab[m + i][off_s + i] = Rat::ONE;
        tab[m + i][off_u + i] = Rat::ONE;
        rhs[m + i] = Rat::ONE;
        basis[m + i] = off_u + i;
        obj[off_s + i] = Rat::ONE;
    }
    for j in 0..n {
        tab[2 * m + j][j] = Rat::ONE;
        tab[2 * m + j][off_q + j] = Rat::ONE;
        rhs[2 * m + j] = Rat::ONE;
        basis[2 * m + j] = off_q + j;
        obj[j] = Rat::ONE;
    }

    for _ in 0..MAX_LP_PIVOTS {
        // Bland's rule: smallest-index entering column with reduced cost > 0.
        let Some(enter) = obj.iter().position(Rat::is_positive) else {
            break;
        };
        let mut leave: Option<(usize, Rat)> = None;
        for r in 0..num_rows {
            if !tab[r][enter].is_positive() {
                continue;
            }
            let ratio = rhs[r].div(&tab[r][enter]);
            let better = match &leave {
                None => true,
                Some((best_r, best_ratio)) => match ratio.cmp_rat(best_ratio) {
                    Ordering::Less => true,
                    Ordering::Equal => basis[r] < basis[*best_r],
                    Ordering::Greater => false,
                },
            };
            if better {
                leave = Some((r, ratio));
            }
        }
        let (leave_r, _) = leave?;
        let piv = tab[leave_r][enter].clone();
        for cell in &mut tab[leave_r] {
            if !cell.is_zero() {
                *cell = cell.div(&piv);
            }
        }
        rhs[leave_r] = rhs[leave_r].div(&piv);
        if rhs[leave_r].too_large() {
            return None;
        }
        for r in 0..num_rows {
            if r == leave_r || tab[r][enter].is_zero() {
                continue;
            }
            let f = tab[r][enter].clone();
            for c in 0..num_cols {
                if !tab[leave_r][c].is_zero() {
                    let delta = f.mul(&tab[leave_r][c]);
                    tab[r][c] = tab[r][c].sub(&delta);
                    if tab[r][c].too_large() {
                        return None;
                    }
                }
            }
            let dr = f.mul(&rhs[leave_r]);
            rhs[r] = rhs[r].sub(&dr);
        }
        if !obj[enter].is_zero() {
            let f = obj[enter].clone();
            for c in 0..num_cols {
                if !tab[leave_r][c].is_zero() {
                    let delta = f.mul(&tab[leave_r][c]);
                    obj[c] = obj[c].sub(&delta);
                }
            }
        }
        basis[leave_r] = enter;
    }

    // Extract exact rational weights w[j] = t[j] + z[j] and clear denominators.
    let mut col_vals = vec![Rat::ZERO; num_cols];
    for r in 0..num_rows {
        col_vals[basis[r]] = rhs[r].clone();
    }
    let mut w_rat = Vec::with_capacity(n);
    let mut lcm_den = Nat::ONE;
    for j in 0..n {
        let wj = col_vals[j].add(&col_vals[off_z + j]);
        if wj.num.is_negative() {
            return None;
        }
        let g = lcm_den.gcd(&wj.den);
        lcm_den = lcm_den.div_rem(&g).0.mul_ref(&wj.den);
        w_rat.push(wj);
    }
    let mut raw_nat: Vec<Nat> = Vec::with_capacity(n);
    let mut g_all = Nat::ZERO;
    for wj in &w_rat {
        let scaled = wj.num.to_nat()?.mul_ref(&lcm_den.div_rem(&wj.den).0);
        if !scaled.is_zero() {
            g_all = if g_all.is_zero() {
                scaled.clone()
            } else {
                g_all.gcd(&scaled)
            };
        }
        raw_nat.push(scaled);
    }
    if g_all.is_zero() {
        return None;
    }
    let mut weights = vec![Nat::ZERO; width];
    for (j, &orig_v) in act_vars.iter().enumerate() {
        weights[orig_v] = if g_all.is_one() {
            raw_nat[j].clone()
        } else {
            raw_nat[j].div_rem(&g_all).0
        };
    }
    verify_grading(ops, width, &weights)
}

pub(crate) fn is_ker_face_covered(ops: &[CompactOp], width: usize) -> KerFaceKind {
    if ops.is_empty() || !ops.iter().any(CompactOp::is_delta) {
        return KerFaceKind::PureD0;
    }
    let pruned = prune_dead_at_cut(ops, width);
    if pruned.is_empty() || !pruned.iter().any(CompactOp::is_delta) {
        return KerFaceKind::PureD0;
    }
    if !matches!(classify_l0_topology(&pruned, width), L0Topology::GeneralL0) {
        return KerFaceKind::CoveredL0;
    }
    if find_synchronized_pair(&pruned, width).is_some()
        || has_finite_prefix_to_covered(&pruned, width)
    {
        return KerFaceKind::CoveredL0;
    }
    if let Some(tail) = prune_post_pass1(&pruned, width) {
        if !matches!(classify_l0_topology(&tail, width), L0Topology::GeneralL0)
            || find_synchronized_pair(&tail, width).is_some()
        {
            return KerFaceKind::CoveredL0;
        }
    }
    KerFaceKind::ReducedDelta
}

/// Compile an iterative exact rational grading & `kerFace` peeling plan for `ops`.
#[must_use]
pub fn compile_grading_plan(ops: &[CompactOp], width: usize) -> Option<GradingPlan> {
    if ops.is_empty() || width == 0 || !ops.iter().any(CompactOp::is_delta) {
        return None;
    }
    let mut cur = ops.to_vec();
    let mut layers = Vec::new();
    for _ in 0..MAX_PEEL_LAYERS {
        let Some(layer) = find_maximal_rational_grading(&cur, width) else {
            break;
        };
        let next_ker = layer.pruned_ker_ops.clone();
        let done = next_ker.is_empty()
            || !next_ker.iter().any(CompactOp::is_delta)
            || next_ker.len() >= cur.len();
        layers.push(layer);
        cur = next_ker;
        if done || is_ker_face_covered(&cur, width) != KerFaceKind::ReducedDelta {
            break;
        }
    }
    if layers.is_empty() {
        return None;
    }
    let final_kind = is_ker_face_covered(&cur, width);
    Some(GradingPlan {
        width,
        layers,
        final_ker_ops: cur,
        final_kind,
    })
}

fn any_active_op_can_fire_in_pass(
    ops: &[CompactOp],
    drain_mask: &[bool],
    width: usize,
    entry_mask: &MaskKey,
    include_ker_deltas: bool,
) -> bool {
    let mut live = vec![false; width];
    for (v, slot) in live.iter_mut().enumerate() {
        *slot = entry_mask.test(v);
    }
    for (pc, op) in ops.iter().enumerate() {
        let can_fire = op.src_slice().iter().all(|&s| live[s as usize])
            && op.guard_slice().iter().all(|&g| live[g as usize]);
        if can_fire && (drain_mask[pc] || (include_ker_deltas && op.is_delta())) {
            return true;
        }
        if can_fire {
            if !op.is_delta() {
                live[op.sources[0] as usize] = false;
            }
            for &t in op.target_slice() {
                live[t as usize] = true;
            }
        }
    }
    false
}

fn drain_permanently_dead(cur_ops: &[CompactOp], layer: &GradingLayer, state: &[Nat]) -> bool {
    let reach = reachable_from_state(&layer.ker_ops, state);
    layer
        .drain_ops
        .iter()
        .all(|&pc| !op_can_fire(&cur_ops[pc], &reach))
}

fn eval_potential(weights: &[Nat], state: &[Nat]) -> Nat {
    let mut acc = Nat::ZERO;
    for (w, x) in weights.iter().zip(state) {
        if !w.is_zero() && !x.is_zero() {
            acc = acc.add_ref(&w.mul_ref(x));
        }
    }
    acc
}

fn combine_done(done: &Nat, mut tail: EvalResult) -> EvalResult {
    tail.steps = done.add_ref(&tail.steps);
    tail.first_zero = match tail.first_zero {
        StopResult::Found(t) => StopResult::Found(done.add_ref(&t)),
        StopResult::UpTo(t) => StopResult::UpTo(done.add_ref(&t)),
        StopResult::Never => StopResult::Never,
    };
    tail
}

const MAX_DRAIN_PROBE: usize = 64;
const MAX_SILENT_PROBE: usize = 16;

/// Soundly evaluate `ops` by peeling sequentially across ALL compiled `plan.layers` (`0..=4`),
/// using exact potential `Phi(x) = w . x`, `GuardFlowPlan` dormancy jumps when draining ops
/// (and kernel deltas) are temporarily silent, and exact `kerFace` handoff on exhaustion.
pub fn try_eval_graded(
    ops: &[CompactOp],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    plan: &GradingPlan,
) -> Result<Option<EvalResult>, EvalError> {
    let width = plan.width;
    if steps.is_zero() || plan.layers.is_empty() {
        return Ok(None);
    }

    let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let mut cur_ops = ops.to_vec();
    let mut peeled_any = false;

    for layer in &plan.layers {
        if layer.drain_ops.is_empty()
            || layer.drain_mask.len() != cur_ops.len()
            || layer.drain_ops.iter().any(|&pc| pc >= cur_ops.len())
        {
            break;
        }
        let drain_mask = &layer.drain_mask;
        let mut phi = eval_potential(&layer.weights, &state);
        if phi.is_zero() || drain_permanently_dead(&cur_ops, layer, &state) {
            cur_ops = layer.pruned_ker_ops.clone();
            peeled_any = true;
            if cur_ops.is_empty() {
                break;
            }
            continue;
        }

        let include_ker_deltas = !layer.all_deltas_drain;
        let mut cached_gf: Option<GuardFlowPlan> = None;
        let (mut drain_steps, mut silent_steps) = (0usize, 0usize);
        let mut peeled_this_layer = false;

        while !rem.is_zero() {
            // 1. If neither draining ops nor kernel deltas can fire this pass, jump across D0 dormancy.
            let entry = MaskKey::from_state(&state);
            if !any_active_op_can_fire_in_pass(
                &cur_ops,
                drain_mask,
                width,
                &entry,
                include_ker_deltas,
            ) {
                if layer.ker_d0_ops.is_empty() {
                    return Ok(Some(EvalResult {
                        values: state,
                        steps: done.add_ref(&rem),
                        first_zero: StopResult::Never,
                        terminated: false,
                    }));
                }
                let gf = cached_gf.get_or_insert_with(|| {
                    layer
                        .ker_guard_flow
                        .clone()
                        .unwrap_or_else(|| GuardFlowPlan::new(layer.ker_d0_ops.clone(), width))
                });
                let pred_res =
                    gf.evaluate_until_predicate(&state, &rem, stop_variable, budget, |mask| {
                        any_active_op_can_fire_in_pass(
                            &cur_ops,
                            drain_mask,
                            width,
                            mask,
                            include_ker_deltas,
                        )
                    })?;
                if pred_res.eval.terminated || !pred_res.triggered || pred_res.eval.steps == rem {
                    return Ok(Some(combine_done(&done, pred_res.eval)));
                }
                done = done.add_ref(&pred_res.eval.steps);
                rem = rem.sub_checked(&pred_res.eval.steps).unwrap();
                state = pred_res.eval.values;
                phi = eval_potential(&layer.weights, &state);
                (drain_steps, silent_steps) = (0, 0);
                if phi.is_zero() || drain_permanently_dead(&cur_ops, layer, &state) {
                    peeled_this_layer = true;
                    break;
                }
            }

            if drain_steps >= MAX_DRAIN_PROBE || silent_steps >= MAX_SILENT_PROBE {
                if peeled_any && cur_ops.len() < ops.len() {
                    let tail = eval_l0_collaborative(
                        &cur_ops,
                        width,
                        &state,
                        &rem,
                        stop_variable,
                        budget,
                        enable_dynamic,
                    )?;
                    return Ok(Some(combine_done(&done, tail)));
                }
                return Ok(None);
            }

            // 2. Execute one exact pass and update exact potential Phi(x) = w . x.
            let prev_state = state.clone();
            step_ops_nat(&cur_ops, &mut state);
            check_state_budget(&state, budget)?;
            done = done.add_u64(1);
            rem = rem.sub_u64_checked(1).unwrap();

            if let Some(sv) = stop_variable {
                if state[sv].is_zero() {
                    return Ok(Some(EvalResult {
                        values: state,
                        steps: done.clone(),
                        first_zero: StopResult::Found(done),
                        terminated: true,
                    }));
                }
            }
            if rem.is_zero() {
                let fz = match stop_variable {
                    Some(sv)
                        if try_prove_never_after_horizon(&cur_ops, width, &state, sv, budget) =>
                    {
                        StopResult::Never
                    }
                    Some(_) => StopResult::UpTo(done.clone()),
                    None => StopResult::Never,
                };
                return Ok(Some(EvalResult {
                    values: state,
                    steps: done,
                    first_zero: fz,
                    terminated: false,
                }));
            }

            // Cert 1: Exact 1-step fixed point (`state == prev_state`).
            if state == prev_state {
                return Ok(Some(EvalResult {
                    values: state,
                    steps: done.add_ref(&rem),
                    first_zero: StopResult::Never,
                    terminated: false,
                }));
            }

            let next_phi = eval_potential(&layer.weights, &state);
            if next_phi < phi {
                drain_steps += 1;
                silent_steps = 0;
            } else {
                silent_steps += 1;
            }
            phi = next_phi;

            // Cert 2: `Phi == 0` OR `drain_ops` permanently unreachable from `ker_ops` -> peel layer!
            if phi.is_zero() || drain_permanently_dead(&cur_ops, layer, &state) {
                peeled_this_layer = true;
                break;
            }
        }

        if peeled_this_layer {
            cur_ops = layer.pruned_ker_ops.clone();
            peeled_any = true;
            if cur_ops.is_empty() || rem.is_zero() {
                break;
            }
        } else {
            break;
        }
    }

    if !peeled_any {
        return Ok(None);
    }
    if rem.is_zero() {
        let fz = match stop_variable {
            Some(sv) if try_prove_never_after_horizon(&cur_ops, width, &state, sv, budget) => {
                StopResult::Never
            }
            Some(_) => StopResult::UpTo(done.clone()),
            None => StopResult::Never,
        };
        return Ok(Some(EvalResult {
            values: state,
            steps: done,
            first_zero: fz,
            terminated: false,
        }));
    }
    let tail = if cur_ops.is_empty() {
        EvalResult {
            values: state,
            steps: rem,
            first_zero: StopResult::Never,
            terminated: false,
        }
    } else if !cur_ops.iter().any(CompactOp::is_delta) {
        eval_pure_d0(&cur_ops, width, &state, &rem, stop_variable, budget)?
    } else {
        eval_l0_collaborative(
            &cur_ops,
            width,
            &state,
            &rem,
            stop_variable,
            budget,
            enable_dynamic,
        )?
    };
    Ok(Some(combine_done(&done, tail)))
}
