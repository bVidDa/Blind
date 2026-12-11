//! Shared zero-float helpers and multi-component dispatchers for Wave 33 parametric L0 axioms
//! (`EuclideanDivisibility` and `GeometricSaturation`).

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology};
use smallvec::SmallVec;

use crate::l0::cone_algebra::{
    step_symbolic_ops, swap_work_budget, Cone, LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::euclidean_never::{
    is_euclidean_component_closed, try_eval_euclidean, try_prove_never_euclidean,
};
use crate::l0::geometric_accel::{
    is_geometric_component_closed, try_eval_geometric, try_prove_never_geometric,
};
use crate::l0::resources::eval_l0_component;
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

/// RAII guard giving every parametric symbolic analysis a fresh, history-independent budget.
pub(super) struct WorkBudgetReset(u32);

impl WorkBudgetReset {
    pub(super) fn new(cap: u32) -> Self {
        Self(swap_work_budget(cap))
    }
}

impl Drop for WorkBudgetReset {
    fn drop(&mut self) {
        swap_work_budget(self.0);
    }
}

/// Variables appearing ONLY in `guard_slice()` (never consumed as source or written as target).
pub(super) fn find_ro_guards(ops: &[CompactOp], width: usize) -> Vec<usize> {
    let (mut is_g, mut is_rw) = (vec![false; width], vec![false; width]);
    for op in ops {
        for &g in op.guard_slice() {
            is_g[g as usize] = true;
        }
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            is_rw[v as usize] = true;
        }
    }
    (0..width).filter(|&v| is_g[v] && !is_rw[v]).collect()
}

pub(super) fn apply_ro_guard_mask(ops: &[CompactOp], ro: &[usize], mask: u32) -> Vec<CompactOp> {
    let mut out = Vec::with_capacity(ops.len());
    'op: for op in ops {
        let mut new_g: SmallVec<[u32; 4]> = SmallVec::new();
        for &g in op.guard_slice() {
            if let Some(pos) = ro.iter().position(|&r| r == g as usize) {
                if ((mask >> pos) & 1) == 0 {
                    continue 'op;
                }
            } else {
                new_g.push(g);
            }
        }
        out.push(CompactOp::from_slices(
            op.src_slice(),
            &new_g,
            op.target_slice(),
        ));
    }
    out
}

pub(super) fn resolve_ro_guards_for_state(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
) -> Vec<CompactOp> {
    let mut eff = prune_dead_at_cut(ops, width);
    loop {
        let ro = find_ro_guards(&eff, width);
        if ro.is_empty() || ro.len() > 32 {
            break;
        }
        let mut mask = 0u32;
        for (i, &g) in ro.iter().enumerate() {
            if !initial[g].is_zero() {
                mask |= 1 << i;
            }
        }
        eff = prune_dead_at_cut(&apply_ro_guard_mask(&eff, &ro, mask), width);
    }
    eff
}

pub(super) fn split_connected_components(ops: &[CompactOp], width: usize) -> Vec<Vec<CompactOp>> {
    if ops.len() <= 1 || width == 0 {
        return if ops.is_empty() {
            Vec::new()
        } else {
            vec![ops.to_vec()]
        };
    }
    let mut parent: Vec<usize> = (0..width).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    for op in ops {
        let mut first = None;
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            let vu = v as usize;
            if let Some(f) = first {
                let (rf, rv) = (find(&mut parent, f), find(&mut parent, vu));
                if rf != rv {
                    parent[rv] = rf;
                }
            } else {
                first = Some(vu);
            }
        }
    }
    let (mut roots, mut comps): (Vec<usize>, Vec<Vec<CompactOp>>) = (Vec::new(), Vec::new());
    for &op in ops {
        let Some(&v0) = op
            .src_slice()
            .first()
            .or_else(|| op.guard_slice().first())
            .or_else(|| op.target_slice().first())
        else {
            continue;
        };
        let r = find(&mut parent, v0 as usize);
        if let Some(i) = roots.iter().position(|&x| x == r) {
            comps[i].push(op);
        } else {
            roots.push(r);
            comps.push(vec![op]);
        }
    }
    comps
}

pub(super) fn component_for_var(
    ops: &[CompactOp],
    width: usize,
    sv: usize,
) -> Option<Vec<CompactOp>> {
    split_connected_components(ops, width)
        .into_iter()
        .find(|comp| {
            comp.iter().any(|op| {
                op.src_slice()
                    .iter()
                    .chain(op.guard_slice())
                    .chain(op.target_slice())
                    .any(|&v| v as usize == sv)
            })
        })
}

pub(super) fn comp_var_mask(ops: &[CompactOp], width: usize) -> Vec<bool> {
    let mut used = vec![false; width];
    for op in ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            used[v as usize] = true;
        }
    }
    used
}

pub(super) fn eval_linexpr_signed(e: &LinExpr, core_x: &[Nat]) -> SignedInt {
    let (s, mag) = e.eval_nat_sign(core_x);
    if s > 0 {
        SignedInt::from_nat(&mag)
    } else if s < 0 {
        SignedInt::from_nat(&mag).neg_ref()
    } else {
        SignedInt::ZERO
    }
}

pub(super) fn cone_from_spec(
    k: usize,
    zero_mask: u8,
    pos_mask: u8,
    ineqs_raw: &[(Vec<i64>, bool)],
) -> Option<Cone> {
    if k == 0 || k > MAX_CORE_VARS || (zero_mask & pos_mask) != 0 || ineqs_raw.len() > 10 {
        return None;
    }
    let valid_bits = if k == 8 { u8::MAX } else { (1u8 << k) - 1 };
    if (zero_mask & !valid_bits) != 0 || (pos_mask & !valid_bits) != 0 {
        return None;
    }
    let mut ineqs = SmallVec::new();
    for (coeffs, strict) in ineqs_raw {
        if coeffs.len() != k || coeffs.contains(&i64::MIN) {
            return None;
        }
        let mut c = [0i64; MAX_CORE_VARS];
        c[..k].copy_from_slice(coeffs);
        ineqs.push((LinExpr { c }, *strict));
    }
    Some(Cone {
        k,
        zero_mask,
        pos_mask,
        has_eq: ineqs.len() >= 2,
        ineqs,
    })
}

pub(super) fn cone_to_ineqs_vec(cone: &Cone) -> Vec<(Vec<i64>, bool)> {
    cone.ineqs
        .iter()
        .map(|&(e, st)| (e.c[..cone.k].to_vec(), st))
        .collect()
}

pub(super) fn state_enters_cone(child_cone: &Cone, st: &[LinExpr], target: &Cone) -> bool {
    let k = target.k;
    for (i, expr) in st.iter().enumerate().take(k) {
        if (target.zero_mask >> i) & 1 != 0 && !matches!(child_cone.classify_sign(expr), Sign::Zero)
        {
            return false;
        }
        if (target.pos_mask >> i) & 1 != 0 && !matches!(child_cone.classify_sign(expr), Sign::Pos) {
            return false;
        }
    }
    for &(ineq, strict) in &target.ineqs {
        let Some(subst) = ineq.compose(st, k) else {
            return false;
        };
        let s = child_cone.classify_sign(&subst);
        if (strict && !matches!(s, Sign::Pos))
            || (!strict && !matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg))
        {
            return false;
        }
    }
    true
}

pub(super) fn core_vec(core_vars: &[usize], state: &[Nat]) -> SmallVec<[Nat; MAX_CORE_VARS]> {
    core_vars.iter().map(|&v| state[v].clone()).collect()
}

pub(super) fn build_var_indices(
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
) -> (Vec<Option<usize>>, Vec<Option<usize>>) {
    let (mut ci, mut si) = (vec![None; width], vec![None; width]);
    for (idx, &gv) in core_vars.iter().enumerate() {
        ci[gv] = Some(idx);
    }
    for (idx, &sv) in sink_vars.iter().enumerate() {
        si[sv] = Some(idx);
    }
    (ci, si)
}

pub(super) fn find_eq_pairs(
    cone: &Cone,
    st: &[LinExpr],
    zm: u8,
    k: usize,
) -> SmallVec<[(usize, usize); 3]> {
    let mut eqs = SmallVec::new();
    for i in 0..k {
        if (zm >> i) & 1 != 0 {
            continue;
        }
        for j in (i + 1)..k {
            if (zm >> j) & 1 != 0 {
                continue;
            }
            if cone.exprs_equal(&st[i], &st[j]) {
                eqs.push((i, j));
                if eqs.len() >= 2 {
                    return eqs;
                }
            }
        }
    }
    eqs
}

pub(super) fn step_cone_single_leaf(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    cone: &Cone,
) -> Option<PassOut> {
    let k = core_vars.len();
    let (ci, si) = build_var_indices(width, core_vars, sink_vars);
    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k)
        .map(|i| {
            if (cone.zero_mask >> i) & 1 != 0 {
                LinExpr::ZERO
            } else {
                LinExpr::unit(i)
            }
        })
        .collect();
    let mut out = Vec::new();
    step_symbolic_ops(
        ops,
        0,
        0,
        &ci,
        &si,
        cone.clone(),
        init_core,
        vec![LinExpr::ZERO; sink_vars.len()],
        &mut out,
        2,
    )?;
    if out.len() != 1 {
        return None;
    }
    let leaf = out.pop().unwrap();
    let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    state_enters_cone(cone, &id_core, &leaf.cone).then_some(leaf)
}

pub(super) fn core_matches_masked(
    core_vars: &[usize],
    a: &[Nat],
    b: &[Nat],
    latched_mask: u8,
) -> bool {
    core_vars.iter().enumerate().all(|(i, &gv)| {
        if (latched_mask >> i) & 1 != 0 {
            !b[gv].is_zero() && a[gv] >= b[gv]
        } else {
            a[gv] == b[gv]
        }
    })
}

pub(super) fn add_linear_accs(
    core_vars: &[usize],
    sink_vars: &[usize],
    latched_mask: u8,
    state: &mut [Nat],
    snap: &[Nat],
    reps: &Nat,
    budget: &BitBudget,
) -> Result<(), EvalError> {
    for (i, &gv) in core_vars.iter().enumerate() {
        if (latched_mask >> i) & 1 != 0 {
            let d = state[gv].sub_checked(&snap[gv]).unwrap();
            if !d.is_zero() {
                state[gv] = state[gv].add_ref(&d.mul_ref(reps));
                budget.check_value_bits(state[gv].bit_len())?;
            }
        }
    }
    for &sv in sink_vars {
        let d = state[sv].sub_checked(&snap[sv]).unwrap();
        if !d.is_zero() {
            state[sv] = state[sv].add_ref(&d.mul_ref(reps));
            budget.check_value_bits(state[sv].bit_len())?;
        }
    }
    Ok(())
}

pub(super) struct EvalStepper<'a> {
    pub ops: &'a [CompactOp],
    pub state: Vec<Nat>,
    pub done: Nat,
    pub rem: Nat,
    pub sv: Option<usize>,
    pub budget: &'a BitBudget,
}

impl<'a> EvalStepper<'a> {
    pub(super) fn new(
        ops: &'a [CompactOp],
        initial: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
        budget: &'a BitBudget,
    ) -> Self {
        Self {
            ops,
            state: initial.to_vec(),
            done: Nat::ZERO,
            rem: steps.clone(),
            sv,
            budget,
        }
    }

    pub(super) fn step_one(&mut self) -> Result<Option<EvalResult>, EvalError> {
        step_ops_nat(self.ops, &mut self.state);
        check_state_budget(&self.state, self.budget)?;
        self.done = self.done.add_u64(1);
        self.rem = self.rem.sub_u64_checked(1).unwrap();
        if let Some(sv) = self.sv {
            if self.state[sv].is_zero() {
                return Ok(Some(EvalResult {
                    values: self.state.clone(),
                    steps: self.done.clone(),
                    first_zero: StopResult::Found(self.done.clone()),
                    terminated: true,
                }));
            }
        }
        Ok(None)
    }

    pub(super) fn step_n(&mut self, n: usize) -> Result<Option<EvalResult>, EvalError> {
        for _ in 0..n {
            if self.rem.is_zero() {
                return Ok(None);
            }
            if let Some(hit) = self.step_one()? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    pub(super) fn finish(&self, never: bool) -> EvalResult {
        let fz = if never || self.sv.is_none() {
            StopResult::Never
        } else {
            StopResult::UpTo(self.done.clone())
        };
        EvalResult {
            values: self.state.clone(),
            steps: self.done.clone(),
            first_zero: fz,
            terminated: false,
        }
    }

    pub(super) fn offset_tail(&self, mut tail: EvalResult) -> EvalResult {
        tail.steps = self.done.add_ref(&tail.steps);
        tail.first_zero = match tail.first_zero {
            StopResult::Found(t) => StopResult::Found(self.done.add_ref(&t)),
            StopResult::UpTo(t) => StopResult::UpTo(self.done.add_ref(&t)),
            StopResult::Never => StopResult::Never,
        };
        tail
    }

    pub(super) fn eval_periodic_tail(
        &mut self,
        core_vars: &[usize],
        sink_vars: &[usize],
        period: usize,
        latched_mask: u8,
    ) -> Result<Option<EvalResult>, EvalError> {
        let snap = self.state.clone();
        if let Some(hit) = self.step_n(period)? {
            return Ok(Some(hit));
        }
        if self.rem.is_zero() {
            return Ok(Some(self.finish(false)));
        }
        if !core_matches_masked(core_vars, &self.state, &snap, latched_mask) {
            return Ok(None);
        }
        let (q, r) = self.rem.div_rem_u64(period as u64);
        if !q.is_zero() {
            add_linear_accs(
                core_vars,
                sink_vars,
                latched_mask,
                &mut self.state,
                &snap,
                &q,
                self.budget,
            )?;
            self.done = self.done.add_ref(&q.mul_ref(&Nat::from_u64(period as u64)));
            self.rem = Nat::from_u64(r);
        }
        if let Some(hit) = self.step_n(r as usize)? {
            return Ok(Some(hit));
        }
        Ok(Some(self.finish(true)))
    }
}

pub(super) fn latched_pos_mask(core_vars: &[usize], never_src_mask: u8, state: &[Nat]) -> u8 {
    never_src_mask
        & (0..core_vars.len()).fold(0u8, |a, i| {
            if !state[core_vars[i]].is_zero() {
                a | (1 << i)
            } else {
                a
            }
        })
}

pub(super) fn step_lit_pos(ops: &[CompactOp], state: &mut [Nat], sv: usize, n: usize) -> bool {
    for _ in 0..n {
        step_ops_nat(ops, state);
        if state[sv].is_zero() {
            return false;
        }
    }
    true
}

pub(super) fn find_hist_periodic(
    cone: &Cone,
    cur: &[LinExpr],
    hist: &[SmallVec<[LinExpr; MAX_CORE_VARS]>],
    k: usize,
    latched_now: u8,
) -> Option<(usize, u8)> {
    (0..hist.len()).rev().find_map(|p| {
        let lb = (0..k).fold(0u8, |a, i| {
            if ((latched_now >> i) & 1 != 0) && matches!(cone.classify_sign(&hist[p][i]), Sign::Pos)
            {
                a | (1 << i)
            } else {
                a
            }
        });
        cone.states_equal_masked(cur, &hist[p], lb)
            .then_some((p, lb))
    })
}

pub(super) fn state_sign_masks(cone: &Cone, core: &[LinExpr], k: usize) -> (u8, u8) {
    let (mut zm, mut pm) = (0u8, 0u8);
    for (i, e) in core.iter().enumerate().take(k) {
        match cone.classify_sign(e) {
            Sign::Zero => zm |= 1 << i,
            Sign::Pos => pm |= 1 << i,
            _ => {}
        }
    }
    (zm, pm)
}

pub(super) fn candidate_saturated_cones(child_cone: &Cone, st: &[LinExpr], k: usize) -> Vec<Cone> {
    let (zm, pm) = state_sign_masks(child_cone, st, k);
    let (mut eq_ineqs, mut ge_ineqs, mut sum_ineqs) = (
        SmallVec::<[(LinExpr, bool); 10]>::new(),
        SmallVec::<[(LinExpr, bool); 10]>::new(),
        SmallVec::<[(LinExpr, bool); 10]>::new(),
    );
    for i in 0..k {
        if (zm >> i) & 1 != 0 {
            continue;
        }
        for j in 0..k {
            if i == j || (zm >> j) & 1 != 0 {
                continue;
            }
            for mult in 1i64..=3 {
                if mult == 1 && i > j {
                    continue;
                }
                let mut rhs = st[j];
                if rhs.c[..k]
                    .iter_mut()
                    .all(|c| c.checked_mul(mult).map(|v| *c = v).is_some())
                    && child_cone.exprs_equal(&st[i], &rhs)
                    && eq_ineqs.len() + 2 <= 8
                {
                    let (mut p, mut n) = (LinExpr::ZERO, LinExpr::ZERO);
                    (p.c[i], p.c[j], n.c[i], n.c[j]) = (1, -mult, -1, mult);
                    eq_ineqs.push((p, false));
                    eq_ineqs.push((n, false));
                }
            }
            if st[i]
                .sub(&st[j], k)
                .is_some_and(|d| matches!(child_cone.classify_sign(&d), Sign::Pos | Sign::NonNeg))
                && ge_ineqs.len() < 6
            {
                let mut e = LinExpr::ZERO;
                (e.c[i], e.c[j]) = (1, -1);
                ge_ineqs.push((e, false));
            }
            for l in (j + 1)..k {
                if l == i || (zm >> l) & 1 != 0 {
                    continue;
                }
                if st[j]
                    .add(&st[l], k)
                    .and_then(|jl| st[i].sub(&jl, k))
                    .is_some_and(|d| {
                        matches!(child_cone.classify_sign(&d), Sign::Pos | Sign::NonNeg)
                    })
                    && sum_ineqs.len() < 4
                {
                    let mut e = LinExpr::ZERO;
                    (e.c[i], e.c[j], e.c[l]) = (1, -1, -1);
                    sum_ineqs.push((e, false));
                }
            }
        }
    }
    let mut out = Vec::with_capacity(8);
    for pm_use in [0u8, pm] {
        out.push(Cone::from_masks(k, zm, pm_use));
        if !eq_ineqs.is_empty() {
            out.push(Cone {
                k,
                zero_mask: zm,
                pos_mask: pm_use & !zm,
                has_eq: true,
                ineqs: eq_ineqs.clone(),
            });
        }
        if !ge_ineqs.is_empty() {
            let mut c = eq_ineqs.clone();
            for &g in &ge_ineqs {
                if c.len() < 10 {
                    c.push(g);
                }
            }
            out.push(Cone {
                k,
                zero_mask: zm,
                pos_mask: pm_use & !zm,
                has_eq: !eq_ineqs.is_empty(),
                ineqs: c,
            });
        }
        if !sum_ineqs.is_empty() {
            let mut c = sum_ineqs.clone();
            for &g in &ge_ineqs {
                if c.len() < 10 {
                    c.push(g);
                }
            }
            out.push(Cone {
                k,
                zero_mask: zm,
                pos_mask: pm_use & !zm,
                has_eq: false,
                ineqs: c,
            });
        }
        if pm_use == pm {
            break;
        }
    }
    out
}

/// Static exact check: is a flat L0 program closed under Wave 33 parametric axioms
/// (`EuclideanDivisibility` and/or `GeometricSaturation`, with disjoint-component & RO-guard support)?
#[must_use]
pub fn is_parametric_closed_l0(ops: &[CompactOp], width: usize) -> bool {
    let pruned = prune_dead_at_cut(ops, width);
    if pruned.is_empty() || width == 0 {
        return false;
    }
    let comps = split_connected_components(&pruned, width);
    let mut used_param = false;
    for comp in &comps {
        if !matches!(classify_l0_topology(comp, width), L0Topology::GeneralL0) {
            continue;
        }
        if is_euclidean_component_closed(comp, width) || is_geometric_component_closed(comp, width)
        {
            used_param = true;
        } else {
            return false;
        }
    }
    used_param
}

fn try_eval_single_component_param(
    comp: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if !matches!(classify_l0_topology(comp, width), L0Topology::GeneralL0) {
        return eval_l0_component(comp, width, initial, steps, stop_variable, budget, true)
            .map(Some);
    }
    if let Some(res) = try_eval_euclidean(comp, width, initial, steps, stop_variable, budget)? {
        return Ok(Some(res));
    }
    try_eval_geometric(comp, width, initial, steps, stop_variable, budget)
}

/// Evaluate a flat L0 program using Axiom 8 (`EuclideanDivisibility`) and Axiom 9
/// (`GeometricSaturation`), decomposing variable-disjoint connected components exactly.
pub fn try_eval_parametric_l0(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || steps.is_zero() {
        return Ok(None);
    }
    if let Some(sv) = stop_variable {
        if sv < width && initial[sv].is_zero() {
            return Ok(Some(EvalResult {
                values: initial.to_vec(),
                steps: Nat::ZERO,
                first_zero: StopResult::Found(Nat::ZERO),
                terminated: true,
            }));
        }
    }
    let comps = split_connected_components(ops, width);
    if comps.len() == 1 {
        return try_eval_single_component_param(
            &comps[0],
            width,
            initial,
            steps,
            stop_variable,
            budget,
        );
    }
    // Multi-component exact dispatch: evaluate `sv`'s component first to get exact `t_stop`,
    // then advance all other disjoint components to `t_stop` and merge disjoint registers.
    let masks: Vec<Vec<bool>> = comps.iter().map(|c| comp_var_mask(c, width)).collect();
    let sv_idx = stop_variable.and_then(|sv| masks.iter().position(|m| m[sv]));
    let mut merged = initial.to_vec();
    let (target_steps, first_zero, terminated) = if let Some(idx) = sv_idx {
        let Some(r) = try_eval_single_component_param(
            &comps[idx],
            width,
            initial,
            steps,
            stop_variable,
            budget,
        )?
        else {
            return Ok(None);
        };
        for (v, &used) in masks[idx].iter().enumerate() {
            if used {
                merged[v] = r.values[v].clone();
            }
        }
        (r.steps, r.first_zero, r.terminated)
    } else {
        (steps.clone(), StopResult::Never, false)
    };
    if !target_steps.is_zero() {
        for (idx, comp) in comps.iter().enumerate() {
            if Some(idx) == sv_idx {
                continue;
            }
            let Some(r) =
                try_eval_single_component_param(comp, width, initial, &target_steps, None, budget)?
            else {
                return Ok(None);
            };
            for (v, &used) in masks[idx].iter().enumerate() {
                if used {
                    merged[v] = r.values[v].clone();
                }
            }
        }
    }
    Ok(Some(EvalResult {
        values: merged,
        steps: target_steps,
        first_zero,
        terminated,
    }))
}

/// Horizon-free exact `StopResult::Never` check via Axiom 8 or Axiom 9 (independently verified).
#[must_use]
pub fn try_prove_never_parametric(
    ops: &[CompactOp],
    width: usize,
    state: &[Nat],
    stop_var: usize,
) -> bool {
    try_prove_never_euclidean(ops, width, state, stop_var).is_some()
        || try_prove_never_geometric(ops, width, state, stop_var).is_some()
}
