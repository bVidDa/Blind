//! Shared zero-float helpers and multi-component dispatchers for Wave 33 parametric L0 axioms
//! (`EuclideanDivisibility` and `GeometricSaturation`).

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::cell::RefCell;

const PARAM_COMP_CACHE_CAP: usize = 16_384;

thread_local! {
    static PARAM_COMP_CACHE: RefCell<FxHashMap<(Vec<CompactOp>, usize), bool>> =
        RefCell::new(FxHashMap::default());
}

fn op_vars(op: &CompactOp) -> impl Iterator<Item = u32> + '_ {
    op.src_slice()
        .iter()
        .chain(op.guard_slice())
        .chain(op.target_slice())
        .copied()
}

fn compact_comp_ordered(comp: &[CompactOp], width: usize) -> (Vec<CompactOp>, usize) {
    let mut used = vec![false; width];
    for op in comp {
        for v in op_vars(op) {
            used[v as usize] = true;
        }
    }
    let (mut map, mut nw) = (vec![0u32; width], 0u32);
    for (v, &u) in used.iter().enumerate() {
        if u {
            map[v] = nw;
            nw += 1;
        }
    }
    let rm = |xs: &[u32]| {
        xs.iter()
            .map(|&v| map[v as usize])
            .collect::<SmallVec<[u32; 4]>>()
    };
    let out = comp
        .iter()
        .map(|o| {
            CompactOp::from_slices(
                &rm(o.src_slice()),
                &rm(o.guard_slice()),
                &rm(o.target_slice()),
            )
        })
        .collect();
    (out, nw as usize)
}

use crate::l0::cone_algebra::{
    split_core_and_sinks, step_symbolic_ops, swap_work_budget, work_budget_exhausted, Cone,
    LinExpr, PassOut, Sign, MAX_CORE_VARS,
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
pub(crate) struct WorkBudgetReset(u32);

impl WorkBudgetReset {
    pub(crate) fn new(cap: u32) -> Self {
        Self(swap_work_budget(cap))
    }
}

impl Drop for WorkBudgetReset {
    fn drop(&mut self) {
        swap_work_budget(self.0);
    }
}

/// Variables appearing ONLY in `guard_slice()` (never consumed as source or written as target).
pub(crate) fn find_ro_guards(ops: &[CompactOp], width: usize) -> SmallVec<[usize; 8]> {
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

pub(crate) fn apply_ro_guard_mask(ops: &[CompactOp], ro: &[usize], mask: u32) -> Vec<CompactOp> {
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

pub(crate) fn resolve_ro_guards_for_state(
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
    let mut p: Vec<usize> = (0..width).collect();
    let find = |p: &mut [usize], mut x: usize| {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    };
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
                let (rf, rv) = (find(&mut p, f), find(&mut p, vu));
                if rf != rv {
                    p[rv] = rf;
                }
            } else {
                first = Some(vu);
            }
        }
    }
    let (mut roots, mut comps): (Vec<usize>, Vec<Vec<CompactOp>>) = (Vec::new(), Vec::new());
    for &op in ops {
        let v0 = op
            .src_slice()
            .first()
            .or_else(|| op.guard_slice().first())
            .or_else(|| op.target_slice().first());
        let Some(&v0) = v0 else { continue };
        let r = find(&mut p, v0 as usize);
        if let Some(i) = roots.iter().position(|&x| x == r) {
            comps[i].push(op);
        } else {
            roots.push(r);
            comps.push(vec![op]);
        }
    }
    comps
}

pub(super) fn component_for_var(ops: &[CompactOp], w: usize, sv: usize) -> Option<Vec<CompactOp>> {
    split_connected_components(ops, w)
        .into_iter()
        .find(|c| c.iter().any(|op| op_vars(op).any(|v| v as usize == sv)))
}

pub(super) fn comp_var_mask(ops: &[CompactOp], width: usize) -> Vec<bool> {
    let mut used = vec![false; width];
    for op in ops {
        for v in op_vars(op) {
            used[v as usize] = true;
        }
    }
    used
}

pub(super) fn eval_linexpr_signed(e: &LinExpr, core_x: &[Nat]) -> SignedInt {
    let (s, mag) = e.eval_nat_sign(core_x);
    match s.cmp(&0) {
        core::cmp::Ordering::Greater => SignedInt::from_nat(&mag),
        core::cmp::Ordering::Less => SignedInt::from_nat(&mag).neg_ref(),
        core::cmp::Ordering::Equal => SignedInt::ZERO,
    }
}

pub(super) fn cone_from_spec(k: usize, zm: u8, pm: u8, raw: &[(Vec<i64>, bool)]) -> Option<Cone> {
    let valid = if k == 8 { u8::MAX } else { (1u8 << k) - 1 };
    if k == 0 || k > MAX_CORE_VARS || (zm & pm) != 0 || raw.len() > 10 || ((zm | pm) & !valid) != 0
    {
        return None;
    }
    let mut ineqs = SmallVec::new();
    for (coeffs, strict) in raw {
        if coeffs.len() != k || coeffs.contains(&i64::MIN) {
            return None;
        }
        let mut c = [0i64; MAX_CORE_VARS];
        c[..k].copy_from_slice(coeffs);
        ineqs.push((LinExpr { c }, *strict));
    }
    Some(Cone::from_parts(k, zm, pm, ineqs.len() >= 2, ineqs))
}

pub(super) fn cone_to_ineqs_vec(c: &Cone) -> Vec<(Vec<i64>, bool)> {
    c.ineqs
        .iter()
        .map(|&(e, s)| (e.c[..c.k].to_vec(), s))
        .collect()
}

pub(super) fn state_enters_cone(cc: &Cone, st: &[LinExpr], tgt: &Cone) -> bool {
    let k = tgt.k;
    if cc.ineqs.len() >= 2 && tgt.ineqs.len() >= 2 {
        if let Some(ans) = cc.linear_image_enters_cone(st, tgt) {
            return ans;
        }
    }
    for (i, expr) in st.iter().enumerate().take(k) {
        let bad_z = (tgt.zero_mask >> i) & 1 != 0 && !matches!(cc.classify_sign(expr), Sign::Zero);
        let bad_p = (tgt.pos_mask >> i) & 1 != 0 && !matches!(cc.classify_sign(expr), Sign::Pos);
        if bad_z || bad_p {
            return false;
        }
    }
    for &(ineq, strict) in &tgt.ineqs {
        let Some(sub) = ineq.compose(st, k) else {
            return false;
        };
        let s = cc.classify_sign(&sub);
        if (strict && !matches!(s, Sign::Pos))
            || (!strict && !matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg))
        {
            return false;
        }
    }
    true
}

pub(crate) fn core_vec(cv: &[usize], state: &[Nat]) -> SmallVec<[Nat; MAX_CORE_VARS]> {
    cv.iter().map(|&v| state[v].clone()).collect()
}

pub(crate) fn build_var_indices(
    w: usize,
    cv: &[usize],
    sv: &[usize],
) -> (Vec<Option<usize>>, Vec<Option<usize>>) {
    let (mut ci, mut si) = (vec![None; w], vec![None; w]);
    for (i, &gv) in cv.iter().enumerate() {
        ci[gv] = Some(i);
    }
    for (i, &v) in sv.iter().enumerate() {
        si[v] = Some(i);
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

type LeafConeKey = (u8, u8, u8, SmallVec<[([i64; MAX_CORE_VARS], bool); 10]>);
type SingleLeafState = (
    Vec<CompactOp>,
    usize,
    FxHashMap<LeafConeKey, Option<PassOut>>,
);

thread_local! {
    static SINGLE_LEAF_CACHE: RefCell<SingleLeafState> =
        RefCell::new((Vec::new(), 0, FxHashMap::default()));
}

#[inline]
fn clone_po(p: &PassOut) -> PassOut {
    PassOut {
        cone: p.cone.clone(),
        core: p.core.clone(),
        sinks: p.sinks.clone(),
    }
}

pub(super) fn step_cone_single_leaf(
    ops: &[CompactOp],
    w: usize,
    cv: &[usize],
    sv: &[usize],
    cone: &Cone,
) -> Option<PassOut> {
    if work_budget_exhausted() {
        return None;
    }
    let key: LeafConeKey = (
        cone.k as u8,
        cone.zero_mask,
        cone.pos_mask,
        cone.ineqs.iter().map(|&(e, st)| (e.c, st)).collect(),
    );
    let hit = SINGLE_LEAF_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.1 != w || c.0.as_slice() != ops {
            c.0.clear();
            c.0.extend_from_slice(ops);
            c.1 = w;
            c.2.clear();
            return None;
        }
        c.2.get(&key).map(|opt| opt.as_ref().map(clone_po))
    });
    if let Some(res) = hit {
        return res;
    }
    let (k, (ci, si)) = (cv.len(), build_var_indices(w, cv, sv));
    let ic: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k)
        .map(|i| {
            if (cone.zero_mask >> i) & 1 != 0 {
                LinExpr::ZERO
            } else {
                LinExpr::unit(i)
            }
        })
        .collect();
    let (mut out, s0) = (Vec::new(), vec![LinExpr::ZERO; sv.len()]);
    let ok = step_symbolic_ops(ops, 0, 0, &ci, &si, cone.clone(), ic, s0, &mut out, 2);
    let res = (ok.is_some() && out.len() == 1)
        .then(|| out.pop().unwrap())
        .filter(|leaf| {
            let same = leaf.cone.zero_mask == cone.zero_mask
                && leaf.cone.pos_mask == cone.pos_mask
                && leaf.cone.ineqs.len() == cone.ineqs.len();
            let id: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
            same || state_enters_cone(cone, &id, &leaf.cone)
        });
    if res.is_some() || !work_budget_exhausted() {
        SINGLE_LEAF_CACHE.with(|c| {
            let mut c = c.borrow_mut();
            if c.2.len() < 256 {
                c.2.insert(key, res.as_ref().map(clone_po));
            }
        });
    }
    res
}

pub(crate) fn core_matches_masked(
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

pub(crate) fn add_linear_accs(
    core_vars: &[usize],
    sink_vars: &[usize],
    latched_mask: u8,
    state: &mut [Nat],
    snap: &[Nat],
    reps: &Nat,
    budget: &BitBudget,
) -> Result<(), EvalError> {
    let latched = core_vars
        .iter()
        .enumerate()
        .filter_map(|(i, &gv)| ((latched_mask >> i) & 1 != 0).then_some(gv));
    for v in latched.chain(sink_vars.iter().copied()) {
        let d = state[v].sub_checked(&snap[v]).unwrap();
        if !d.is_zero() {
            state[v] = state[v].add_ref(&d.mul_ref(reps));
            budget.check_value_bits(state[v].bit_len())?;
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
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
        budget: &'a BitBudget,
    ) -> Self {
        Self {
            ops,
            state: init.to_vec(),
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
        if self.sv.is_some_and(|v| self.state[v].is_zero()) {
            let d = self.done.clone();
            return Ok(Some(EvalResult {
                values: self.state.clone(),
                steps: d.clone(),
                first_zero: StopResult::Found(d),
                terminated: true,
            }));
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
        let first_zero = if never || self.sv.is_none() {
            StopResult::Never
        } else {
            StopResult::UpTo(self.done.clone())
        };
        EvalResult {
            values: self.state.clone(),
            steps: self.done.clone(),
            first_zero,
            terminated: false,
        }
    }
    pub(super) fn offset_tail(&self, tail: EvalResult) -> EvalResult {
        crate::l0::resources::offset_tail(&self.done, tail)
    }
    pub(super) fn eval_periodic_tail(
        &mut self,
        cv: &[usize],
        sv: &[usize],
        period: usize,
        lm: u8,
    ) -> Result<Option<EvalResult>, EvalError> {
        let snap = self.state.clone();
        if let Some(hit) = self.step_n(period)? {
            return Ok(Some(hit));
        }
        if self.rem.is_zero() {
            return Ok(Some(self.finish(false)));
        }
        if !core_matches_masked(cv, &self.state, &snap, lm) {
            return Ok(None);
        }
        let (q, r) = self.rem.div_rem_u64(period as u64);
        if !q.is_zero() {
            add_linear_accs(cv, sv, lm, &mut self.state, &snap, &q, self.budget)?;
            self.done = self.done.add_ref(&q.mul_ref(&Nat::from_u64(period as u64)));
            self.rem = Nat::from_u64(r);
        }
        if let Some(hit) = self.step_n(r as usize)? {
            return Ok(Some(hit));
        }
        Ok(Some(self.finish(true)))
    }
}

pub(super) fn latched_pos_mask(cv: &[usize], never_src: u8, state: &[Nat]) -> u8 {
    let mut m = 0u8;
    for (i, &v) in cv.iter().enumerate() {
        m |= u8::from(!state[v].is_zero()) << i;
    }
    never_src & m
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
    for p in (0..hist.len()).rev() {
        let mut lb = 0u8;
        for i in 0..k {
            if (latched_now >> i) & 1 != 0 && matches!(cone.classify_sign(&hist[p][i]), Sign::Pos) {
                lb |= 1 << i;
            }
        }
        if cone.states_equal_masked(cur, &hist[p], lb) {
            return Some((p, lb));
        }
    }
    None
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

pub(super) fn candidate_saturated_cones(cc: &Cone, st: &[LinExpr], k: usize) -> Vec<Cone> {
    if work_budget_exhausted() {
        return Vec::new();
    }
    let (zm, pm) = state_sign_masks(cc, st, k);
    let (mut eq, mut ge, mut sm) = (
        SmallVec::<[(LinExpr, bool); 10]>::new(),
        SmallVec::<[(LinExpr, bool); 10]>::new(),
        SmallVec::<[(LinExpr, bool); 10]>::new(),
    );
    let is_nn = |d: LinExpr| matches!(cc.classify_sign(&d), Sign::Pos | Sign::NonNeg);
    for i in 0..k {
        if work_budget_exhausted() {
            return Vec::new();
        }
        if (zm >> i) & 1 != 0 {
            continue;
        }
        for j in 0..k {
            if i == j || (zm >> j) & 1 != 0 {
                continue;
            }
            for mult in 1i64..=3 {
                if eq.len() + 2 > 8 {
                    break;
                }
                if mult == 1 && i > j {
                    continue;
                }
                let mut rhs = st[j];
                let ok = rhs.c[..k]
                    .iter_mut()
                    .all(|c| c.checked_mul(mult).map(|v| *c = v).is_some());
                if ok && cc.exprs_equal(&st[i], &rhs) {
                    let (mut p, mut n) = (LinExpr::ZERO, LinExpr::ZERO);
                    (p.c[i], p.c[j], n.c[i], n.c[j]) = (1, -mult, -1, mult);
                    eq.push((p, false));
                    eq.push((n, false));
                }
            }
            if ge.len() < 6 && st[i].sub(&st[j], k).is_some_and(is_nn) {
                let mut e = LinExpr::ZERO;
                (e.c[i], e.c[j]) = (1, -1);
                ge.push((e, false));
            }
            for l in (j + 1)..k {
                if sm.len() >= 4 {
                    break;
                }
                if l == i || (zm >> l) & 1 != 0 {
                    continue;
                }
                if st[j]
                    .add(&st[l], k)
                    .and_then(|jl| st[i].sub(&jl, k))
                    .is_some_and(is_nn)
                {
                    let mut e = LinExpr::ZERO;
                    (e.c[i], e.c[j], e.c[l]) = (1, -1, -1);
                    sm.push((e, false));
                }
            }
        }
    }
    let mut out = Vec::with_capacity(8);
    for pm_use in [0u8, pm] {
        let p = pm_use & !zm;
        out.push(Cone::from_masks(k, zm, pm_use));
        if !eq.is_empty() {
            out.push(Cone::from_parts(k, zm, p, true, eq.clone()));
        }
        if !ge.is_empty() {
            let mut c = eq.clone();
            c.extend(ge.iter().copied().take(10 - c.len()));
            out.push(Cone::from_parts(k, zm, p, !eq.is_empty(), c));
        }
        if !sm.is_empty() {
            let mut c = sm.clone();
            c.extend(ge.iter().copied().take(10 - c.len()));
            out.push(Cone::from_parts(k, zm, p, false, c));
        }
        if pm_use == pm {
            break;
        }
    }
    out
}

fn is_component_parametric_closed(comp: &[CompactOp], width: usize) -> bool {
    let ro = find_ro_guards(comp, width);
    if ro.len() > 4 {
        return false;
    }
    if ro.is_empty() {
        let k = split_core_and_sinks(comp, width).0.len();
        return (1..=6).contains(&k)
            && (is_euclidean_component_closed(comp, width)
                || is_geometric_component_closed(comp, width));
    }
    let (all_mask, mut any_general, mut probe_sub) = ((1u32 << ro.len()) - 1, false, None);
    for mask in (0..=all_mask).rev() {
        let sub = prune_dead_at_cut(&apply_ro_guard_mask(comp, &ro, mask), width);
        if sub.is_empty() || !matches!(classify_l0_topology(&sub, width), L0Topology::GeneralL0) {
            continue;
        }
        if !(1..=6).contains(&split_core_and_sinks(&sub, width).0.len()) {
            return false;
        }
        if probe_sub.is_none() && find_ro_guards(&sub, width).is_empty() {
            probe_sub = Some(sub);
        }
        any_general = true;
    }
    if !any_general {
        return false;
    }
    if let Some(sub) = probe_sub {
        if is_euclidean_component_closed(&sub, width) && is_euclidean_component_closed(comp, width)
        {
            return true;
        }
        return is_geometric_component_closed(&sub, width)
            && is_geometric_component_closed(comp, width);
    }
    is_euclidean_component_closed(comp, width) || is_geometric_component_closed(comp, width)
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
        let key = compact_comp_ordered(comp, width);
        let closed = if let Some(hit) = PARAM_COMP_CACHE.with(|c| c.borrow().get(&key).copied()) {
            hit
        } else {
            let res = is_component_parametric_closed(&key.0, key.1);
            PARAM_COMP_CACHE.with(|c| {
                let mut m = c.borrow_mut();
                if m.len() >= PARAM_COMP_CACHE_CAP {
                    m.clear();
                }
                m.insert(key, res);
            });
            res
        };
        if closed {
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
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if !matches!(classify_l0_topology(comp, width), L0Topology::GeneralL0) {
        return eval_l0_component(comp, width, initial, steps, sv, budget, true).map(Some);
    }
    if let Some(res) = try_eval_euclidean(comp, width, initial, steps, sv, budget)? {
        return Ok(Some(res));
    }
    try_eval_geometric(comp, width, initial, steps, sv, budget)
}

/// Evaluate a flat L0 program using Axiom 8 (`EuclideanDivisibility`) and Axiom 9
/// (`GeometricSaturation`), decomposing variable-disjoint connected components exactly.
pub fn try_eval_parametric_l0(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || steps.is_zero() {
        return Ok(None);
    }
    if sv.is_some_and(|v| v < width && initial[v].is_zero()) {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: StopResult::Found(Nat::ZERO),
            terminated: true,
        }));
    }
    let comps = split_connected_components(ops, width);
    if comps.len() == 1 {
        return try_eval_single_component_param(&comps[0], width, initial, steps, sv, budget);
    }
    let masks: Vec<Vec<bool>> = comps.iter().map(|c| comp_var_mask(c, width)).collect();
    let sv_idx = sv.and_then(|v| masks.iter().position(|m| m[v]));
    let mut merged = initial.to_vec();
    let merge = |dst: &mut [Nat], src: &[Nat], mask: &[bool]| {
        for (v, &u) in mask.iter().enumerate() {
            if u {
                dst[v] = src[v].clone();
            }
        }
    };
    let (target_steps, first_zero, terminated) = if let Some(idx) = sv_idx {
        let Some(r) =
            try_eval_single_component_param(&comps[idx], width, initial, steps, sv, budget)?
        else {
            return Ok(None);
        };
        merge(&mut merged, &r.values, &masks[idx]);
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
            merge(&mut merged, &r.values, &masks[idx]);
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
