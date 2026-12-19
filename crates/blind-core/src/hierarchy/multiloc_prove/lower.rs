//! Exact symbolic piecewise-linear lowering of hierarchical (`L1`, `L2+`) [`RegionIr`] into
//! [`blind_its::MultiLocSpec`], with deterministic `FlatBlock` chunking (> 3 branching ops)
//! and zero-stack-variable tree-structured `L2+` lowering (`1 + 2 * #CallNodes` core locations,
//! guarded by [`validate_region_disjoint`]).

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr, RegionItem};
use blind_its::{
    ItsConjunction, ItsDivWitness, ItsLinExpr, ItsLinIneq, ItsModGuard, MultiLocIts, MultiLocMode,
    MultiLocRule, MultiLocSafetyQuery, MultiLocSpec,
};
use serde::Serialize;

use crate::hierarchy::compositional_prove::{
    verify_affine_drain_body, verify_divmod_body, verify_onehot_ring_body, CallSummaryKind,
    DeadCallReason,
};
use crate::hierarchy::hier_slice::validate_region_disjoint;

use super::MultiLocCallSummary;

pub(super) const MAX_MULTILOC_L1_WIDTH: usize = 12;
pub(super) const MAX_MULTILOC_DEPTH: usize = 4;
const MAX_MULTILOC_CALLS: usize = 12;
const MAX_MULTILOC_BRANCHES: usize = 64;
pub(crate) const MAX_BRANCHING_OPS_PER_CHUNK: usize = 3;

/// Result of lowering a hierarchical [`RegionIr`] into a [`MultiLocSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoweredHierMultiLoc {
    pub spec: MultiLocSpec,
    /// `call_locs[k] = (in_call_loc, post_loc)` for the `k`-th `CallNode` in tree pre-order.
    pub call_locs: Vec<(usize, usize)>,
    pub stop_var: usize,
    /// Dedicated error location allocated when `call_summaries` is non-empty.
    pub err_loc: Option<usize>,
}

#[derive(Clone)]
pub(super) struct SymBranch {
    pub(super) state: Vec<ItsLinExpr>,
    pub(super) guard: ItsConjunction,
}

struct CallTreeNode {
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    in_loc: usize,
    post_loc: usize,
    pre_ops: Vec<CompactOp>,
    inner_calls: Vec<CallTreeNode>,
    post_ops: Vec<CompactOp>,
}

/// Deterministic chunking of a flat op sequence into contiguous `(start, end)` ranges so that
/// every chunk contains at most `MAX_BRANCHING_OPS_PER_CHUNK` (`3`) branching ops
/// (ops with `nguard > 0` or distinct 2-source deltas).
#[must_use]
pub(crate) fn chunk_flat_ops_ranges(ops: &[CompactOp]) -> Vec<(usize, usize)> {
    if ops.is_empty() {
        return vec![(0, 0)];
    }
    let mut ranges = Vec::new();
    let (mut start, mut branch_cnt) = (0usize, 0usize);
    for (i, op) in ops.iter().enumerate() {
        let is_branch = op.nguard > 0 || (op.nsrc == 2 && op.sources[0] != op.sources[1]);
        if is_branch && branch_cnt >= MAX_BRANCHING_OPS_PER_CHUNK {
            ranges.push((start, i));
            start = i;
            branch_cnt = 0;
        }
        if is_branch {
            branch_cnt += 1;
        }
    }
    ranges.push((start, ops.len()));
    ranges
}

// ---- Exact zero-float linear helpers ----

pub(super) fn lin_const(n: usize, c: i64) -> ItsLinExpr {
    ItsLinExpr::new(vec![0; n], c)
}

pub(super) fn lin_add(a: &ItsLinExpr, b: &ItsLinExpr) -> Option<ItsLinExpr> {
    if a.coeffs.len() != b.coeffs.len() {
        return None;
    }
    let coeffs: Option<Vec<i64>> = a
        .coeffs
        .iter()
        .zip(&b.coeffs)
        .map(|(&x, &y)| x.checked_add(y))
        .collect();
    Some(ItsLinExpr::new(
        coeffs?,
        a.constant.checked_add(b.constant)?,
    ))
}

fn lin_scale(a: &ItsLinExpr, k: i64) -> Option<ItsLinExpr> {
    let coeffs: Option<Vec<i64>> = a.coeffs.iter().map(|&c| c.checked_mul(k)).collect();
    Some(ItsLinExpr::new(coeffs?, a.constant.checked_mul(k)?))
}

fn extend_expr_dim(e: &ItsLinExpr, dim: usize) -> ItsLinExpr {
    let mut c = e.coeffs.clone();
    c.resize(dim, 0);
    ItsLinExpr::new(c, e.constant)
}

fn lin_is_zero(e: &ItsLinExpr) -> bool {
    e.constant == 0 && e.coeffs.iter().all(|&c| c == 0)
}

fn lin_nonneg(e: &ItsLinExpr) -> bool {
    e.constant >= 0 && e.coeffs.iter().all(|&c| c >= 0)
}

fn lin_pos(e: &ItsLinExpr) -> bool {
    e.constant >= 1 && e.coeffs.iter().all(|&c| c >= 0)
}

pub(super) fn ineq_ge(e: &ItsLinExpr, bound: i64) -> Option<ItsLinIneq> {
    let neg: Option<Vec<i64>> = e.coeffs.iter().map(|&c| c.checked_neg()).collect();
    Some(ItsLinIneq::new(neg?, e.constant.checked_sub(bound)?))
}

pub(super) fn ineq_le(e: &ItsLinExpr, bound: i64) -> Option<ItsLinIneq> {
    Some(ItsLinIneq::new(
        e.coeffs.clone(),
        bound.checked_sub(e.constant)?,
    ))
}

pub(super) fn nonneg_conj(width: usize) -> ItsConjunction {
    let ineqs = (0..width)
        .map(|v| {
            let mut c = vec![0i64; width];
            c[v] = -1;
            ItsLinIneq::new(c, 0)
        })
        .collect();
    ItsConjunction {
        ineqs,
        mods: Vec::new(),
    }
}

pub(super) fn id_state(width: usize) -> Vec<ItsLinExpr> {
    (0..width).map(|v| ItsLinExpr::var(width, v)).collect()
}

pub(super) fn push_unique_ineq(conj: &mut ItsConjunction, iq: ItsLinIneq) {
    if !conj.ineqs.contains(&iq) {
        conj.ineqs.push(iq);
    }
}

/// Exact piecewise-linear symbolic execution of a flat `CompactOp` sequence (handles 0, 1, and 2
/// guards + both 1-source transfers and 2-source deltas, capped at `MAX_MULTILOC_BRANCHES`).
pub(super) fn sym_exec_flat(
    ops: &[CompactOp],
    init: Vec<SymBranch>,
    width: usize,
) -> Option<Vec<SymBranch>> {
    let mut branches = init;
    for op in ops {
        let mut next = Vec::new();
        let mut guards = Vec::new();
        for &g in op.guard_slice() {
            let gu = g as usize;
            if !guards.contains(&gu) {
                guards.push(gu);
            }
        }
        for br in branches {
            let (mut active, mut skipped) = (vec![br], Vec::new());
            for &g in &guards {
                let mut still = Vec::new();
                for cur in active {
                    let eg = cur.state[g].clone();
                    if lin_is_zero(&eg) {
                        skipped.push(cur);
                    } else if lin_pos(&eg) {
                        still.push(cur);
                    } else {
                        let (mut bt, mut bf) = (cur.clone(), cur);
                        push_unique_ineq(&mut bt.guard, ineq_ge(&eg, 1)?);
                        push_unique_ineq(&mut bf.guard, ineq_le(&eg, 0)?);
                        still.push(bt);
                        skipped.push(bf);
                    }
                }
                active = still;
                if active.len() + skipped.len() + next.len() > MAX_MULTILOC_BRANCHES {
                    return None;
                }
            }
            next.extend(skipped);

            for mut cur in active {
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    let s = op.sources[0] as usize;
                    let amt = core::mem::replace(&mut cur.state[s], lin_const(width, 0));
                    for &t in op.target_slice() {
                        cur.state[t as usize] = lin_add(&cur.state[t as usize], &amt)?;
                    }
                    next.push(cur);
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (ea, eb) = (cur.state[a].clone(), cur.state[b].clone());
                    if lin_is_zero(&ea) || lin_is_zero(&eb) {
                        next.push(cur);
                        continue;
                    }
                    let (diff_ba, diff_ab) = (eb.sub(&ea)?, ea.sub(&eb)?);
                    let apply_delta = |mut b_in: SymBranch,
                                       sm: usize,
                                       bg: usize,
                                       rem: ItsLinExpr,
                                       amt: &ItsLinExpr|
                     -> Option<SymBranch> {
                        b_in.state[sm] = lin_const(width, 0);
                        b_in.state[bg] = rem;
                        for &t in op.target_slice() {
                            b_in.state[t as usize] = lin_add(&b_in.state[t as usize], amt)?;
                        }
                        Some(b_in)
                    };
                    if lin_nonneg(&diff_ab) {
                        next.push(apply_delta(cur, b, a, diff_ab, &eb)?);
                    } else if lin_nonneg(&diff_ba) {
                        next.push(apply_delta(cur, a, b, diff_ba, &ea)?);
                    } else {
                        let (mut b1, mut b2) = (cur.clone(), cur);
                        push_unique_ineq(&mut b1.guard, ineq_le(&diff_ab, 0)?);
                        push_unique_ineq(&mut b2.guard, ineq_le(&diff_ba, -1)?);
                        next.push(apply_delta(b1, a, b, diff_ba, &ea)?);
                        next.push(apply_delta(b2, b, a, diff_ab, &eb)?);
                    }
                }
                if next.len() > MAX_MULTILOC_BRANCHES {
                    return None;
                }
            }
        }
        branches = next;
    }
    Some(branches)
}

fn build_call_tree(
    region: &RegionIr,
    map: &[u32],
    call_locs: &mut Vec<(usize, usize)>,
) -> Option<(Vec<CompactOp>, Vec<CallTreeNode>)> {
    let mut pre_ops = Vec::new();
    let mut calls: Vec<CallTreeNode> = Vec::new();

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                let mapped = ops.iter().map(|op| op.remap(map));
                if let Some(last) = calls.last_mut() {
                    last.post_ops.extend(mapped);
                } else {
                    pre_ops.extend(mapped);
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                if call_locs.len() >= MAX_MULTILOC_CALLS {
                    return None;
                }
                let in_loc = 1 + 2 * call_locs.len();
                let post_loc = in_loc + 1;
                call_locs.push((in_loc, post_loc));

                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                let (c_pre, c_inner) = build_call_tree(child, &sub_map, call_locs)?;
                calls.push(CallTreeNode {
                    timer: map[*timer as usize] as usize,
                    guard: guard.map(|g| map[g as usize] as usize),
                    counter: counter.map(|c| map[c as usize] as usize),
                    in_loc,
                    post_loc,
                    pre_ops: c_pre,
                    inner_calls: c_inner,
                    post_ops: Vec::new(),
                });
            }
        }
    }
    Some((pre_ops, calls))
}

struct LowerCtx<'a> {
    width: usize,
    base_nonneg: ItsConjunction,
    next_loc: usize,
    err_loc: Option<usize>,
    summaries: &'a [MultiLocCallSummary],
    rules: Vec<MultiLocRule>,
}

impl LowerCtx<'_> {
    #[allow(clippy::too_many_arguments)]
    fn emit_chunked_ops(
        &mut self,
        tag: &str,
        ops: &[CompactOp],
        from_loc: usize,
        to_loc: usize,
        first_guard: ItsConjunction,
        tail_adj: Option<(usize, Option<usize>)>,
    ) -> Option<()> {
        let ranges = chunk_flat_ops_ranges(ops);
        let n_chunks = ranges.len();
        let mut cur_from = from_loc;
        for (ci, &(s, e)) in ranges.iter().enumerate() {
            let is_last = ci + 1 == n_chunks;
            let cur_to = if is_last {
                to_loc
            } else {
                let mid = self.next_loc;
                self.next_loc += 1;
                mid
            };
            let mut g = if ci == 0 {
                first_guard.clone()
            } else {
                self.base_nonneg.clone()
            };
            if is_last {
                if let Some((tv, _)) = tail_adj {
                    push_unique_ineq(&mut g, ineq_ge(&ItsLinExpr::var(self.width, tv), 1)?);
                }
            }
            let branches = sym_exec_flat(
                &ops[s..e],
                vec![SymBranch {
                    state: id_state(self.width),
                    guard: g,
                }],
                self.width,
            )?;
            for (bi, mut br) in branches.into_iter().enumerate() {
                if is_last {
                    if let Some((tv, cv_opt)) = tail_adj {
                        br.state[tv].constant = br.state[tv].constant.checked_sub(1)?;
                        if let Some(cv) = cv_opt {
                            br.state[cv].constant = br.state[cv].constant.checked_add(1)?;
                        }
                    }
                }
                let name = if n_chunks == 1 {
                    format!("{tag}_{bi}")
                } else {
                    format!("{tag}_c{ci}_{bi}")
                };
                self.rules.push(MultiLocRule {
                    name,
                    from_loc: cur_from,
                    to_loc: cur_to,
                    guard: br.guard,
                    mod_guards: Vec::new(),
                    update: br.state,
                    div_witnesses: Vec::new(),
                });
            }
            cur_from = cur_to;
        }
        Some(())
    }

    fn emit_err_eq_violation(
        &mut self,
        tag: &str,
        from_loc: usize,
        err_loc: usize,
        expr: &ItsLinExpr,
        target: i64,
    ) -> Option<()> {
        // Violation 1: expr >= target + 1
        let mut g_hi = self.base_nonneg.clone();
        push_unique_ineq(&mut g_hi, ineq_ge(expr, target.checked_add(1)?)?);
        self.rules.push(MultiLocRule {
            name: format!("{tag}_hi"),
            from_loc,
            to_loc: err_loc,
            guard: g_hi,
            mod_guards: Vec::new(),
            update: id_state(self.width),
            div_witnesses: Vec::new(),
        });
        // Violation 2: expr <= target - 1 (only needed if target > 0 or expr can be < target)
        let mut g_lo = self.base_nonneg.clone();
        push_unique_ineq(&mut g_lo, ineq_le(expr, target.checked_sub(1)?)?);
        self.rules.push(MultiLocRule {
            name: format!("{tag}_lo"),
            from_loc,
            to_loc: err_loc,
            guard: g_lo,
            mod_guards: Vec::new(),
            update: id_state(self.width),
            div_witnesses: Vec::new(),
        });
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_divmod_summary_edges(
        &mut self,
        tag: &str,
        node: &CallTreeNode,
        d: i64,
        q_var: usize,
        total: &ItsLinExpr,
        extra_deltas: &[(usize, i64)],
        set_rem: impl Fn(&mut [ItsLinExpr], i64),
    ) -> Option<()> {
        let (w, tu, gu, cu) = (self.width, node.timer, node.guard, node.counter);
        if let Some(g) = gu {
            let mut g_skip = self.base_nonneg.clone();
            push_unique_ineq(&mut g_skip, ineq_le(&ItsLinExpr::var(w, g), 0)?);
            self.rules.push(MultiLocRule {
                name: format!("{tag}_skip"),
                from_loc: node.in_loc,
                to_loc: node.post_loc,
                guard: g_skip,
                mod_guards: Vec::new(),
                update: id_state(w),
                div_witnesses: Vec::new(),
            });
        }
        for rem in 0..d {
            let mut g_rem = self.base_nonneg.clone();
            if let Some(g) = gu {
                push_unique_ineq(&mut g_rem, ineq_ge(&ItsLinExpr::var(w, g), 1)?);
            }
            let mut upd: Vec<ItsLinExpr> = (0..w)
                .map(|v| extend_expr_dim(&ItsLinExpr::var(w, v), w + 1))
                .collect();
            let t_ext = extend_expr_dim(&ItsLinExpr::var(w, tu), w + 1);
            upd[q_var] = ItsLinExpr::var(w + 1, w);
            set_rem(&mut upd, rem);
            upd[tu] = lin_const(w + 1, 0);
            if let Some(c) = cu {
                upd[c] = lin_add(&upd[c], &t_ext)?;
            }
            for &(ev, ed) in extra_deltas {
                upd[ev] = lin_add(&upd[ev], &lin_scale(&t_ext, ed)?)?;
            }
            self.rules.push(MultiLocRule {
                name: format!("{tag}_r{rem}"),
                from_loc: node.in_loc,
                to_loc: node.post_loc,
                guard: g_rem,
                mod_guards: vec![ItsModGuard::new(
                    total.coeffs.clone(),
                    d,
                    (rem - total.constant).rem_euclid(d),
                )],
                update: upd,
                div_witnesses: vec![ItsDivWitness {
                    divisor: d,
                    expr: total.clone(),
                    remainder: rem,
                }],
            });
        }
        Some(())
    }

    fn emit_summarized_call(
        &mut self,
        k: usize,
        node: &CallTreeNode,
        summary: &CallSummaryKind,
        err_loc: usize,
    ) -> Option<()> {
        let w = self.width;
        if !node.inner_calls.is_empty() {
            return None;
        }
        let (tu, gu, cu) = (node.timer, node.guard, node.counter);
        match summary {
            CallSummaryKind::DeadCall { reason } => {
                let zv = match reason {
                    DeadCallReason::TimerZero => tu,
                    DeadCallReason::GuardZero { guard_var } => {
                        if gu != Some(*guard_var) {
                            return None;
                        }
                        *guard_var
                    }
                };
                let mut g_err = self.base_nonneg.clone();
                push_unique_ineq(&mut g_err, ineq_ge(&ItsLinExpr::var(w, zv), 1)?);
                self.rules.push(MultiLocRule {
                    name: format!("call_{k}_dead_err"),
                    from_loc: node.in_loc,
                    to_loc: err_loc,
                    guard: g_err,
                    mod_guards: Vec::new(),
                    update: id_state(w),
                    div_witnesses: Vec::new(),
                });
                let mut g_ok = self.base_nonneg.clone();
                push_unique_ineq(&mut g_ok, ineq_le(&ItsLinExpr::var(w, zv), 0)?);
                self.rules.push(MultiLocRule {
                    name: format!("call_{k}_dead_sum"),
                    from_loc: node.in_loc,
                    to_loc: node.post_loc,
                    guard: g_ok,
                    mod_guards: Vec::new(),
                    update: id_state(w),
                    div_witnesses: Vec::new(),
                });
            }
            CallSummaryKind::AffineDrainCall(aff) => {
                if !verify_affine_drain_body(&node.pre_ops, w, tu, gu, cu, aff) {
                    return None;
                }
                for (fi, &(fv, fc)) in aff.fixed_vars.iter().enumerate() {
                    self.emit_err_eq_violation(
                        &format!("call_{k}_fix{fi}_err"),
                        node.in_loc,
                        err_loc,
                        &ItsLinExpr::var(w, fv),
                        fc,
                    )?;
                }
                let g_drains =
                    gu.is_some_and(|g| aff.deltas.iter().any(|&(v, d)| v == g && d == -1));
                let build_aff_upd =
                    |done: &ItsLinExpr, t_after: ItsLinExpr| -> Option<Vec<ItsLinExpr>> {
                        let mut st = id_state(w);
                        for &(dv, delta) in &aff.deltas {
                            st[dv] = lin_add(&st[dv], &lin_scale(done, delta)?)?;
                        }
                        st[tu] = t_after;
                        if let Some(c) = cu {
                            st[c] = lin_add(&st[c], done)?;
                        }
                        Some(st)
                    };
                let t_var = ItsLinExpr::var(w, tu);
                if g_drains {
                    let g_var = ItsLinExpr::var(w, gu?);
                    let diff = g_var.sub(&t_var)?;
                    let mut g1 = self.base_nonneg.clone();
                    push_unique_ineq(&mut g1, ineq_ge(&diff, 0)?);
                    self.rules.push(MultiLocRule {
                        name: format!("call_{k}_aff_t"),
                        from_loc: node.in_loc,
                        to_loc: node.post_loc,
                        guard: g1,
                        mod_guards: Vec::new(),
                        update: build_aff_upd(&t_var, lin_const(w, 0))?,
                        div_witnesses: Vec::new(),
                    });
                    let mut g2 = self.base_nonneg.clone();
                    push_unique_ineq(&mut g2, ineq_le(&diff, -1)?);
                    self.rules.push(MultiLocRule {
                        name: format!("call_{k}_aff_g"),
                        from_loc: node.in_loc,
                        to_loc: node.post_loc,
                        guard: g2,
                        mod_guards: Vec::new(),
                        update: build_aff_upd(&g_var, t_var.sub(&g_var)?)?,
                        div_witnesses: Vec::new(),
                    });
                } else if let Some(g) = gu {
                    let mut g_skip = self.base_nonneg.clone();
                    push_unique_ineq(&mut g_skip, ineq_le(&ItsLinExpr::var(w, g), 0)?);
                    self.rules.push(MultiLocRule {
                        name: format!("call_{k}_aff_skip"),
                        from_loc: node.in_loc,
                        to_loc: node.post_loc,
                        guard: g_skip,
                        mod_guards: Vec::new(),
                        update: id_state(w),
                        div_witnesses: Vec::new(),
                    });
                    let mut g_go = self.base_nonneg.clone();
                    push_unique_ineq(&mut g_go, ineq_ge(&ItsLinExpr::var(w, g), 1)?);
                    self.rules.push(MultiLocRule {
                        name: format!("call_{k}_aff_go"),
                        from_loc: node.in_loc,
                        to_loc: node.post_loc,
                        guard: g_go,
                        mod_guards: Vec::new(),
                        update: build_aff_upd(&t_var, lin_const(w, 0))?,
                        div_witnesses: Vec::new(),
                    });
                } else {
                    self.rules.push(MultiLocRule {
                        name: format!("call_{k}_aff_sum"),
                        from_loc: node.in_loc,
                        to_loc: node.post_loc,
                        guard: self.base_nonneg.clone(),
                        mod_guards: Vec::new(),
                        update: build_aff_upd(&t_var, lin_const(w, 0))?,
                        div_witnesses: Vec::new(),
                    });
                }
            }
            CallSummaryKind::DivModCall(dm) => {
                if !verify_divmod_body(&node.pre_ops, w, tu, gu, cu, dm) {
                    return None;
                }
                let d = dm.divisor as i64;
                for (fi, &(fv, fc)) in dm.fixed_vars.iter().enumerate() {
                    self.emit_err_eq_violation(
                        &format!("call_{k}_fix{fi}_err"),
                        node.in_loc,
                        err_loc,
                        &ItsLinExpr::var(w, fv),
                        fc,
                    )?;
                }
                let sum_rs = lin_add(
                    &ItsLinExpr::var(w, dm.remainder_var),
                    &ItsLinExpr::var(w, dm.complement_var),
                )?;
                self.emit_err_eq_violation(
                    &format!("call_{k}_dm_err"),
                    node.in_loc,
                    err_loc,
                    &sum_rs,
                    d - 1,
                )?;
                let total = lin_add(
                    &lin_add(
                        &lin_scale(&ItsLinExpr::var(w, dm.quotient_var), d)?,
                        &ItsLinExpr::var(w, dm.remainder_var),
                    )?,
                    &ItsLinExpr::var(w, tu),
                )?;
                self.emit_divmod_summary_edges(
                    &format!("call_{k}_dm"),
                    node,
                    d,
                    dm.quotient_var,
                    &total,
                    &dm.extra_deltas,
                    |upd, rem| {
                        upd[dm.remainder_var] = lin_const(w + 1, rem);
                        upd[dm.complement_var] = lin_const(w + 1, d - 1 - rem);
                    },
                )?;
            }
            CallSummaryKind::OneHotRingDivMod(ring) => {
                if !verify_onehot_ring_body(&node.pre_ops, w, tu, gu, cu, ring) {
                    return None;
                }
                let d = ring.ring_vars.len() as i64;
                for (fi, &(fv, fc)) in ring.fixed_vars.iter().enumerate() {
                    self.emit_err_eq_violation(
                        &format!("call_{k}_fix{fi}_err"),
                        node.in_loc,
                        err_loc,
                        &ItsLinExpr::var(w, fv),
                        fc,
                    )?;
                }
                let mut sum_ring = lin_const(w, 0);
                for &rv in &ring.ring_vars {
                    sum_ring = lin_add(&sum_ring, &ItsLinExpr::var(w, rv))?;
                }
                self.emit_err_eq_violation(
                    &format!("call_{k}_ring_err"),
                    node.in_loc,
                    err_loc,
                    &sum_ring,
                    1,
                )?;
                let mut phase_expr = lin_const(w, 0);
                for (i, &rv) in ring.ring_vars.iter().enumerate().skip(1) {
                    phase_expr =
                        lin_add(&phase_expr, &lin_scale(&ItsLinExpr::var(w, rv), i as i64)?)?;
                }
                let total = lin_add(
                    &lin_add(
                        &lin_scale(&ItsLinExpr::var(w, ring.quotient_var), d)?,
                        &phase_expr,
                    )?,
                    &ItsLinExpr::var(w, tu),
                )?;
                self.emit_divmod_summary_edges(
                    &format!("call_{k}_ring"),
                    node,
                    d,
                    ring.quotient_var,
                    &total,
                    &ring.extra_deltas,
                    |upd, rem| {
                        for (i, &rv) in ring.ring_vars.iter().enumerate() {
                            upd[rv] = lin_const(w + 1, i64::from(i as i64 == rem));
                        }
                    },
                )?;
            }
            CallSummaryKind::SingleStepCall { .. } => return None,
        }
        Some(())
    }

    fn emit_call_node(
        &mut self,
        node: &CallTreeNode,
        next_loc: usize,
        parent_adj: Option<(usize, Option<usize>)>,
    ) -> Option<()> {
        let k = (node.in_loc - 1) / 2;
        if let Some(s_entry) = self.summaries.iter().find(|s| s.call_index == k) {
            let err_loc = self.err_loc?;
            self.emit_summarized_call(k, node, &s_entry.summary, err_loc)?;
            self.emit_chunked_ops(
                &format!("post_{k}"),
                &node.post_ops,
                node.post_loc,
                next_loc,
                self.base_nonneg.clone(),
                parent_adj,
            )?;
            return Some(());
        }

        let mut loop_guard = self.base_nonneg.clone();
        push_unique_ineq(
            &mut loop_guard,
            ineq_ge(&ItsLinExpr::var(self.width, node.timer), 1)?,
        );
        if let Some(gv) = node.guard {
            push_unique_ineq(
                &mut loop_guard,
                ineq_ge(&ItsLinExpr::var(self.width, gv), 1)?,
            );
        }

        if node.inner_calls.is_empty() {
            // Flat leaf CallNode body: self-loop on `node.in_loc`.
            self.emit_chunked_ops(
                &format!("call_{k}_step"),
                &node.pre_ops,
                node.in_loc,
                node.in_loc,
                loop_guard,
                Some((node.timer, node.counter)),
            )?;
        } else {
            // Nested L2+ CallNode body: `in_loc --[pre_ops]--> inner[0].in_loc ... --[last_post; timer--, counter++]--> in_loc`.
            self.emit_chunked_ops(
                &format!("call_{k}_pre"),
                &node.pre_ops,
                node.in_loc,
                node.inner_calls[0].in_loc,
                loop_guard,
                None,
            )?;
            let n_inner = node.inner_calls.len();
            for (j, inner) in node.inner_calls.iter().enumerate() {
                if j + 1 < n_inner {
                    self.emit_call_node(inner, node.inner_calls[j + 1].in_loc, None)?;
                } else {
                    self.emit_call_node(inner, node.in_loc, Some((node.timer, node.counter)))?;
                }
            }
        }

        // Exit edge 1: timer == 0.
        let mut exit_timer_guard = self.base_nonneg.clone();
        push_unique_ineq(
            &mut exit_timer_guard,
            ineq_le(&ItsLinExpr::var(self.width, node.timer), 0)?,
        );
        self.rules.push(MultiLocRule {
            name: format!("call_{k}_exit_timer"),
            from_loc: node.in_loc,
            to_loc: node.post_loc,
            guard: exit_timer_guard,
            mod_guards: Vec::new(),
            update: id_state(self.width),
            div_witnesses: Vec::new(),
        });

        // Exit edge 2 (optional): call_guard == 0.
        if let Some(gv) = node.guard {
            let mut exit_guard = self.base_nonneg.clone();
            push_unique_ineq(
                &mut exit_guard,
                ineq_le(&ItsLinExpr::var(self.width, gv), 0)?,
            );
            self.rules.push(MultiLocRule {
                name: format!("call_{k}_exit_guard"),
                from_loc: node.in_loc,
                to_loc: node.post_loc,
                guard: exit_guard,
                mod_guards: Vec::new(),
                update: id_state(self.width),
                div_witnesses: Vec::new(),
            });
        }

        // Post-ops: `node.post_loc -> next_loc` (carrying `parent_adj` when closing a parent loop).
        self.emit_chunked_ops(
            &format!("post_{k}"),
            &node.post_ops,
            node.post_loc,
            next_loc,
            self.base_nonneg.clone(),
            parent_adj,
        )?;
        Some(())
    }
}

/// Lower a hierarchical (`L1` or `L2+`, `1 <= depth <= 4`, disjoint headers) [`RegionIr`] into
/// an exact multi-location [`MultiLocSpec`] (`1 + 2 * #CallNodes` core locations + optional
/// chunking locations when a `FlatBlock` has `> 3` branching ops, zero stack variables).
#[must_use]
pub fn lower_l1_to_multiloc_its(
    region: &RegionIr,
    init: &[Nat],
    stop_var: usize,
) -> Option<LoweredHierMultiLoc> {
    lower_l1_to_multiloc_its_with_summaries(region, init, stop_var, &[])
}

/// Summary-assisted lowering of a hierarchical [`RegionIr`] into a [`MultiLocSpec`]:
/// when `summaries` is non-empty, allocates a dedicated `err_loc` (`bad_loc = err_loc,
/// bad_guard = True`), routes halting (`x[stop_var] == 0`) and call-summary precondition
/// violations to `err_loc`, and replaces each summarized `CallNode` with exact direct edges
/// `in_loc -> post_loc` (using Upgrade C [`ItsDivWitness`] for `DivModCall`/`OneHotRingDivMod`).
#[must_use]
pub fn lower_l1_to_multiloc_its_with_summaries(
    region: &RegionIr,
    init: &[Nat],
    stop_var: usize,
    summaries: &[MultiLocCallSummary],
) -> Option<LoweredHierMultiLoc> {
    let width = region.width;
    if !region.has_calls
        || !(1..=MAX_MULTILOC_DEPTH).contains(&region.depth)
        || width == 0
        || width > MAX_MULTILOC_L1_WIDTH
        || init.len() != width
        || stop_var >= width
        || init[stop_var].is_zero()
        || !validate_region_disjoint(region)
    {
        return None;
    }
    let init_i64: Vec<i64> = init
        .iter()
        .map(|v| v.to_u64().and_then(|u| i64::try_from(u).ok()))
        .collect::<Option<_>>()?;

    let id_map: Vec<u32> = (0..width as u32).collect();
    let mut call_locs = Vec::new();
    let (pre_ops, calls) = build_call_tree(region, &id_map, &mut call_locs)?;
    if calls.is_empty() {
        return None;
    }
    // Validate unique valid call_index entries in `summaries`.
    for (i, s) in summaries.iter().enumerate() {
        if s.call_index >= call_locs.len()
            || summaries[..i].iter().any(|o| o.call_index == s.call_index)
        {
            return None;
        }
    }

    let mut init_ineqs = Vec::with_capacity(2 * width);
    for (v, &val) in init_i64.iter().enumerate() {
        let mut pos = vec![0i64; width];
        pos[v] = 1;
        let mut neg = vec![0i64; width];
        neg[v] = -1;
        init_ineqs.push(ItsLinIneq::new(pos, val));
        init_ineqs.push(ItsLinIneq::new(neg, val.checked_neg()?));
    }

    let mut next_loc = 1 + 2 * call_locs.len();
    let err_loc = if summaries.is_empty() {
        None
    } else {
        let e = next_loc;
        next_loc += 1;
        Some(e)
    };

    let mut ctx = LowerCtx {
        width,
        base_nonneg: nonneg_conj(width),
        next_loc,
        err_loc,
        summaries,
        rules: Vec::new(),
    };

    if let Some(eloc) = err_loc {
        let mut halt_g = ctx.base_nonneg.clone();
        push_unique_ineq(&mut halt_g, ineq_le(&ItsLinExpr::var(width, stop_var), 0)?);
        ctx.rules.push(MultiLocRule {
            name: "halt_err".to_owned(),
            from_loc: 0,
            to_loc: eloc,
            guard: halt_g,
            mod_guards: Vec::new(),
            update: id_state(width),
            div_witnesses: Vec::new(),
        });
    }

    ctx.emit_chunked_ops(
        "enter",
        &pre_ops,
        0,
        calls[0].in_loc,
        ctx.base_nonneg.clone(),
        None,
    )?;

    let n_root = calls.len();
    for (k, node) in calls.iter().enumerate() {
        let next_loc = if k + 1 < n_root {
            calls[k + 1].in_loc
        } else {
            0
        };
        ctx.emit_call_node(node, next_loc, None)?;
    }

    let query = if let Some(eloc) = err_loc {
        MultiLocSafetyQuery {
            bad_loc: eloc,
            bad_guard: ItsConjunction::truth(),
            bad_mod_guards: Vec::new(),
        }
    } else {
        let mut sv_pos = vec![0i64; width];
        sv_pos[stop_var] = 1;
        let mut sv_neg = vec![0i64; width];
        sv_neg[stop_var] = -1;
        MultiLocSafetyQuery {
            bad_loc: 0,
            bad_guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(sv_pos, 0), ItsLinIneq::new(sv_neg, 0)],
                mods: Vec::new(),
            },
            bad_mod_guards: Vec::new(),
        }
    };

    let spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: ctx.next_loc,
            num_vars: width,
            init_loc: 0,
            init_constraints: ItsConjunction {
                ineqs: init_ineqs,
                mods: Vec::new(),
            },
            rules: ctx.rules,
        },
        mode: MultiLocMode::Safety(query),
    };
    spec.validate().ok()?;

    Some(LoweredHierMultiLoc {
        spec,
        call_locs,
        stop_var,
        err_loc,
    })
}
