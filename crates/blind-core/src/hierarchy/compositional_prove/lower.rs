use super::*;

#[derive(Clone)]
struct PassBranch {
    guard: ItsConjunction,
    state: Vec<ItsLinExpr>,
    divmod_slot: Option<(i64, ItsLinExpr, i64, ItsLinExpr)>, // (d, total, rem, total - rem)
}

fn nonneg_guard(w: usize) -> ItsConjunction {
    ItsConjunction {
        ineqs: (0..w)
            .map(|v| {
                let mut c = vec![0i64; w];
                c[v] = -1;
                ItsLinIneq::new(c, 0)
            })
            .collect(),
        mods: Vec::new(),
    }
}

fn point_init_conj(anchor: &[i64]) -> ItsConjunction {
    let w = anchor.len();
    let mut ineqs = Vec::with_capacity(2 * w);
    for (v, &val) in anchor.iter().enumerate() {
        let (mut p, mut n) = (vec![0i64; w], vec![0i64; w]);
        p[v] = 1;
        n[v] = -1;
        ineqs.push(ItsLinIneq::new(p, val));
        ineqs.push(ItsLinIneq::new(n, -val));
    }
    ItsConjunction {
        ineqs,
        mods: Vec::new(),
    }
}

fn apply_flat_to_pass(ops: &[CompactOp], branches: Vec<PassBranch>) -> Option<Vec<PassBranch>> {
    let mut out = Vec::new();
    for br in branches {
        for rb in sym_exec_flat_ops(
            ops,
            vec![BodyBranch {
                state: br.state,
                guard: br.guard,
            }],
        )? {
            out.push(PassBranch {
                guard: rb.guard,
                state: rb.state,
                divmod_slot: br.divmod_slot.clone(),
            });
            if out.len() > MAX_ITS_BRANCHES {
                return None;
            }
        }
    }
    Some(out)
}

fn split_pos_var(
    br: PassBranch,
    var: usize,
    skipped: &mut Vec<PassBranch>,
    active: &mut Vec<PassBranch>,
) -> Option<()> {
    let e = br.state[var].clone();
    if lin_is_zero(&e) {
        skipped.push(br);
    } else if lin_pos(&e) {
        active.push(br);
    } else {
        let (mut b_skip, mut b_go) = (br.clone(), br);
        b_skip.guard.ineqs.push(ineq_le(&e, 0)?);
        b_go.guard.ineqs.push(ineq_ge(&e, 1)?);
        skipped.push(b_skip);
        active.push(b_go);
    }
    Some(())
}

fn apply_affine_step(
    br: &mut PassBranch,
    w: usize,
    tu: usize,
    cu: Option<usize>,
    deltas: &[(usize, i64)],
    done: &ItsLinExpr,
    t_after: ItsLinExpr,
) -> Option<()> {
    for &(dv, delta) in deltas {
        br.state[dv] = lin_add(&br.state[dv], &lin_scale(done, delta)?)?;
    }
    br.state[tu] = t_after;
    if let Some(c) = cu {
        br.state[c] = lin_add(&br.state[c], done)?;
    }
    let _ = w;
    Some(())
}

pub(crate) fn lower_region_pass_to_its(
    region: &RegionIr,
    anchor: &[i64],
    stop_var: usize,
    call_summaries: &[CallSummaryEntry],
) -> Option<LoweredPass> {
    let w = region.width;
    let mut by_item = vec![None; region.items.len()];
    for entry in call_summaries {
        if entry.item_index >= region.items.len() || by_item[entry.item_index].is_some() {
            return None;
        }
        by_item[entry.item_index] = Some(entry);
    }
    let mut branches = vec![PassBranch {
        guard: nonneg_guard(w),
        state: (0..w).map(|v| ItsLinExpr::var(w, v)).collect(),
        divmod_slot: None,
    }];
    let mut obligations: Vec<CallSiteObligation> = Vec::new();
    let mut push_ob = |g: &ItsConjunction, expr: &ItsLinExpr, target: i64| {
        if lin_as_const(expr) != Some(target) {
            obligations.push(CallSiteObligation {
                pre_guard: g.clone(),
                expr: expr.clone(),
                target_const: target,
            });
        }
    };

    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => branches = apply_flat_to_pass(ops, branches)?,
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let entry = by_item[idx]?;
                let summary = &entry.summary;
                let (tu, gu, cu) = (
                    *timer as usize,
                    guard.map(|g| g as usize),
                    counter.map(|c| c as usize),
                );
                match summary {
                    CallSummaryKind::DeadCall { reason } => {
                        let zv = match reason {
                            DeadCallReason::TimerZero => tu,
                            DeadCallReason::GuardZero { guard_var } => *guard_var,
                        };
                        for br in &branches {
                            if br.divmod_slot.is_some() {
                                return None;
                            }
                            push_ob(&br.guard, &br.state[zv], 0);
                        }
                    }
                    CallSummaryKind::SingleStepCall { mode } => {
                        let cops = if child.has_calls {
                            None
                        } else {
                            Some(extract_flat_call_ops(
                                w,
                                *timer,
                                *guard,
                                *counter,
                                child,
                                local_to_parent,
                            )?)
                        };
                        let mut next = Vec::new();
                        for br in branches {
                            let dim = br.state[0].coeffs.len();
                            let mut enter = Vec::new();
                            split_pos_var(br, tu, &mut next, &mut enter)?;
                            if let Some(g) = gu {
                                let mut filt = Vec::new();
                                for cur in enter {
                                    split_pos_var(cur, g, &mut next, &mut filt)?;
                                }
                                enter = filt;
                            }
                            for ent in enter {
                                let t_entry = ent.state[tu].clone();
                                let body_out: Vec<PassBranch> = if let Some(ref ops) = cops {
                                    apply_flat_to_pass(ops, vec![ent])?
                                } else {
                                    let slot = ent.divmod_slot.clone();
                                    sym_exec_region_with_summaries(
                                        child,
                                        local_to_parent,
                                        &entry.child_summaries,
                                        vec![BodyBranch {
                                            state: ent.state,
                                            guard: ent.guard,
                                        }],
                                    )?
                                    .into_iter()
                                    .map(|rb| PassBranch {
                                        guard: rb.guard,
                                        state: rb.state,
                                        divmod_slot: slot.clone(),
                                    })
                                    .collect()
                                };
                                for mut bd in body_out {
                                    match mode {
                                        SingleStepMode::IdempotentBody => {
                                            bd.state[tu] = lin_const(dim, 0);
                                            if let Some(c) = cu {
                                                bd.state[c] = lin_add(&bd.state[c], &t_entry)?;
                                            }
                                        }
                                        SingleStepMode::GuardClearedInOne { .. } => {
                                            bd.state[tu] = t_entry.sub(&lin_const(dim, 1))?;
                                            if let Some(c) = cu {
                                                bd.state[c] =
                                                    lin_add(&bd.state[c], &lin_const(dim, 1))?;
                                            }
                                        }
                                    }
                                    next.push(bd);
                                    if next.len() > MAX_ITS_BRANCHES {
                                        return None;
                                    }
                                }
                            }
                        }
                        branches = next;
                    }
                    CallSummaryKind::AffineDrainCall(aff) => {
                        let g_drains =
                            gu.is_some_and(|g| aff.deltas.iter().any(|&(v, d)| v == g && d == -1));
                        let mut next = Vec::new();
                        for br in branches {
                            if br.divmod_slot.is_some() {
                                return None;
                            }
                            for &(fv, fc) in &aff.fixed_vars {
                                push_ob(&br.guard, &br.state[fv], fc);
                            }
                            let t_e = br.state[tu].clone();
                            if g_drains {
                                let g_e = br.state[gu?].clone();
                                let diff = g_e.sub(&t_e)?;
                                let (mut b1, mut b2) = (br.clone(), br);
                                b1.guard.ineqs.push(ineq_ge(&diff, 0)?);
                                apply_affine_step(
                                    &mut b1,
                                    w,
                                    tu,
                                    cu,
                                    &aff.deltas,
                                    &t_e,
                                    lin_const(w, 0),
                                )?;
                                b2.guard.ineqs.push(ineq_le(&diff, -1)?);
                                apply_affine_step(
                                    &mut b2,
                                    w,
                                    tu,
                                    cu,
                                    &aff.deltas,
                                    &g_e,
                                    t_e.sub(&g_e)?,
                                )?;
                                next.extend([b1, b2]);
                            } else if let Some(g) = gu {
                                let mut act = Vec::new();
                                split_pos_var(br, g, &mut next, &mut act)?;
                                for mut b in act {
                                    let te = b.state[tu].clone();
                                    apply_affine_step(
                                        &mut b,
                                        w,
                                        tu,
                                        cu,
                                        &aff.deltas,
                                        &te,
                                        lin_const(w, 0),
                                    )?;
                                    next.push(b);
                                }
                            } else {
                                let mut b = br;
                                apply_affine_step(
                                    &mut b,
                                    w,
                                    tu,
                                    cu,
                                    &aff.deltas,
                                    &t_e,
                                    lin_const(w, 0),
                                )?;
                                next.push(b);
                            }
                            if next.len() > MAX_ITS_BRANCHES {
                                return None;
                            }
                        }
                        branches = next;
                    }
                    CallSummaryKind::DivModCall(dm) => {
                        let d = dm.divisor as i64;
                        let mut next = Vec::new();
                        for br in branches {
                            if br.divmod_slot.is_some() {
                                return None;
                            }
                            for &(fv, fc) in &dm.fixed_vars {
                                push_ob(&br.guard, &br.state[fv], fc);
                            }
                            let sum_rs =
                                lin_add(&br.state[dm.remainder_var], &br.state[dm.complement_var])?;
                            push_ob(&br.guard, &sum_rs, d - 1);
                            let mut active = Vec::new();
                            if let Some(g) = gu {
                                split_pos_var(br, g, &mut next, &mut active)?;
                            } else {
                                active.push(br);
                            }
                            for abr in active {
                                let te = abr.state[tu].clone();
                                let total = lin_add(
                                    &lin_add(
                                        &lin_scale(&abr.state[dm.quotient_var], d)?,
                                        &abr.state[dm.remainder_var],
                                    )?,
                                    &te,
                                )?;
                                for rem in 0..d {
                                    let mut b = PassBranch {
                                        guard: resize_conj(&abr.guard, w + 1),
                                        state: abr
                                            .state
                                            .iter()
                                            .map(|e| resize_expr(e, w + 1))
                                            .collect(),
                                        divmod_slot: None,
                                    };
                                    let mut mc = total.coeffs.clone();
                                    mc.push(0);
                                    b.guard.mods.push(ItsModGuard::new(
                                        mc,
                                        d,
                                        (rem - total.constant).rem_euclid(d),
                                    ));
                                    let t_ext = resize_expr(&te, w + 1);
                                    b.state[dm.quotient_var] = ItsLinExpr::var(w + 1, w);
                                    b.state[dm.remainder_var] = lin_const(w + 1, rem);
                                    b.state[dm.complement_var] = lin_const(w + 1, d - 1 - rem);
                                    b.state[tu] = lin_const(w + 1, 0);
                                    if let Some(c) = cu {
                                        b.state[c] = lin_add(&b.state[c], &t_ext)?;
                                    }
                                    for &(ev, ed) in &dm.extra_deltas {
                                        b.state[ev] =
                                            lin_add(&b.state[ev], &lin_scale(&t_ext, ed)?)?;
                                    }
                                    b.divmod_slot = Some((
                                        d,
                                        total.clone(),
                                        rem,
                                        total.sub(&lin_const(w, rem))?,
                                    ));
                                    next.push(b);
                                    if next.len() > MAX_ITS_BRANCHES {
                                        return None;
                                    }
                                }
                            }
                        }
                        branches = next;
                    }
                    CallSummaryKind::OneHotRingDivMod(ring) => {
                        let d = ring.ring_vars.len() as i64;
                        let mut next = Vec::new();
                        for br in branches {
                            if br.divmod_slot.is_some() {
                                return None;
                            }
                            for &(fv, fc) in &ring.fixed_vars {
                                push_ob(&br.guard, &br.state[fv], fc);
                            }
                            let mut sum_ring = lin_const(w, 0);
                            for &rv in &ring.ring_vars {
                                sum_ring = lin_add(&sum_ring, &br.state[rv])?;
                            }
                            push_ob(&br.guard, &sum_ring, 1);
                            let mut active = Vec::new();
                            if let Some(g) = gu {
                                split_pos_var(br, g, &mut next, &mut active)?;
                            } else {
                                active.push(br);
                            }
                            for abr in active {
                                let te = abr.state[tu].clone();
                                let mut phase_expr = lin_const(w, 0);
                                for (idx, &rv) in ring.ring_vars.iter().enumerate().skip(1) {
                                    phase_expr = lin_add(
                                        &phase_expr,
                                        &lin_scale(&abr.state[rv], idx as i64)?,
                                    )?;
                                }
                                let total = lin_add(
                                    &lin_add(
                                        &lin_scale(&abr.state[ring.quotient_var], d)?,
                                        &phase_expr,
                                    )?,
                                    &te,
                                )?;
                                for rem in 0..d {
                                    let mut b = PassBranch {
                                        guard: resize_conj(&abr.guard, w + 1),
                                        state: abr
                                            .state
                                            .iter()
                                            .map(|e| resize_expr(e, w + 1))
                                            .collect(),
                                        divmod_slot: None,
                                    };
                                    let mut mc = total.coeffs.clone();
                                    mc.push(0);
                                    b.guard.mods.push(ItsModGuard::new(
                                        mc,
                                        d,
                                        (rem - total.constant).rem_euclid(d),
                                    ));
                                    let t_ext = resize_expr(&te, w + 1);
                                    b.state[ring.quotient_var] = ItsLinExpr::var(w + 1, w);
                                    for (idx, &rv) in ring.ring_vars.iter().enumerate() {
                                        b.state[rv] =
                                            lin_const(w + 1, i64::from(idx as i64 == rem));
                                    }
                                    b.state[tu] = lin_const(w + 1, 0);
                                    if let Some(c) = cu {
                                        b.state[c] = lin_add(&b.state[c], &t_ext)?;
                                    }
                                    for &(ev, ed) in &ring.extra_deltas {
                                        b.state[ev] =
                                            lin_add(&b.state[ev], &lin_scale(&t_ext, ed)?)?;
                                    }
                                    b.divmod_slot = Some((
                                        d,
                                        total.clone(),
                                        rem,
                                        total.sub(&lin_const(w, rem))?,
                                    ));
                                    next.push(b);
                                    if next.len() > MAX_ITS_BRANCHES {
                                        return None;
                                    }
                                }
                            }
                        }
                        branches = next;
                    }
                }
            }
        }
    }

    let (mut rules, uses_convex_divmod) = (Vec::new(), false);
    for (bi, br) in branches.into_iter().enumerate() {
        let Some((d, total, rem, total_sub_rem)) = br.divmod_slot else {
            rules.push(ItsRule {
                name: format!("pass_{bi}"),
                guard: br.guard,
                update: br.state,
                div_witnesses: Vec::new(),
            });
            continue;
        };
        let guard_uses_q = br.guard.ineqs.iter().any(|iq| iq.coeffs[w] != 0)
            || br.guard.mods.iter().any(|mg| mg.coeffs[w] != 0);
        if guard_uses_q {
            return None;
        }
        let base_g = resize_conj(&br.guard, w);
        if br.state.iter().all(|e| e.coeffs[w] % d == 0) {
            let upd: Option<Vec<_>> = br
                .state
                .iter()
                .map(|e| sub_slot_exact(e, w, d, &total_sub_rem))
                .collect();
            rules.push(ItsRule {
                name: format!("pass_{bi}"),
                guard: base_g,
                update: upd?,
                div_witnesses: Vec::new(),
            });
        } else {
            // Exact pure-LIA ItsDivWitness (Upgrade C): replaces lossy convex approximation!
            rules.push(ItsRule {
                name: format!("pass_{bi}"),
                guard: base_g,
                update: br.state,
                div_witnesses: vec![ItsDivWitness {
                    divisor: d,
                    expr: total,
                    remainder: rem,
                }],
            });
        }
    }

    let mut unsafe_disjuncts = Vec::with_capacity(1 + 2 * obligations.len());
    let mut sv_le0 = vec![0i64; w];
    sv_le0[stop_var] = 1;
    unsafe_disjuncts.push(ItsConjunction {
        ineqs: vec![ItsLinIneq::new(sv_le0, 0)],
        mods: Vec::new(),
    });
    for ob in obligations {
        let (mut c_hi, mut c_lo) = (ob.pre_guard.clone(), ob.pre_guard);
        c_hi.ineqs
            .push(ineq_ge(&ob.expr, ob.target_const.checked_add(1)?)?);
        c_lo.ineqs
            .push(ineq_le(&ob.expr, ob.target_const.checked_sub(1)?)?);
        unsafe_disjuncts.extend([c_hi, c_lo]);
    }
    let its = NondetIts {
        vars: (0..w).map(|v| format!("x{v}")).collect(),
        init: point_init_conj(anchor),
        rules,
    };
    Some(LoweredPass {
        its,
        query: ItsSafetyQuery::Safety { unsafe_disjuncts },
        uses_convex_divmod,
    })
}

// ---- Recursive L2+ CallNode summary discovery ----

/// Recursively infer verified [`CallSummaryEntry`] candidates for a `CallNode` at `idx`
/// (supporting both `L1` flat bodies and `L2+` nested call bodies).
pub(super) fn infer_call_entry_candidates(
    region: &RegionIr,
    idx: usize,
    anchor: &[i64],
    pre_zero: &[bool],
    depth_left: usize,
) -> Vec<CallSummaryEntry> {
    let RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    } = &region.items[idx]
    else {
        return Vec::new();
    };
    if !child.has_calls {
        return infer_call_candidates(region, idx, anchor, pre_zero)
            .into_iter()
            .map(|summary| CallSummaryEntry {
                item_index: idx,
                summary,
                child_summaries: Vec::new(),
            })
            .collect();
    }
    if depth_left == 0
        || !verify::validate_call_node_disjoint(
            region.width,
            *timer,
            *guard,
            *counter,
            child.width,
            local_to_parent,
        )
    {
        return Vec::new();
    }
    let child_anchor: Vec<i64> = local_to_parent
        .iter()
        .map(|&pv| anchor[pv as usize])
        .collect();
    let mut cz = vec![false; child.width];
    let mut per_inner: Vec<Vec<CallSummaryEntry>> = Vec::new();
    for (ci, item) in child.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => propagate_must_zero_flat(ops, &mut cz),
            RegionItem::CallNode { .. } => {
                let cands =
                    infer_call_entry_candidates(child, ci, &child_anchor, &cz, depth_left - 1);
                if cands.is_empty() {
                    return Vec::new();
                }
                if !matches!(cands[0].summary, CallSummaryKind::DeadCall { .. }) {
                    cz.fill(false);
                }
                per_inner.push(cands);
            }
        }
    }
    let mut child_combos: Vec<Vec<CallSummaryEntry>> = vec![Vec::new()];
    for cands in per_inner {
        let mut next = Vec::new();
        'outer: for base in &child_combos {
            for cand in &cands {
                let mut c = base.clone();
                c.push(cand.clone());
                next.push(c);
                if next.len() >= 8 {
                    break 'outer;
                }
            }
        }
        child_combos = next;
    }

    let (tu, gu, cu) = (
        *timer as usize,
        guard.map(|g| g as usize),
        counter.map(|c| c as usize),
    );
    let mut out = Vec::new();
    let mut probe_child: Vec<Nat> = child_anchor
        .iter()
        .map(|&v| Nat::from_u64(v.max(0) as u64))
        .collect();
    if let Some(g) = gu {
        if let Some(pos) = local_to_parent.iter().position(|&pv| pv as usize == g) {
            if probe_child[pos] < Nat::from_u64(2) {
                probe_child[pos] = Nat::from_u64(2);
            }
        }
    }
    let before = probe_child.clone();
    let mut fuel = 16_384u64;
    let stepped_ok = step_region_bounded(child, &mut probe_child, &mut fuel, 512).is_ok();

    for c_summs in child_combos {
        if pre_zero[tu] || anchor[tu] == 0 {
            let e = CallSummaryEntry {
                item_index: idx,
                summary: CallSummaryKind::DeadCall {
                    reason: DeadCallReason::TimerZero,
                },
                child_summaries: c_summs.clone(),
            };
            if verify_call_entry_static(region, &e) {
                out.push(e);
            }
        }
        if let Some(g) = gu.filter(|&g| pre_zero[g] || anchor[g] == 0) {
            let e = CallSummaryEntry {
                item_index: idx,
                summary: CallSummaryKind::DeadCall {
                    reason: DeadCallReason::GuardZero { guard_var: g },
                },
                child_summaries: c_summs.clone(),
            };
            if verify_call_entry_static(region, &e) {
                out.push(e);
            }
        }
        if stepped_ok {
            let mut fixed_vars = Vec::new();
            let mut deltas = Vec::new();
            let mut ok_aff = true;
            for (li, &pv_u32) in local_to_parent.iter().enumerate() {
                let pv = pv_u32 as usize;
                if pv == tu || cu == Some(pv) {
                    continue;
                }
                if probe_child[li] == before[li] {
                    if gu != Some(pv) {
                        fixed_vars.push((pv, anchor[pv]));
                    }
                } else {
                    let (Some(a), Some(b)) = (probe_child[li].to_u64(), before[li].to_u64()) else {
                        ok_aff = false;
                        break;
                    };
                    let Some(d) = (a as i64).checked_sub(b as i64) else {
                        ok_aff = false;
                        break;
                    };
                    if (Some(pv) == gu && d != -1) || (Some(pv) != gu && d < 0) {
                        ok_aff = false;
                        break;
                    }
                    deltas.push((pv, d));
                }
            }
            if ok_aff && !deltas.is_empty() {
                fixed_vars.sort_by_key(|&(v, _)| v);
                deltas.sort_by_key(|&(v, _)| v);
                let mut aff = AffineDrainSummary {
                    fixed_vars,
                    deltas,
                    drain_step: 1,
                };
                let mut e = CallSummaryEntry {
                    item_index: idx,
                    summary: CallSummaryKind::AffineDrainCall(aff.clone()),
                    child_summaries: c_summs.clone(),
                };
                if verify_call_entry_static(region, &e) {
                    let mut fi = 0;
                    while fi < aff.fixed_vars.len() {
                        let rm = aff.fixed_vars.remove(fi);
                        let test = CallSummaryEntry {
                            item_index: idx,
                            summary: CallSummaryKind::AffineDrainCall(aff.clone()),
                            child_summaries: c_summs.clone(),
                        };
                        if !verify_call_entry_static(region, &test) {
                            aff.fixed_vars.insert(fi, rm);
                            fi += 1;
                        }
                    }
                    e.summary = CallSummaryKind::AffineDrainCall(aff);
                    out.push(e);
                }
            }
        }
    }
    out
}
