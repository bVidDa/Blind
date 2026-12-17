//! Route 2 of Native `L1` `PhaseAtlas`: Single-`CallNode` L1 Stabilization Theorem (`P^2(x) = P(x)`).

use blind_cone::mixed::MixedSign;
use blind_ir::past::{PastCone, PastExpr};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use crate::hierarchy::compositional_prove::{compute_body_must_zero, extract_flat_call_ops};
use crate::l0::ehrhart::Rat;
use crate::l0::phase_atlas::{
    build_phase_atlas, PhaseAtlas, PhaseCertKind, PhaseKind, PhaseRegion,
};
use crate::proof_cert::valid_proof_ops;

use super::{
    assemble_atlas, past_cone_density, push_region, push_region_filtered, rat_from_pair,
    split_expr_pos_zero, states_equal_on_cone, sym_step_ops, HALTS_1, MAX_SYM_BRANCHES, PERIODIC_1,
};

fn body_consumes(ops: &[CompactOp], v: usize) -> bool {
    let vu = v as u32;
    ops.iter().any(|op| op.src_slice().contains(&vu))
}

fn body_targets(ops: &[CompactOp], v: usize) -> bool {
    let vu = v as u32;
    ops.iter().any(|op| op.target_slice().contains(&vu))
}

fn zero_mask_closed(ops: &[CompactOp], z_mask: u16) -> bool {
    ops.iter().all(|op| {
        let dead = op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .any(|&v| ((z_mask >> v) & 1) != 0);
        dead || op.target_slice().iter().all(|&t| ((z_mask >> t) & 1) == 0)
    })
}

fn sub_zero_persists(
    body_ops: &[CompactOp],
    sub: &PastCone,
    st1: &[PastExpr],
    sv: usize,
    g_opt: Option<usize>,
) -> bool {
    if g_opt == Some(sv)
        || !body_targets(body_ops, sv)
        || g_opt.is_some_and(|g| sub.classify_sign(&st1[g]) == MixedSign::Zero)
    {
        return true;
    }
    let mut z_mask = 1u16 << sv;
    for (v, expr) in st1.iter().enumerate() {
        if sub.classify_sign(expr) == MixedSign::Zero {
            z_mask |= 1u16 << v;
        }
    }
    if zero_mask_closed(body_ops, z_mask) {
        return true;
    }
    sym_step_ops(body_ops, sub.k, sub.clone(), st1.to_vec(), 2)
        .is_some_and(|s2| s2.len() == 1 && states_equal_on_cone(sub, &s2[0].1, st1, sub.k))
}

fn classify_body_step1_sub(
    body_ops: &[CompactOp],
    sub: &PastCone,
    st1: &[PastExpr],
    sv: usize,
    g_opt: Option<usize>,
) -> (PhaseKind, PhaseCertKind) {
    match sub.classify_sign(&st1[sv]) {
        MixedSign::Zero if sub_zero_persists(body_ops, sub, st1, sv, g_opt) => {
            (HALTS_1, PhaseCertKind::LinearMatrix)
        }
        MixedSign::Pos => {
            let stops_at_1 = g_opt.is_some_and(|g| sub.classify_sign(&st1[g]) == MixedSign::Zero);
            let idemp = stops_at_1
                || sym_step_ops(body_ops, sub.k, sub.clone(), st1.to_vec(), 2).is_some_and(|s2| {
                    s2.len() == 1 && states_equal_on_cone(sub, &s2[0].1, st1, sub.k)
                });
            if idemp {
                (PERIODIC_1, PhaseCertKind::LinearMatrix)
            } else {
                (PhaseKind::Open, PhaseCertKind::Open)
            }
        }
        _ => (PhaseKind::Open, PhaseCertKind::Open),
    }
}

fn emit_refined_with_density(
    parent: &PastCone,
    parent_density: &Rat,
    refined: Vec<(PastCone, PhaseKind, PhaseCertKind)>,
    out: &mut Vec<PhaseRegion>,
) {
    if refined.len() == 1 {
        let (c, p, ck) = refined.into_iter().next().unwrap();
        push_region(out, c, p, parent_density, ck);
        return;
    }
    let (mut vols, mut sum) = (Vec::with_capacity(refined.len()), Rat::zero());
    for (c, _, _) in &refined {
        let Some(v) = past_cone_density(c) else {
            push_region(
                out,
                parent.clone(),
                PhaseKind::Open,
                parent_density,
                PhaseCertKind::Open,
            );
            return;
        };
        sum = sum.add(&v);
        vols.push(v);
    }
    if &sum == parent_density {
        for ((c, p, ck), v) in refined.into_iter().zip(vols) {
            push_region(out, c, p, &v, ck);
        }
    } else {
        push_region(
            out,
            parent.clone(),
            PhaseKind::Open,
            parent_density,
            PhaseCertKind::Open,
        );
    }
}

fn refine_body_cone_step1(
    body_ops: &[CompactOp],
    cone: &PastCone,
    sv: usize,
    g_opt: Option<usize>,
    parent_density: &Rat,
    out: &mut Vec<PhaseRegion>,
) {
    let w = cone.k;
    let init_st: Vec<PastExpr> = (0..w).map(PastExpr::unit).collect();
    let Some(branches) = sym_step_ops(body_ops, w, cone.clone(), init_st, MAX_SYM_BRANCHES) else {
        push_region(
            out,
            cone.clone(),
            PhaseKind::Open,
            parent_density,
            PhaseCertKind::Open,
        );
        return;
    };
    let mut refined = Vec::with_capacity(branches.len());
    for (sub, st1) in branches {
        let (p, ck) = classify_body_step1_sub(body_ops, &sub, &st1, sv, g_opt);
        if p != PhaseKind::Open {
            refined.push((sub, p, ck));
            continue;
        }
        if matches!(
            sub.classify_sign(&st1[sv]),
            MixedSign::NonNeg | MixedSign::Unknown
        ) {
            if let Some((pos_c, zero_c)) = split_expr_pos_zero(&sub, &st1[sv], w) {
                if let Some(zc) = zero_c {
                    let (pz, ckz) = classify_body_step1_sub(body_ops, &zc, &st1, sv, g_opt);
                    refined.push((zc, pz, ckz));
                }
                if let Some(pc) = pos_c {
                    let (pp, ckp) = classify_body_step1_sub(body_ops, &pc, &st1, sv, g_opt);
                    refined.push((pc, pp, ckp));
                }
                continue;
            }
        }
        refined.push((sub, PhaseKind::Open, PhaseCertKind::Open));
    }
    emit_refined_with_density(cone, parent_density, refined, out);
}

/// For `sv == timer` with `guard == Some(g)`: when `body(x)[g] == 0` in 1 step on `cone`,
/// `y[t] = x[t] - 1`, so `x[t] > x[g]` (since `x[g] >= 1`) guarantees `x[t] >= 2` -> `Periodic(1)`.
fn refine_timer_guard_step1(
    body_ops: &[CompactOp],
    cone: &PastCone,
    t: usize,
    g: usize,
    parent_density: &Rat,
    out: &mut Vec<PhaseRegion>,
) {
    let w = cone.k;
    let init_st: Vec<PastExpr> = (0..w).map(PastExpr::unit).collect();
    let Some(branches) = sym_step_ops(body_ops, w, cone.clone(), init_st, 16) else {
        push_region(
            out,
            cone.clone(),
            PhaseKind::Open,
            parent_density,
            PhaseCertKind::Open,
        );
        return;
    };
    let (Ok(Some(t_gt_g)), Ok(Some(g_ge_t))) = (
        PastExpr::unit(t)
            .sub(&PastExpr::unit(g), w)
            .map_or(Ok(None), |e| cone.with_ineq(e, true)),
        PastExpr::unit(g)
            .sub(&PastExpr::unit(t), w)
            .map_or(Ok(None), |e| cone.with_ineq(e, false)),
    ) else {
        push_region(
            out,
            cone.clone(),
            PhaseKind::Open,
            parent_density,
            PhaseCertKind::Open,
        );
        return;
    };
    if branches
        .iter()
        .all(|(sub, st1)| sub.classify_sign(&st1[g]) == MixedSign::Zero)
    {
        emit_refined_with_density(
            cone,
            parent_density,
            vec![
                (t_gt_g, PERIODIC_1, PhaseCertKind::LinearMatrix),
                (g_ge_t, PhaseKind::Open, PhaseCertKind::Open),
            ],
            out,
        );
    } else {
        push_region(
            out,
            cone.clone(),
            PhaseKind::Open,
            parent_density,
            PhaseCertKind::Open,
        );
    }
}

pub(super) fn try_build_route2_single_call(
    region: &RegionIr,
    stop_var: usize,
) -> Option<PhaseAtlas> {
    if region.items.len() != 1 {
        return None;
    }
    let RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    } = &region.items[0]
    else {
        return None;
    };
    let w = region.width;
    let body_ops = extract_flat_call_ops(w, *timer, *guard, *counter, child, local_to_parent)?;
    if !valid_proof_ops(&body_ops, w) {
        return None;
    }
    let (t, g_opt, c_opt, sv) = (
        *timer as usize,
        guard.map(|g| g as usize),
        counter.map(|c| c as usize),
        stop_var,
    );

    let (mut regions, zero_rat, one_rat) = (Vec::new(), Rat::zero(), Rat::one());
    if sv != t {
        let face = PastCone {
            k: w,
            zero_mask: 1u16 << t,
            pos_mask: 1u16 << sv,
            ineqs: SmallVec::new(),
        };
        push_region(
            &mut regions,
            face,
            PERIODIC_1,
            &zero_rat,
            PhaseCertKind::LinearMatrix,
        );
    }
    if let Some(g) = g_opt.filter(|&g| sv != g) {
        let face = PastCone {
            k: w,
            zero_mask: 1u16 << g,
            pos_mask: (1u16 << sv) | (1u16 << t),
            ineqs: SmallVec::new(),
        };
        push_region(
            &mut regions,
            face,
            PERIODIC_1,
            &zero_rat,
            PhaseCertKind::LinearMatrix,
        );
    }

    let active_pos = (1u16 << sv) | (1u16 << t) | g_opt.map_or(0, |g| 1u16 << g);
    let active_cone = PastCone {
        k: w,
        zero_mask: 0,
        pos_mask: active_pos,
        ineqs: SmallVec::new(),
    };

    // Case A: `stop_var == timer`.
    if sv == t {
        let Some(g) = g_opt.filter(|&g| body_consumes(&body_ops, g)) else {
            push_region(
                &mut regions,
                active_cone,
                HALTS_1,
                &one_rat,
                PhaseCertKind::LinearMatrix,
            );
            return Some(assemble_atlas(w, sv, regions, None));
        };
        if let Some(body_atlas_g) = build_phase_atlas(&body_ops, w, g) {
            for reg in &body_atlas_g.regions {
                if (reg.cone.zero_mask & active_pos) != 0 {
                    continue;
                }
                let mut c = reg.cone.clone();
                c.pos_mask |= active_pos;
                if !c.is_feasible() {
                    continue;
                }
                let d = rat_from_pair(&reg.density_num, &reg.density_den);
                if reg.phase.is_never_halt() {
                    push_region_filtered(
                        &mut regions,
                        c,
                        HALTS_1,
                        &d,
                        reg.cert_kind,
                        reg.arith_filter.clone(),
                    );
                } else if reg.arith_filter.is_some() {
                    push_region_filtered(
                        &mut regions,
                        c,
                        PhaseKind::Open,
                        &d,
                        PhaseCertKind::Open,
                        reg.arith_filter.clone(),
                    );
                } else {
                    refine_timer_guard_step1(&body_ops, &c, t, g, &d, &mut regions);
                }
            }
            return Some(assemble_atlas(w, sv, regions, None));
        }
        refine_timer_guard_step1(&body_ops, &active_cone, t, g, &one_rat, &mut regions);
        return Some(assemble_atlas(w, sv, regions, None));
    }

    // Case B: `stop_var == counter` or `stop_var` never consumed by `body_ops`.
    if c_opt == Some(sv) || !body_consumes(&body_ops, sv) {
        push_region(
            &mut regions,
            active_cone,
            PERIODIC_1,
            &one_rat,
            PhaseCertKind::LinearMatrix,
        );
        return Some(assemble_atlas(w, sv, regions, None));
    }

    // Case C: `stop_var` consumed by `body_ops`.
    let mz = compute_body_must_zero(&body_ops, w);
    if mz[sv] {
        let z_mask = mz
            .iter()
            .enumerate()
            .fold(0u16, |m, (v, &z)| if z { m | (1u16 << v) } else { m });
        if g_opt == Some(sv)
            || g_opt.is_some_and(|g| mz[g])
            || !body_targets(&body_ops, sv)
            || zero_mask_closed(&body_ops, z_mask)
        {
            push_region(
                &mut regions,
                active_cone,
                HALTS_1,
                &one_rat,
                PhaseCertKind::LinearMatrix,
            );
            return Some(assemble_atlas(w, sv, regions, None));
        }
    }

    if let Some(body_atlas_sv) = build_phase_atlas(&body_ops, w, sv) {
        if !body_atlas_sv.regions.is_empty() {
            for reg in &body_atlas_sv.regions {
                if (reg.cone.zero_mask & active_pos) != 0 {
                    continue;
                }
                let mut c = reg.cone.clone();
                c.pos_mask |= active_pos;
                if !c.is_feasible() {
                    continue;
                }
                let d = rat_from_pair(&reg.density_num, &reg.density_den);
                if reg.phase.is_never_halt() {
                    push_region_filtered(
                        &mut regions,
                        c,
                        PERIODIC_1,
                        &d,
                        reg.cert_kind,
                        reg.arith_filter.clone(),
                    );
                } else if reg.arith_filter.is_some() {
                    push_region_filtered(
                        &mut regions,
                        c,
                        PhaseKind::Open,
                        &d,
                        PhaseCertKind::Open,
                        reg.arith_filter.clone(),
                    );
                } else {
                    refine_body_cone_step1(&body_ops, &c, sv, g_opt, &d, &mut regions);
                }
            }
            return Some(assemble_atlas(w, sv, regions, None));
        }
    }

    refine_body_cone_step1(&body_ops, &active_cone, sv, g_opt, &one_rat, &mut regions);
    Some(assemble_atlas(w, sv, regions, None))
}
