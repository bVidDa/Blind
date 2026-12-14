//! Sound Euclidean subtraction & monotone drain classification for `PhaseAtlas`.
//!
//! Certifies open cones via:
//! 1. Constant-step monotone drain (`y_k = y_0 + k * delta(y_0)` on drain cone `D` with invariant
//!    `delta(P_D(y)) == delta(y)` and strict Lyapunov decrease) + full exit-boundary verification.
//! 2. Exact invariant-hyperplane & 1-pass subcone refinement with Ehrhart density conservation.
//! 3. Alternating Lyapunov active-sum drain (`sum_{i in A} y_i` strictly decreasing to halt).
//!
//! Zero floating-point arithmetic, 100% pointwise sound, `wasm32`-clean.

use blind_ir::past::PastCone;
use smallvec::SmallVec;

use super::cone_algebra::{
    step_symbolic_ops, Cone, Feas, LinExpr, PassOut, Sign, MAX_CORE_VARS, MAX_INEQS,
};
use super::ehrhart::{core_cone_to_past_cone, ConePhaseLeaf, LinearHalfspace, Rat};
use super::ehrhart_decomp::polytope_volume_and_witness_decomp;
use super::phase_atlas::classify::AtlasCtx;
use super::{PhaseCertKind, PhaseKind};

const MAX_EXIT_STEPS: usize = 4;
const MAX_EXIT_BRANCHES: usize = 16;
const MAX_REFINE_DEPTH: usize = 5;
const MAX_REFINE_SUBCONES: usize = 24;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExitFate {
    Halts,
    Periodic(u64),
    NeverHalt,
    Mixed,
    Unknown,
}

impl ExitFate {
    pub(super) fn combine(self, o: Self) -> Self {
        match (self, o) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Mixed, _) | (_, Self::Mixed) => Self::Mixed,
            (Self::Halts, Self::Halts) => Self::Halts,
            (Self::Halts, _) | (_, Self::Halts) => Self::Mixed,
            (Self::Periodic(a), Self::Periodic(b)) if a == b => Self::Periodic(a),
            _ => Self::NeverHalt,
        }
    }

    pub(super) fn to_phase(self) -> Option<PhaseKind> {
        match self {
            Self::Halts => Some(PhaseKind::Halts { exact_bound: None }),
            Self::Periodic(p) => Some(PhaseKind::Periodic { period: p }),
            Self::NeverHalt => Some(PhaseKind::NeverHalt),
            Self::Mixed | Self::Unknown => None,
        }
    }
}

pub(super) fn id_core_masked(k: usize, zm: u8) -> SmallVec<[LinExpr; MAX_CORE_VARS]> {
    (0..k)
        .map(|i| {
            if (zm >> i) & 1 != 0 {
                LinExpr::ZERO
            } else {
                LinExpr::unit(i)
            }
        })
        .collect()
}

pub(super) fn step_one_pass(
    ctx: &AtlasCtx<'_>,
    cone: Cone,
    core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    sinks: Vec<LinExpr>,
    max_leaves: usize,
) -> Option<Vec<PassOut>> {
    let mut out = Vec::new();
    step_symbolic_ops(
        ctx.ops,
        0,
        0,
        &ctx.core_idx,
        &ctx.sink_idx,
        cone,
        core,
        sinks,
        &mut out,
        max_leaves,
    )?;
    Some(out)
}

fn cone_open_interior(cone: &Cone) -> Cone {
    let mut c = cone.clone();
    c.pos_mask = (if c.k >= 8 { u8::MAX } else { (1u8 << c.k) - 1 }) & !c.zero_mask;
    c.ineqs.iter_mut().for_each(|(_, st)| *st = true);
    c
}

pub(super) fn cone_with_ineq(cone: &Cone, raw_e: LinExpr, strict: bool) -> Option<Cone> {
    let e = raw_e.mask_zeros(cone.zero_mask, cone.k).normalize(cone.k);
    if e.is_zero(cone.k) {
        return (!strict).then(|| cone.clone());
    }
    match cone.classify_sign(&e) {
        Sign::Pos => return Some(cone.clone()),
        Sign::Zero => return (!strict).then(|| cone.clone()),
        Sign::NonNeg if !strict => return Some(cone.clone()),
        Sign::Neg => return None,
        Sign::NonPos if strict => return None,
        _ => {}
    }
    let mut next = cone.clone();
    if strict {
        let mut single = None;
        if e.c[..cone.k]
            .iter()
            .enumerate()
            .all(|(i, &v)| v >= 0 && (v == 0 || single.replace(i).is_none()))
        {
            if let Some(pi) = single {
                if (next.zero_mask >> pi) & 1 != 0 {
                    return None;
                }
                next.pos_mask |= 1u8 << pi;
                return (next.is_feasible() != Feas::Unsat).then_some(next);
            }
        }
    }
    if next.ineqs.len() >= MAX_INEQS {
        return None;
    }
    next.ineqs.push((e, strict));
    (next.is_feasible() != Feas::Unsat).then_some(next)
}

pub(super) fn image_enters_cone_exact(src: &Cone, y_expr: &[LinExpr], dst: &Cone) -> bool {
    let k = src.k;
    (0..k).all(|i| {
        ((dst.zero_mask >> i) & 1 == 0 || matches!(src.classify_sign(&y_expr[i]), Sign::Zero))
            && ((dst.pos_mask >> i) & 1 == 0 || matches!(src.classify_sign(&y_expr[i]), Sign::Pos))
    }) && dst.ineqs.iter().all(|&(iq, st)| {
        iq.compose(y_expr, k).is_some_and(|c| {
            matches!(
                (st, src.classify_sign(&c)),
                (true, Sign::Pos) | (false, Sign::Zero | Sign::Pos | Sign::NonNeg)
            )
        })
    })
}

pub(super) fn eval_exit_cone(ctx: &AtlasCtx<'_>, exit_cone: &Cone) -> ExitFate {
    let Some(sv_c) = ctx.core_idx[ctx.stop_var] else {
        return ExitFate::NeverHalt;
    };
    let y_id = id_core_masked(exit_cone.k, exit_cone.zero_mask);
    if matches!(exit_cone.classify_sign(&y_id[sv_c]), Sign::Zero) {
        return ExitFate::Halts;
    }
    let mut frontier = vec![(
        exit_cone.clone(),
        vec![y_id],
        vec![vec![LinExpr::ZERO; ctx.sink_vars.len()]],
    )];
    let mut acc: Option<ExitFate> = None;
    for step in 0..=MAX_EXIT_STEPS {
        let mut next = Vec::new();
        for (cone, mut hist, mut shist) in frontier {
            if matches!(cone.classify_sign(&hist.last().unwrap()[sv_c]), Sign::Zero) {
                acc = Some(acc.map_or(ExitFate::Halts, |a| a.combine(ExitFate::Halts)));
                continue;
            }
            if step > 0 {
                if let Some(pk) = ctx.detect_orbit_or_halt(&cone, &mut hist, &mut shist, 0) {
                    let f = match pk {
                        PhaseKind::Halts { .. } => ExitFate::Halts,
                        PhaseKind::Periodic { period } => ExitFate::Periodic(period),
                        PhaseKind::Diverges { .. } | PhaseKind::NeverHalt => ExitFate::NeverHalt,
                        PhaseKind::Open => ExitFate::Unknown,
                    };
                    acc = Some(acc.map_or(f, |a| a.combine(f)));
                    continue;
                }
            }
            if step == MAX_EXIT_STEPS {
                return ExitFate::Unknown;
            }
            let Some(stepped) = step_one_pass(
                ctx,
                cone,
                hist.last().unwrap().clone(),
                shist.last().unwrap().clone(),
                MAX_EXIT_BRANCHES,
            ) else {
                return ExitFate::Unknown;
            };
            for o in stepped {
                if o.cone.is_feasible() == Feas::Unsat {
                    continue;
                }
                let (mut h2, mut sh2) = (hist.clone(), shist.clone());
                h2.push(o.core);
                sh2.push(o.sinks);
                next.push((o.cone, h2, sh2));
                if next.len() > MAX_EXIT_BRANCHES {
                    return ExitFate::Unknown;
                }
            }
        }
        frontier = next;
        if frontier.is_empty() {
            break;
        }
    }
    acc.unwrap_or(ExitFate::Unknown)
}

fn analyze_constant_drain(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    y_expr: &[LinExpr],
    sv_pos_prefix: bool,
) -> Option<(ExitFate, SmallVec<[LinExpr; 6]>)> {
    let (k, sv_c) = (cone.k, ctx.core_idx[ctx.stop_var]?);
    let (mut zm_y, mut pm_y) = (0u8, 0u8);
    for (i, ye) in y_expr.iter().enumerate().take(k) {
        match cone.classify_sign(ye) {
            Sign::Zero => zm_y |= 1u8 << i,
            Sign::Pos => pm_y |= 1u8 << i,
            _ => {}
        }
    }
    let y_id = id_core_masked(k, zm_y);
    let y_leaves = step_one_pass(
        ctx,
        Cone::from_masks(k, zm_y, pm_y),
        y_id.clone(),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
        16,
    )?;
    let d_leaf = y_leaves
        .iter()
        .find(|gl| image_enters_cone_exact(cone, y_expr, &gl.cone))?;
    let d_cone = &d_leaf.cone;

    let mut delta: SmallVec<[LinExpr; MAX_CORE_VARS]> = SmallVec::with_capacity(k);
    let mut any_dec = false;
    for i in 0..k {
        let di = d_leaf.core[i]
            .sub(&y_id[i], k)?
            .mask_zeros(d_cone.zero_mask, k);
        if ((d_cone.zero_mask >> i) & 1 != 0 && !di.is_zero(k))
            || !d_cone.exprs_equal(&di.compose(&d_leaf.core, k)?, &di)
        {
            return None;
        }
        any_dec |= matches!(d_cone.classify_sign(&di), Sign::Neg);
        delta.push(di);
    }
    any_dec |= d_cone.ineqs.iter().any(|&(iq, _)| {
        iq.compose(&delta, k)
            .is_some_and(|hd| matches!(d_cone.classify_sign(&hd), Sign::Neg))
    });
    if !any_dec {
        return None;
    }

    let mut l_base = Cone::from_masks(k, d_cone.zero_mask, 0);
    for (i, di) in delta.iter().enumerate().take(k) {
        if (d_cone.zero_mask >> i) & 1 == 0
            && matches!(
                d_cone.classify_sign(di),
                Sign::Zero | Sign::Pos | Sign::NonNeg
            )
            && matches!(cone.classify_sign(&y_expr[i]), Sign::Pos)
        {
            l_base.pos_mask |= 1u8 << i;
        }
    }
    for &(iq, st) in &d_cone.ineqs {
        let hd = iq.compose(&delta, k)?;
        match d_cone.classify_sign(&hd) {
            Sign::Zero | Sign::Pos | Sign::NonNeg => l_base = cone_with_ineq(&l_base, iq, st)?,
            Sign::Neg | Sign::NonPos => l_base = cone_with_ineq(&l_base, iq.sub(&hd, k)?, st)?,
            Sign::Unknown => {}
        }
    }

    let mut split_cands: SmallVec<[LinExpr; 6]> = SmallVec::new();
    let mut carry = |lf: LinExpr, lb: &mut Cone| -> Option<()> {
        let xf = lf.compose(y_expr, k)?;
        match cone.classify_sign(&xf) {
            Sign::Pos => *lb = cone_with_ineq(lb, lf, true)?,
            Sign::NonNeg => *lb = cone_with_ineq(lb, lf, false)?,
            Sign::Neg => *lb = cone_with_ineq(lb, lf.neg(k)?, true)?,
            Sign::NonPos => *lb = cone_with_ineq(lb, lf.neg(k)?, false)?,
            Sign::Zero => *lb = lb.with_eq_zero(lf)?,
            Sign::Unknown => {
                let xn = xf.mask_zeros(cone.zero_mask, k).normalize(k);
                if !xn.is_zero(k)
                    && split_cands.len() < 6
                    && !split_cands.contains(&xn)
                    && xn.neg(k).is_none_or(|n| !split_cands.contains(&n))
                {
                    split_cands.push(xn);
                }
            }
        }
        Some(())
    };
    for i in 0..k {
        if (d_cone.zero_mask >> i) & 1 != 0 {
            continue;
        }
        for j in (i + 1)..k {
            if (d_cone.zero_mask >> j) & 1 != 0 || !d_cone.exprs_equal(&delta[i], &delta[j]) {
                continue;
            }
            let diff = LinExpr::unit(i).sub(&LinExpr::unit(j), k)?;
            carry(diff, &mut l_base)?;
            if matches!(d_cone.classify_sign(&delta[i]), Sign::Neg) {
                let step_e = delta[i].neg(k)?;
                if let Some(d1) = diff.sub(&step_e, k) {
                    carry(d1, &mut l_base)?;
                }
                if let Some(d2) = diff.add(&step_e, k) {
                    carry(d2, &mut l_base)?;
                }
            }
        }
    }

    let mut exits = Vec::new();
    for (i, di) in delta.iter().enumerate().take(k) {
        if (d_cone.pos_mask >> i) & 1 != 0
            && !matches!(
                d_cone.classify_sign(di),
                Sign::Zero | Sign::Pos | Sign::NonNeg
            )
        {
            if let Some(ec) = l_base.with_eq_zero(LinExpr::unit(i)) {
                exits.push(ec);
            }
        }
    }
    for &(iq, st) in &d_cone.ineqs {
        if matches!(
            d_cone.classify_sign(&iq.compose(&delta, k)?),
            Sign::Zero | Sign::Pos | Sign::NonNeg
        ) {
            continue;
        }
        if st {
            if let Some(ec) = l_base.with_eq_zero(iq) {
                exits.push(ec);
            }
        }
        if let Some(ec) = cone_with_ineq(&l_base, iq.neg(k)?, true) {
            exits.push(ec);
        }
    }
    let mut combined = exits
        .iter()
        .map(|ec| eval_exit_cone(ctx, ec))
        .reduce(ExitFate::combine)?;
    if matches!(combined, ExitFate::Periodic(_) | ExitFate::NeverHalt) {
        let sv_pos_drain = matches!(d_cone.classify_sign(&y_id[sv_c]), Sign::Pos)
            || (matches!(cone.classify_sign(&y_expr[sv_c]), Sign::Pos)
                && matches!(
                    d_cone.classify_sign(&delta[sv_c]),
                    Sign::Zero | Sign::Pos | Sign::NonNeg
                ));
        if !sv_pos_prefix || !sv_pos_drain {
            combined = ExitFate::Unknown;
        }
    }
    Some((combined, split_cands))
}

fn try_lyapunov_sum_halt(ctx: &AtlasCtx<'_>, cone: &Cone, y_expr: &[LinExpr]) -> Option<PhaseKind> {
    let (k, sv_c) = (cone.k, ctx.core_idx[ctx.stop_var]?);
    let zm_y = (0..k).fold(0u8, |m, i| {
        if matches!(cone.classify_sign(&y_expr[i]), Sign::Zero) {
            m | (1 << i)
        } else {
            m
        }
    });
    let leaves = step_one_pass(
        ctx,
        Cone::from_masks(k, zm_y, 0),
        id_core_masked(k, zm_y),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
        16,
    )?;
    if leaves.is_empty()
        || !leaves.iter().all(|gl| {
            (0..k).all(|i| {
                (zm_y >> i) & 1 == 0 || matches!(gl.cone.classify_sign(&gl.core[i]), Sign::Zero)
            })
        })
    {
        return None;
    }
    let mut lyaps: SmallVec<[LinExpr; 4]> = SmallVec::new();
    let mut full = LinExpr::ZERO;
    for (i, slot) in full.c.iter_mut().enumerate().take(k) {
        if (zm_y >> i) & 1 == 0 {
            *slot = 1;
        }
    }
    if !full.is_zero(k) {
        lyaps.push(full);
    }
    for op in ctx.ops.iter().filter(|o| o.is_delta()) {
        if let (Some(a), Some(b)) = (
            ctx.core_idx[op.sources[0] as usize],
            ctx.core_idx[op.sources[1] as usize],
        ) {
            if ((zm_y >> a) & 1 == 0) && ((zm_y >> b) & 1 == 0) {
                let mut p = LinExpr::ZERO;
                (p.c[a], p.c[b]) = (1, 1);
                if !lyaps.contains(&p) && lyaps.len() < 4 {
                    lyaps.push(p);
                }
            }
        }
    }
    lyaps.into_iter().find_map(|lyap| {
        let mut any_dec = false;
        let ok = leaves.iter().all(|gl| {
            let Some(drop) = lyap.compose(&gl.core, k).and_then(|nl| lyap.sub(&nl, k)) else {
                return false;
            };
            if matches!(gl.cone.classify_sign(&drop), Sign::Pos) {
                any_dec = true;
                true
            } else {
                matches!(gl.cone.classify_sign(&gl.core[sv_c]), Sign::Zero)
                    || eval_exit_cone(ctx, &gl.cone) == ExitFate::Halts
            }
        });
        (ok && any_dec).then_some(PhaseKind::Halts { exact_bound: None })
    })
}

fn classify_or_propose_splits(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
) -> (Option<PhaseKind>, SmallVec<[LinExpr; 6]>) {
    let Some(sv_c) = ctx.core_idx[ctx.stop_var] else {
        return (Some(PhaseKind::NeverHalt), SmallVec::new());
    };
    let id_core = id_core_masked(cone.k, cone.zero_mask);
    if matches!(cone.classify_sign(&id_core[sv_c]), Sign::Zero) {
        return (
            Some(PhaseKind::Halts {
                exact_bound: Some(0),
            }),
            SmallVec::new(),
        );
    }
    let (mut ch, mut sh) = (
        vec![id_core],
        vec![vec![LinExpr::ZERO; ctx.sink_vars.len()]],
    );
    if let Some(pk) = ctx.detect_orbit_or_halt(cone, &mut ch, &mut sh, 4) {
        return (Some(pk), SmallVec::new());
    }
    let (mut cands, mut sv_pos) = (SmallVec::new(), true);
    for (t0, y_expr) in ch.iter().enumerate().take(4) {
        if t0 > 0 && !matches!(cone.classify_sign(&ch[t0 - 1][sv_c]), Sign::Pos) {
            sv_pos = false;
        }
        if let Some((fate, sc)) = analyze_constant_drain(ctx, cone, y_expr, sv_pos) {
            if let Some(pk) = fate.to_phase() {
                return (Some(pk), SmallVec::new());
            }
            for c in sc {
                if cands.len() < 6 && !cands.contains(&c) {
                    cands.push(c);
                }
            }
        }
        if let Some(pk) = try_lyapunov_sum_halt(ctx, cone, y_expr) {
            return (Some(pk), SmallVec::new());
        }
    }
    (None, cands)
}

fn refine_cone_rec(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    depth: usize,
    out: &mut Vec<(Cone, PhaseKind)>,
    dropped_eq: &mut bool,
) {
    if out.len() >= MAX_REFINE_SUBCONES {
        out.push((cone.clone(), PhaseKind::Open));
        return;
    }
    let (pk, split_cands) = classify_or_propose_splits(ctx, cone);
    if let Some(phase) = pk {
        out.push((cone.clone(), phase));
        return;
    }
    if depth >= MAX_REFINE_DEPTH || cone.ineqs.len() + 2 > MAX_INEQS {
        out.push((cone.clone(), PhaseKind::Open));
        return;
    }
    for cand in &split_cands {
        let Some(neg_c) = cand.neg(cone.k) else {
            continue;
        };
        if let (Some(c_gt), Some(c_lt)) = (
            cone_with_ineq(cone, *cand, true),
            cone_with_ineq(cone, neg_c, true),
        ) {
            if c_gt.is_feasible() == Feas::Sat && c_lt.is_feasible() == Feas::Sat {
                if let Some(c_eq) = cone.with_eq_zero(*cand) {
                    refine_cone_rec(ctx, &c_eq, depth + 1, out, dropped_eq);
                } else {
                    *dropped_eq = true;
                }
                refine_cone_rec(ctx, &c_gt, depth + 1, out, dropped_eq);
                refine_cone_rec(ctx, &c_lt, depth + 1, out, dropped_eq);
                return;
            }
        }
    }
    let (mut cur, mut sinks) = (
        id_core_masked(cone.k, cone.zero_mask),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
    );
    for _ in 0..4 {
        let Some(mut stepped) = step_one_pass(ctx, cone.clone(), cur.clone(), sinks.clone(), 8)
        else {
            break;
        };
        if stepped.len() == 1 {
            let o = stepped.pop().unwrap();
            (cur, sinks) = (o.core, o.sinks);
            continue;
        }
        if stepped.len() >= 2 && out.len() + stepped.len() <= MAX_REFINE_SUBCONES {
            for o in stepped {
                if o.cone.is_feasible() != Feas::Unsat {
                    refine_cone_rec(ctx, &o.cone, depth + 1, out, dropped_eq);
                }
            }
            return;
        }
        break;
    }
    out.push((cone.clone(), PhaseKind::Open));
}

fn finalize_refined(
    ctx: &AtlasCtx<'_>,
    start: &Cone,
    parent_density: &Rat,
) -> Option<Vec<(PastCone, PhaseKind, PhaseCertKind, Rat)>> {
    let (mut refined, mut dropped_eq) = (Vec::new(), false);
    refine_cone_rec(ctx, start, 0, &mut refined, &mut dropped_eq);
    if refined.is_empty() || refined.iter().all(|(_, pk)| *pk == PhaseKind::Open) {
        return None;
    }
    let first_pk = refined[0].1;
    let uniform = if dropped_eq {
        None
    } else if refined
        .iter()
        .all(|(_, pk)| matches!(pk, PhaseKind::Halts { .. }))
    {
        Some(PhaseKind::Halts { exact_bound: None })
    } else if first_pk != PhaseKind::Open && refined.iter().all(|(_, pk)| *pk == first_pk) {
        Some(first_pk)
    } else {
        None
    };
    if let Some(pk) = uniform {
        let pc = core_cone_to_past_cone(start, ctx.width, ctx.core_vars, false)?;
        return Some(vec![(
            pc,
            pk,
            PhaseCertKind::EuclideanReflect,
            parent_density.clone(),
        )]);
    }
    let (mut out, mut vol_sum) = (Vec::with_capacity(refined.len()), Rat::zero());
    for (sub_cone, pk) in refined {
        let vol = if sub_cone.zero_mask != 0 || sub_cone.has_eq {
            Rat::zero()
        } else {
            let hs: Vec<LinearHalfspace> = sub_cone
                .ineqs
                .iter()
                .map(|(e, _)| LinearHalfspace {
                    coeffs: e.c[..sub_cone.k].to_vec(),
                    rhs: 0,
                })
                .collect();
            polytope_volume_and_witness_decomp(start.k, &hs, false)?.0
        };
        vol_sum = vol_sum.add(&vol);
        let pc = core_cone_to_past_cone(&sub_cone, ctx.width, ctx.core_vars, false)?;
        let ck = if pk == PhaseKind::Open {
            PhaseCertKind::Open
        } else {
            PhaseCertKind::EuclideanReflect
        };
        out.push((pc, pk, ck, vol));
    }
    (vol_sum == *parent_density).then_some(out)
}

/// Refine an open `ConePhaseLeaf` into verified Euclidean/monotone-drain subregions whose
/// exact Ehrhart densities sum to `leaf.density`. Returns `None` if no progress is made.
pub(super) fn refine_open_leaf_euclid(
    ctx: &AtlasCtx<'_>,
    leaf: &ConePhaseLeaf,
) -> Option<Vec<(PastCone, PhaseKind, PhaseCertKind, Rat)>> {
    let mut start = leaf.core_cone.as_ref()?.clone();
    if let Some(sv_c) = ctx.core_idx[ctx.stop_var] {
        if (start.zero_mask >> sv_c) & 1 == 0 {
            start.pos_mask |= 1u8 << sv_c;
        }
    }
    let res = finalize_refined(ctx, &start, &leaf.density);
    if res
        .as_ref()
        .is_some_and(|v| v.iter().all(|(_, pk, _, _)| *pk != PhaseKind::Open))
    {
        return res;
    }
    if start.zero_mask == 0 && !leaf.density.is_zero() {
        if let Some(int_res) = finalize_refined(ctx, &cone_open_interior(&start), &leaf.density) {
            let open_of = |v: &[(PastCone, PhaseKind, PhaseCertKind, Rat)]| {
                v.iter()
                    .filter(|(_, pk, _, _)| *pk == PhaseKind::Open)
                    .fold(Rat::zero(), |a, (_, _, _, d)| a.add(d))
            };
            let orig_open = res
                .as_ref()
                .map_or_else(|| leaf.density.clone(), |v| open_of(v));
            if orig_open.sub(&open_of(&int_res)).is_pos() {
                return Some(int_res);
            }
        }
    }
    res
}

#[cfg(test)]
#[path = "phase_atlas_euclid_tests.rs"]
mod tests;
