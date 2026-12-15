//! Sound Euclidean subtraction, monotone drain (period-1/2), and univariate/weighted/active-sum
//! Lyapunov classification for `PhaseAtlas`. Zero floats, 100% pointwise sound, `wasm32`-clean.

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

    fn from_phase(pk: PhaseKind) -> Self {
        match pk {
            PhaseKind::Halts { .. } => Self::Halts,
            PhaseKind::Periodic { period } => Self::Periodic(period),
            PhaseKind::Diverges { .. } | PhaseKind::NeverHalt => Self::NeverHalt,
            PhaseKind::Open => Self::Unknown,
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

#[derive(Clone, Copy)]
enum LyapVerdict {
    Halts,
    Guard(LinExpr),
    None,
}

fn is_nonneg(s: Sign) -> bool {
    matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg)
}

fn combine_fate(acc: &mut Option<ExitFate>, f: ExitFate) -> bool {
    *acc = Some(acc.map_or(f, |a| a.combine(f)));
    matches!(*acc, Some(ExitFate::Unknown | ExitFate::Mixed))
}

pub(super) fn id_core_masked(k: usize, zm: u8) -> SmallVec<[LinExpr; MAX_CORE_VARS]> {
    (0..k)
        .map(|i| [LinExpr::unit(i), LinExpr::ZERO][((zm >> i) & 1) as usize])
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
    c.pos_mask = if c.k >= 8 { u8::MAX } else { (1u8 << c.k) - 1 } & !c.zero_mask;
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
    let mut single = None;
    if strict
        && e.c[..cone.k]
            .iter()
            .enumerate()
            .all(|(i, &v)| v >= 0 && (v == 0 || single.replace(i).is_none()))
    {
        if let Some(pi) = single {
            next.pos_mask |= 1u8 << pi;
            return ((next.zero_mask >> pi) & 1 == 0 && next.is_feasible() != Feas::Unsat)
                .then_some(next);
        }
    }
    if let Some(pos) = next.ineqs.iter().position(|&(u, _)| u == e) {
        if next.ineqs[pos].1 || !strict {
            return Some(cone.clone());
        }
        next.ineqs[pos].1 = true;
    } else if next.ineqs.len() < MAX_INEQS {
        next.ineqs.push((e, strict));
    } else {
        return None;
    }
    (next.is_feasible() != Feas::Unsat).then_some(next)
}

pub(super) fn image_enters_cone_exact(src: &Cone, y_expr: &[LinExpr], dst: &Cone) -> bool {
    let k = src.k;
    (0..k).all(|i| {
        ((dst.zero_mask >> i) & 1 == 0 || matches!(src.classify_sign(&y_expr[i]), Sign::Zero))
            && ((dst.pos_mask >> i) & 1 == 0 || matches!(src.classify_sign(&y_expr[i]), Sign::Pos))
    }) && dst.ineqs.iter().all(|&(iq, st)| {
        iq.compose(y_expr, k).is_some_and(|c| {
            matches!(src.classify_sign(&c), Sign::Pos) || (!st && is_nonneg(src.classify_sign(&c)))
        })
    })
}

fn image_masks(cone: &Cone, y_expr: &[LinExpr]) -> (u8, u8) {
    let (mut zm, mut pm) = (0u8, 0u8);
    for (i, ye) in y_expr.iter().enumerate().take(cone.k) {
        match cone.classify_sign(ye) {
            Sign::Zero => zm |= 1u8 << i,
            Sign::Pos => pm |= 1u8 << i,
            _ => {}
        }
    }
    (zm, pm)
}

pub(super) fn find_entry_leaf(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    y_expr: &[LinExpr],
) -> Option<(SmallVec<[LinExpr; MAX_CORE_VARS]>, PassOut)> {
    let (zm_y, pm_y) = image_masks(cone, y_expr);
    let y_id = id_core_masked(cone.k, zm_y);
    let leaves = step_one_pass(
        ctx,
        Cone::from_masks(cone.k, zm_y, pm_y),
        y_id.clone(),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
        16,
    )?;
    let leaf = leaves
        .into_iter()
        .find(|gl| image_enters_cone_exact(cone, y_expr, &gl.cone))?;
    Some((y_id, leaf))
}

fn is_self_invariant_never_halt(ctx: &AtlasCtx<'_>, cone: &Cone, y_expr: &[LinExpr]) -> bool {
    let Some(sv_c) = ctx.core_idx[ctx.stop_var] else {
        return true;
    };
    matches!(cone.classify_sign(&y_expr[sv_c]), Sign::Pos)
        && find_entry_leaf(ctx, cone, y_expr).is_some_and(|(_, d1)| {
            matches!(d1.cone.classify_sign(&LinExpr::unit(sv_c)), Sign::Pos)
                && image_enters_cone_exact(&d1.cone, &d1.core, &d1.cone)
        })
}

pub(super) fn eval_exit_cone(ctx: &AtlasCtx<'_>, exit_cone: &Cone) -> ExitFate {
    eval_exit_cone_rec(ctx, exit_cone, 0, MAX_EXIT_STEPS)
}

fn eval_exit_cone_rec(ctx: &AtlasCtx<'_>, ec: &Cone, depth: usize, max_steps: usize) -> ExitFate {
    let Some(sv_c) = ctx.core_idx[ctx.stop_var] else {
        return ExitFate::NeverHalt;
    };
    let y_id = id_core_masked(ec.k, ec.zero_mask);
    if matches!(ec.classify_sign(&y_id[sv_c]), Sign::Zero) {
        return ExitFate::Halts;
    }
    let mut frontier = vec![(
        ec.clone(),
        vec![y_id],
        vec![vec![LinExpr::ZERO; ctx.sink_vars.len()]],
    )];
    let mut acc: Option<ExitFate> = None;
    for step in 0..=max_steps {
        let mut next = Vec::new();
        for (cone, mut hist, mut shist) in frontier {
            let resolved = if matches!(cone.classify_sign(&hist.last().unwrap()[sv_c]), Sign::Zero)
            {
                Some(ExitFate::Halts)
            } else if step > 0 {
                if let Some(pk) = ctx.detect_orbit_or_halt(&cone, &mut hist, &mut shist, 0) {
                    Some(ExitFate::from_phase(pk))
                } else {
                    let sv_ok = hist
                        .iter()
                        .all(|s| matches!(cone.classify_sign(&s[sv_c]), Sign::Pos));
                    let ly = hist.last().unwrap();
                    if (step >= 2 || cone.zero_mask != 0)
                        && sv_ok
                        && is_self_invariant_never_halt(ctx, &cone, ly)
                    {
                        Some(ExitFate::NeverHalt)
                    } else if step == max_steps {
                        let f = (depth == 0 && ctx.ops.len() >= 3)
                            .then(|| {
                                let zm = image_masks(&cone, ly).0;
                                if matches!(
                                    compute_lyap_verdict(ctx, cone.k, sv_c, zm, 1),
                                    LyapVerdict::Halts
                                ) {
                                    Some(ExitFate::Halts)
                                } else {
                                    analyze_constant_drain_rec(ctx, &cone, ly, sv_ok, 1, false)
                                        .map(|(f, _)| f)
                                        .filter(|&f| f != ExitFate::Unknown)
                                }
                            })
                            .flatten();
                        Some(f.unwrap_or(ExitFate::Unknown))
                    } else {
                        None
                    }
                }
            } else {
                None
            };
            if let Some(f) = resolved {
                if combine_fate(&mut acc, f) {
                    return acc.unwrap();
                }
                continue;
            }
            let (hc, shc) = (hist.last().unwrap().clone(), shist.last().unwrap().clone());
            let Some(stepped) = step_one_pass(ctx, cone, hc, shc, MAX_EXIT_BRANCHES) else {
                return ExitFate::Unknown;
            };
            for o in stepped
                .into_iter()
                .filter(|o| o.cone.is_feasible() != Feas::Unsat)
            {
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

#[allow(clippy::too_many_arguments)]
fn verify_drain_leaf(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    y_expr: &[LinExpr],
    y_id: &[LinExpr],
    d_leaf: &PassOut,
    sv_ok: bool,
    depth: usize,
) -> Option<(ExitFate, SmallVec<[LinExpr; 6]>)> {
    let (k, sv_c, d_cone) = (cone.k, ctx.core_idx[ctx.stop_var]?, &d_leaf.cone);
    let (mut delta, mut any_dec) = (
        SmallVec::<[LinExpr; MAX_CORE_VARS]>::with_capacity(k),
        false,
    );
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
            && is_nonneg(d_cone.classify_sign(di))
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
        for j in (i + 1)..k {
            if ((d_cone.zero_mask >> i) | (d_cone.zero_mask >> j)) & 1 != 0
                || !d_cone.exprs_equal(&delta[i], &delta[j])
            {
                continue;
            }
            let diff = LinExpr::unit(i).sub(&LinExpr::unit(j), k)?;
            carry(diff, &mut l_base)?;
            if matches!(d_cone.classify_sign(&delta[i]), Sign::Neg) {
                let se = delta[i].neg(k)?;
                for d in [diff.sub(&se, k), diff.add(&se, k)].into_iter().flatten() {
                    carry(d, &mut l_base)?;
                }
            }
        }
    }
    let mut exits = Vec::new();
    for (i, di) in delta.iter().enumerate().take(k) {
        if (d_cone.pos_mask >> i) & 1 != 0 && !is_nonneg(d_cone.classify_sign(di)) {
            exits.extend(l_base.with_eq_zero(LinExpr::unit(i)));
        }
    }
    for &(iq, st) in &d_cone.ineqs {
        if !is_nonneg(d_cone.classify_sign(&iq.compose(&delta, k)?)) {
            exits.extend(st.then(|| l_base.with_eq_zero(iq)).flatten());
            exits.extend(cone_with_ineq(&l_base, iq.neg(k)?, true));
        }
    }
    let mut combined = None;
    for ec in &exits {
        if combine_fate(
            &mut combined,
            eval_exit_cone_rec(ctx, ec, depth, MAX_EXIT_STEPS),
        ) {
            break;
        }
    }
    let mut combined = combined?;
    if matches!(combined, ExitFate::Periodic(_) | ExitFate::NeverHalt)
        && (!sv_ok
            || (!matches!(d_cone.classify_sign(&y_id[sv_c]), Sign::Pos)
                && !(matches!(cone.classify_sign(&y_expr[sv_c]), Sign::Pos)
                    && is_nonneg(d_cone.classify_sign(&delta[sv_c])))))
    {
        combined = ExitFate::Unknown;
    }
    Some((combined, split_cands))
}

fn analyze_constant_drain_rec(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    y_expr: &[LinExpr],
    sv_pos_prefix: bool,
    depth: usize,
    allow_p2: bool,
) -> Option<(ExitFate, SmallVec<[LinExpr; 6]>)> {
    let sv_c = ctx.core_idx[ctx.stop_var]?;
    let (y_id, d1) = find_entry_leaf(ctx, cone, y_expr)?;
    if let Some(res) = verify_drain_leaf(ctx, cone, y_expr, &y_id, &d1, sv_pos_prefix, depth) {
        return Some(res);
    }
    if !allow_p2 || depth > 0 {
        return None;
    }
    let y2 = step_one_pass(ctx, d1.cone, d1.core.clone(), d1.sinks, 12)?;
    let d2 = y2
        .iter()
        .find(|gl| image_enters_cone_exact(cone, y_expr, &gl.cone))?;
    let mid_ok = sv_pos_prefix && matches!(d2.cone.classify_sign(&d1.core[sv_c]), Sign::Pos);
    verify_drain_leaf(ctx, cone, y_expr, &y_id, d2, mid_ok, depth)
}

fn check_lyap(
    ctx: &AtlasCtx<'_>,
    inv: Option<&Cone>,
    leaves: &[PassOut],
    y_id: &[LinExpr],
    lyap: LinExpr,
    (sv_c, zm_y, depth): (usize, u8, usize),
) -> (bool, Option<LinExpr>) {
    let k = leaves[0].cone.k;
    let zvars = |c: &Cone| -> Option<LinExpr> {
        let mut ze = LinExpr::ZERO;
        for (i, slot) in ze.c.iter_mut().enumerate().take(k) {
            if i != sv_c
                && (zm_y >> i) & 1 == 0
                && matches!(c.classify_sign(&LinExpr::unit(i)), Sign::Zero)
            {
                *slot = 1;
            }
        }
        (!ze.is_zero(k)).then_some(ze)
    };
    let halts = |c: &Cone, core: &[LinExpr]| -> bool {
        matches!(c.classify_sign(&core[sv_c]), Sign::Zero)
            || (!(c.states_equal_masked(core, y_id, 0)
                && matches!(c.classify_sign(&y_id[sv_c]), Sign::Pos))
                && eval_exit_cone_rec(ctx, c, depth + 1, 2) == ExitFate::Halts)
    };
    for gl in leaves {
        if matches!(gl.cone.classify_sign(&gl.core[sv_c]), Sign::Zero) {
            continue;
        }
        let Some(drop) = lyap.compose(&gl.core, k).and_then(|nl| lyap.sub(&nl, k)) else {
            return (false, None);
        };
        let stays = |sub: &Cone| inv.is_none_or(|ic| image_enters_cone_exact(sub, &gl.core, ic));
        match gl.cone.classify_sign(&drop) {
            Sign::Pos if stays(&gl.cone) => {}
            Sign::NonNeg => {
                if let Some(gz) = gl.cone.with_eq_zero(drop).filter(|g| !halts(g, &gl.core)) {
                    return (false, inv.is_none().then(|| zvars(&gz)).flatten());
                }
                if cone_with_ineq(&gl.cone, drop, true).is_some_and(|gp| !stays(&gp)) {
                    return (false, None);
                }
            }
            Sign::Zero if !halts(&gl.cone, &gl.core) => {
                return (false, inv.is_none().then(|| zvars(&gl.cone)).flatten());
            }
            Sign::Zero => {}
            _ if !halts(&gl.cone, &gl.core) => return (false, None),
            _ => {}
        }
    }
    (true, None)
}

fn compute_lyap_verdict(
    ctx: &AtlasCtx<'_>,
    k: usize,
    sv_c: usize,
    zm_y: u8,
    depth: usize,
) -> LyapVerdict {
    let (base, y_id, zs) = (
        Cone::from_masks(k, zm_y, 0),
        id_core_masked(k, zm_y),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
    );
    let Some(leaves) = step_one_pass(ctx, base.clone(), y_id.clone(), zs.clone(), 32) else {
        return LyapVerdict::None;
    };
    if leaves.is_empty()
        || !leaves.iter().all(|gl| {
            (0..k).all(|i| {
                (zm_y >> i) & 1 == 0 || matches!(gl.cone.classify_sign(&gl.core[i]), Sign::Zero)
            })
        })
    {
        return LyapVerdict::None;
    }
    let written = ctx
        .ops
        .iter()
        .flat_map(|o| o.target_slice())
        .fold(0u8, |m, &t| {
            ctx.core_idx[t as usize].map_or(m, |ct| m | (1u8 << ct))
        });
    let (mut lyaps, mut unw, mut full) = (
        SmallVec::<[LinExpr; 12]>::new(),
        LinExpr::ZERO,
        LinExpr::ZERO,
    );
    let mut push_l = |e: LinExpr| {
        if !e.is_zero(k) && lyaps.len() < 12 && !lyaps.contains(&e) {
            lyaps.push(e);
        }
    };
    for u in (0..k).filter(|&u| (zm_y >> u) & 1 == 0) {
        full.c[u] = 1;
        if (written >> u) & 1 == 0 {
            push_l(LinExpr::unit(u));
            unw.c[u] = 1;
        }
    }
    push_l(unw);
    push_l(full);
    for op in ctx.ops {
        if !op.is_delta() && op.nsrc == 1 && op.ntarget == 1 {
            if let Some(sc) = ctx.core_idx[op.sources[0] as usize].filter(|&s| (zm_y >> s) & 1 == 0)
            {
                let mut w = LinExpr::ZERO;
                for i in (0..k).filter(|&i| (zm_y >> i) & 1 == 0) {
                    w.c[i] = 2 + i64::from(i == sc);
                }
                push_l(w);
            }
        } else if op.is_delta() {
            if let (Some(a), Some(b)) = (
                ctx.core_idx[op.sources[0] as usize],
                ctx.core_idx[op.sources[1] as usize],
            ) {
                if ((zm_y >> a) | (zm_y >> b)) & 1 == 0 {
                    let mut p = LinExpr::unit(a);
                    p.c[b] = 1;
                    push_l(p);
                }
            }
        }
    }
    let (mut guard, meta) = (None, (sv_c, zm_y, depth));
    for lyap in lyaps {
        let (ok, bad_ze) = check_lyap(ctx, None, &leaves, &y_id, lyap, meta);
        if ok {
            return LyapVerdict::Halts;
        }
        if let Some((z, inv2)) = bad_ze
            .filter(|_| depth == 0 && guard.is_none())
            .and_then(|z| cone_with_ineq(&base, z, true).map(|c| (z, c)))
        {
            let ok2 =
                step_one_pass(ctx, inv2.clone(), y_id.clone(), zs.clone(), 32).is_some_and(|l2| {
                    !l2.is_empty() && check_lyap(ctx, Some(&inv2), &l2, &y_id, lyap, meta).0
                });
            if ok2 {
                guard = Some(z);
            }
        }
    }
    guard.map_or(LyapVerdict::None, LyapVerdict::Guard)
}

fn classify_or_propose_splits(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    cache_zm0: &mut Option<LyapVerdict>,
) -> (Option<PhaseKind>, SmallVec<[LinExpr; 6]>) {
    let done = |p: PhaseKind| (Some(p), SmallVec::new());
    let Some(sv_c) = ctx.core_idx[ctx.stop_var] else {
        return done(PhaseKind::NeverHalt);
    };
    let id_core = id_core_masked(cone.k, cone.zero_mask);
    if matches!(cone.classify_sign(&id_core[sv_c]), Sign::Zero) {
        return done(PhaseKind::Halts {
            exact_bound: Some(0),
        });
    }
    let (mut ch, mut sh) = (
        vec![id_core],
        vec![vec![LinExpr::ZERO; ctx.sink_vars.len()]],
    );
    if let Some(pk) = ctx.detect_orbit_or_halt(cone, &mut ch, &mut sh, 4) {
        return done(pk);
    }
    if ch.len() == 1 && cone.zero_mask != 0 {
        for _ in 0..2 {
            let (hc, hs) = (ch.last().unwrap().clone(), sh.last().unwrap().clone());
            let Some(mut st) = step_one_pass(ctx, cone.clone(), hc, hs, 2).filter(|s| s.len() == 1)
            else {
                break;
            };
            let o = st.pop().unwrap();
            ch.push(o.core);
            sh.push(o.sinks);
        }
    }
    let (mut cands, mut sv_pos) = (SmallVec::new(), true);
    for (t0, y_expr) in ch.iter().enumerate().take(4) {
        if t0 > 0 && !matches!(cone.classify_sign(&ch[t0 - 1][sv_c]), Sign::Pos) {
            sv_pos = false;
        }
        let zm_y = image_masks(cone, y_expr).0;
        let lv = if zm_y == 0 {
            *cache_zm0.get_or_insert_with(|| compute_lyap_verdict(ctx, cone.k, sv_c, 0, 0))
        } else {
            compute_lyap_verdict(ctx, cone.k, sv_c, zm_y, 0)
        };
        match lv {
            LyapVerdict::Halts => return done(PhaseKind::Halts { exact_bound: None }),
            LyapVerdict::Guard(ze) => {
                if let Some(ze_x) = ze.compose(y_expr, cone.k) {
                    match cone.classify_sign(&ze_x) {
                        Sign::Pos => return done(PhaseKind::Halts { exact_bound: None }),
                        Sign::NonNeg => {
                            let xn = ze_x.mask_zeros(cone.zero_mask, cone.k).normalize(cone.k);
                            if !xn.is_zero(cone.k) && cands.len() < 6 && !cands.contains(&xn) {
                                cands.push(xn);
                            }
                        }
                        _ => {}
                    }
                }
            }
            LyapVerdict::None => {}
        }
        if sv_pos && t0 <= 2 && is_self_invariant_never_halt(ctx, cone, y_expr) {
            return done(PhaseKind::NeverHalt);
        }
        if let Some((fate, sc)) = analyze_constant_drain_rec(ctx, cone, y_expr, sv_pos, 0, t0 == 0)
        {
            if let Some(pk) = fate.to_phase() {
                return done(pk);
            }
            if !sc.is_empty() {
                for c in sc {
                    if cands.len() < 6 && !cands.contains(&c) {
                        cands.push(c);
                    }
                }
                break;
            }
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
    cache_zm0: &mut Option<LyapVerdict>,
) {
    if out.len() >= MAX_REFINE_SUBCONES {
        return out.push((cone.clone(), PhaseKind::Open));
    }
    let (pk, split_cands) = classify_or_propose_splits(ctx, cone, cache_zm0);
    if let Some(phase) = pk {
        return out.push((cone.clone(), phase));
    }
    if depth >= MAX_REFINE_DEPTH || cone.ineqs.len() + 2 > MAX_INEQS {
        return out.push((cone.clone(), PhaseKind::Open));
    }
    for cand in &split_cands {
        let Some(c_gt) = cone_with_ineq(cone, *cand, true).filter(|c| c.is_feasible() == Feas::Sat)
        else {
            continue;
        };
        if matches!(cone.classify_sign(cand), Sign::NonNeg) {
            if let Some(c_eq) = cone
                .with_eq_zero(*cand)
                .filter(|c| c.is_feasible() == Feas::Sat)
            {
                refine_cone_rec(ctx, &c_eq, depth + 1, out, dropped_eq, cache_zm0);
                return refine_cone_rec(ctx, &c_gt, depth + 1, out, dropped_eq, cache_zm0);
            }
        }
        if let Some(c_lt) = cand
            .neg(cone.k)
            .and_then(|nc| cone_with_ineq(cone, nc, true))
            .filter(|c| c.is_feasible() == Feas::Sat)
        {
            if let Some(c_eq) = cone.with_eq_zero(*cand) {
                refine_cone_rec(ctx, &c_eq, depth + 1, out, dropped_eq, cache_zm0);
            } else {
                *dropped_eq = true;
            }
            refine_cone_rec(ctx, &c_gt, depth + 1, out, dropped_eq, cache_zm0);
            return refine_cone_rec(ctx, &c_lt, depth + 1, out, dropped_eq, cache_zm0);
        }
    }
    let (mut cur, mut sinks) = (
        id_core_masked(cone.k, cone.zero_mask),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
    );
    for _ in 0..4 {
        let Some(mut st) = step_one_pass(ctx, cone.clone(), cur, sinks, 8) else {
            break;
        };
        if st.len() == 1 {
            let o = st.pop().unwrap();
            (cur, sinks) = (o.core, o.sinks);
            continue;
        }
        if st.len() >= 2 && out.len() + st.len() <= MAX_REFINE_SUBCONES {
            for o in st
                .into_iter()
                .filter(|o| o.cone.is_feasible() != Feas::Unsat)
            {
                refine_cone_rec(ctx, &o.cone, depth + 1, out, dropped_eq, cache_zm0);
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
    let (mut refined, mut dropped_eq, mut cache_zm0) = (Vec::new(), false, None);
    refine_cone_rec(ctx, start, 0, &mut refined, &mut dropped_eq, &mut cache_zm0);
    if refined.is_empty() || refined.iter().all(|(_, pk)| *pk == PhaseKind::Open) {
        return None;
    }
    let first_pk = refined[0].1;
    let uniform = (!dropped_eq)
        .then(|| {
            if refined
                .iter()
                .all(|(_, p)| matches!(p, PhaseKind::Halts { .. }))
            {
                Some(PhaseKind::Halts { exact_bound: None })
            } else if first_pk != PhaseKind::Open && refined.iter().all(|(_, p)| *p == first_pk) {
                Some(first_pk)
            } else {
                None
            }
        })
        .flatten();
    if let Some(pk) = uniform {
        let pc = core_cone_to_past_cone(start, ctx.width, ctx.core_vars, false)?;
        let e = (
            pc,
            pk,
            PhaseCertKind::EuclideanReflect,
            parent_density.clone(),
        );
        return Some(vec![e]);
    }
    let (mut out, mut vol_sum) = (Vec::with_capacity(refined.len()), Rat::zero());
    for (sc, pk) in refined {
        let vol = if sc.zero_mask != 0 || sc.has_eq {
            Rat::zero()
        } else {
            let hs = sc
                .ineqs
                .iter()
                .map(|(e, _)| LinearHalfspace {
                    coeffs: e.c[..sc.k].to_vec(),
                    rhs: 0,
                })
                .collect::<Vec<_>>();
            polytope_volume_and_witness_decomp(start.k, &hs, false)?.0
        };
        vol_sum = vol_sum.add(&vol);
        let pc = core_cone_to_past_cone(&sc, ctx.width, ctx.core_vars, false)?;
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
    if let Some(sv_c) = ctx.core_idx[ctx.stop_var].filter(|&s| (start.zero_mask >> s) & 1 == 0) {
        start.pos_mask |= 1u8 << sv_c;
    }
    let open_of = |v: &[(PastCone, PhaseKind, PhaseCertKind, Rat)]| {
        v.iter()
            .filter(|(_, pk, _, _)| *pk == PhaseKind::Open)
            .fold(Rat::zero(), |a, (_, _, _, d)| a.add(d))
    };
    let res = finalize_refined(ctx, &start, &leaf.density);
    let orig_open = res
        .as_ref()
        .map_or_else(|| leaf.density.clone(), |v| open_of(v));
    if orig_open.is_pos() && start.zero_mask == 0 {
        if let Some(int_res) = finalize_refined(ctx, &cone_open_interior(&start), &leaf.density) {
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
