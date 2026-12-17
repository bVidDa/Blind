//! Native `L1` (`depth == 1`) `PhaseAtlas` builder (Wave 4 / v2.6.0).
//!
//! Reuses [`crate::l0::PhaseAtlas`] so JSON, dispatch, and WASM schemas are 100% unified.
//! Combines two exact, zero-float, `wasm32`-clean routes:
//! 1. **Route 1 (`reduce_l1_to_l0` exact 1-pass):** `DeadCallElim`, `IdempotentPreGuard`, and
//!    `IdempotentGuardRelay` (projected onto the invariant relay hyperplane `r == 0`).
//! 2. **Route 2 (Single-`CallNode` L1 Stabilization Theorem):** Whenever `region.items` is a single
//!    `CallNode(timer, guard, counter, body)` with no outer `FlatBlock`, outer pass 2 is ALWAYS the
//!    identity (`P^2(x) = P(x)` for all `x ∈ N^W`), yielding exact cones for `Halts(0)`,
//!    `Halts(1)`, and `Periodic(1)` (leaving genuinely ambiguous sub-cones `Open`).

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_cone::mixed::MixedSign;
use blind_ir::past::{
    compute_backward_basin, cone_subsumes, PastCone, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS,
};
use blind_ir::{CompactOp, RegionIr};
use smallvec::SmallVec;

use crate::hierarchy::hier_slice::compute_hier_sink_slice;
use crate::hierarchy::l1_reduce::{reduce_l1_to_l0, L1ReduceRegime, L1Reduction};
use crate::l0::ehrhart::{polytope_unit_cube_volume_exact, LinearHalfspace, Rat};
use crate::l0::past_basin::{
    past_cone_to_spec, BackwardBasinCert, BackwardBasinConeSpec, BACKWARD_BASIN_MAX_CONES,
    BACKWARD_BASIN_MAX_DEPTH,
};
use crate::l0::phase_atlas::{
    build_phase_atlas, past_cones_disjoint, PhaseAtlas, PhaseCertKind, PhaseKind, PhaseRegion,
};
use crate::l0::phase_atlas_arith::ArithFilter;
use crate::proof_cert::valid_proof_ops;

mod l1h1_d0_atlas;
mod route2;
use l1h1_d0_atlas::try_build_l1h1_d0_atlas;
use route2::try_build_route2_single_call;

pub(super) const MAX_SYM_BRANCHES: usize = 64;
pub(super) const HALTS_1: PhaseKind = PhaseKind::Halts {
    exact_bound: Some(1),
};
pub(super) const PERIODIC_1: PhaseKind = PhaseKind::Periodic { period: 1 };

#[inline]
pub(super) fn rat_from_pair(n: &Nat, d: &Nat) -> Rat {
    Rat::from_parts(SignedInt::from_nat(n), d.clone())
}

#[inline]
fn rat_to_pair(r: &Rat) -> (Nat, Nat) {
    let n = if r.num.is_negative() {
        r.num.neg_ref().to_nat().unwrap_or(Nat::ZERO)
    } else {
        r.num.to_nat().unwrap_or(Nat::ZERO)
    };
    (n, r.den.clone())
}

#[inline]
fn open_density_le(a: &(Nat, Nat), b: &(Nat, Nat)) -> bool {
    a.0.mul_ref(&b.1) <= b.0.mul_ref(&a.1)
}

pub(super) fn past_cone_density(cone: &PastCone) -> Option<Rat> {
    if !cone.is_feasible() || cone.zero_mask != 0 {
        return Some(Rat::zero());
    }
    if cone.ineqs.is_empty() {
        return Some(Rat::one());
    }
    let hs: Vec<LinearHalfspace> = cone
        .ineqs
        .iter()
        .map(|(e, _)| LinearHalfspace {
            coeffs: e.c[..cone.k].to_vec(),
            rhs: 0,
        })
        .collect();
    polytope_unit_cube_volume_exact(cone.k, &hs)
}

pub(super) fn push_region_filtered(
    out: &mut Vec<PhaseRegion>,
    cone: PastCone,
    phase: PhaseKind,
    density: &Rat,
    cert_kind: PhaseCertKind,
    arith_filter: Option<ArithFilter>,
) {
    let (density_num, density_den) = rat_to_pair(density);
    out.push(PhaseRegion {
        cone,
        phase,
        density_num,
        density_den,
        cert_kind,
        arith_filter,
    });
}

pub(super) fn push_region(
    out: &mut Vec<PhaseRegion>,
    cone: PastCone,
    phase: PhaseKind,
    density: &Rat,
    cert_kind: PhaseCertKind,
) {
    push_region_filtered(out, cone, phase, density, cert_kind, None);
}

pub(super) fn assemble_atlas(
    width: usize,
    stop_var: usize,
    regions: Vec<PhaseRegion>,
    backward_basin: Option<BackwardBasinCert>,
) -> PhaseAtlas {
    let (mut hd, mut cd, mut dd, mut nd, mut od, mut cov) = (
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    );
    for reg in &regions {
        let d = rat_from_pair(&reg.density_num, &reg.density_den);
        cov = cov.add(&d);
        match reg.phase {
            PhaseKind::Halts { .. } => hd = hd.add(&d),
            PhaseKind::Periodic { .. } => cd = cd.add(&d),
            PhaseKind::Diverges { .. } => dd = dd.add(&d),
            PhaseKind::NeverHalt => nd = nd.add(&d),
            PhaseKind::Open => od = od.add(&d),
        }
    }
    let rem = Rat::one().sub(&cov);
    if rem.is_pos() {
        od = od.add(&rem);
    }
    PhaseAtlas {
        width,
        stop_var,
        regions,
        backward_basin,
        halt_density: rat_to_pair(&hd),
        cycle_density: rat_to_pair(&cd),
        div_density: rat_to_pair(&dd),
        never_density: rat_to_pair(&nd),
        open_density: rat_to_pair(&od),
    }
}

// ---- Coordinate projection helpers ----

fn project_cone_from_flat(
    cone: &PastCone,
    orig_w: usize,
    orig_to_flat: &[usize],
    drop_zero_var: Option<usize>,
) -> Option<PastCone> {
    if orig_w == 0 || orig_w > MAX_PAST_VARS || orig_to_flat.len() != orig_w {
        return None;
    }
    if let Some(df) = drop_zero_var {
        if df >= cone.k || ((cone.pos_mask >> df) & 1) != 0 {
            return None;
        }
    }
    let (mut zm, mut pm) = (0u16, 0u16);
    for (ov, &fv) in orig_to_flat.iter().enumerate() {
        if fv >= cone.k || drop_zero_var == Some(fv) {
            return None;
        }
        if (cone.zero_mask >> fv) & 1 != 0 {
            zm |= 1u16 << ov;
        }
        if (cone.pos_mask >> fv) & 1 != 0 {
            pm |= 1u16 << ov;
        }
    }
    if (zm & pm) != 0 {
        return None;
    }
    if drop_zero_var.is_none() {
        let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
        for &(e, strict) in &cone.ineqs {
            let mut c = [0i64; MAX_PAST_VARS];
            for (ov, &fv) in orig_to_flat.iter().enumerate() {
                c[ov] = e.c[fv];
            }
            ineqs.push((PastExpr { c }.normalize(orig_w), strict));
        }
        return Some(PastCone {
            k: orig_w,
            zero_mask: zm,
            pos_mask: pm,
            ineqs,
        });
    }
    let mut cur = PastCone {
        k: orig_w,
        zero_mask: zm,
        pos_mask: pm,
        ineqs: SmallVec::new(),
    };
    for &(e, strict) in &cone.ineqs {
        let mut c = [0i64; MAX_PAST_VARS];
        for (ov, &fv) in orig_to_flat.iter().enumerate() {
            c[ov] = e.c[fv];
        }
        cur = cur.with_ineq(PastExpr { c }, strict).ok()??;
    }
    cur.is_feasible().then_some(cur)
}

fn remap_basin_from_flat(
    bb: &BackwardBasinCert,
    orig_w: usize,
    stop_var: usize,
    orig_to_flat: &[usize],
) -> Option<BackwardBasinCert> {
    let mut cones = Vec::with_capacity(bb.cones.len());
    for spec in &bb.cones {
        let (mut zm, mut pm) = (0u16, 0u16);
        for (ov, &fv) in orig_to_flat.iter().enumerate() {
            if fv >= bb.width {
                return None;
            }
            if (spec.zero_mask >> fv) & 1 != 0 {
                zm |= 1u16 << ov;
            }
            if (spec.pos_mask >> fv) & 1 != 0 {
                pm |= 1u16 << ov;
            }
        }
        let mut ineqs = Vec::with_capacity(spec.ineqs.len());
        for (coeffs, strict) in &spec.ineqs {
            if coeffs.len() != bb.width {
                return None;
            }
            ineqs.push((orig_to_flat.iter().map(|&fv| coeffs[fv]).collect(), *strict));
        }
        cones.push(BackwardBasinConeSpec {
            zero_mask: zm,
            pos_mask: pm,
            ineqs,
        });
    }
    Some(BackwardBasinCert {
        stop_var,
        width: orig_w,
        layers: bb.layers,
        cones,
    })
}

// ---- Exact symbolic 1-step executor on `PastCone` ----

type SymBranch = (PastCone, Vec<PastExpr>);

pub(super) fn split_expr_pos_zero(
    cone: &PastCone,
    expr: &PastExpr,
    orig_w: usize,
) -> Option<(Option<PastCone>, Option<PastCone>)> {
    match cone.classify_sign(expr) {
        MixedSign::Zero | MixedSign::Neg => Some((None, Some(cone.clone()))),
        MixedSign::Pos => Some((Some(cone.clone()), None)),
        MixedSign::NonNeg | MixedSign::NonPos | MixedSign::Unknown => {
            let pos = cone.with_ineq(*expr, true).ok()?;
            let zero = cone.with_ineq(expr.neg(orig_w)?, false).ok()?;
            Some((pos, zero))
        }
    }
}

pub(super) fn sym_step_ops(
    ops: &[CompactOp],
    orig_w: usize,
    init_cone: PastCone,
    init_state: Vec<PastExpr>,
    max_branches: usize,
) -> Option<Vec<SymBranch>> {
    let mut branches = vec![(init_cone, init_state)];
    for op in ops {
        let mut next: Vec<SymBranch> = Vec::new();
        for (cone, st) in branches {
            let (mut active, mut skipped) = (vec![cone], Vec::new());
            for &g in op.guard_slice() {
                let eg = st[g as usize];
                let mut still = Vec::new();
                for c in active {
                    let (pos_c, zero_c) = split_expr_pos_zero(&c, &eg, orig_w)?;
                    if let Some(cp) = pos_c {
                        still.push(cp);
                    }
                    if let Some(cz) = zero_c {
                        skipped.push(cz);
                    }
                }
                active = still;
                if active.len() + skipped.len() + next.len() > max_branches {
                    return None;
                }
            }
            for sc in skipped {
                next.push((sc, st.clone()));
            }
            for ac in active {
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    let s = op.sources[0] as usize;
                    let mut st2 = st.clone();
                    let amt = st2[s];
                    st2[s] = PastExpr::ZERO;
                    for &t in op.target_slice() {
                        st2[t as usize] = st2[t as usize].add(&amt, orig_w)?;
                    }
                    next.push((ac, st2));
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (ea, eb) = (st[a], st[b]);
                    let (diff_ba, diff_ab) = (eb.sub(&ea, orig_w)?, ea.sub(&eb, orig_w)?);
                    let apply = |sm: usize, bg: usize, rem: PastExpr, amt: PastExpr| {
                        let mut st2 = st.clone();
                        st2[sm] = PastExpr::ZERO;
                        st2[bg] = rem;
                        for &t in op.target_slice() {
                            st2[t as usize] = st2[t as usize].add(&amt, orig_w)?;
                        }
                        Some(st2)
                    };
                    match ac.classify_sign(&diff_ba) {
                        MixedSign::Pos | MixedSign::NonNeg | MixedSign::Zero => {
                            next.push((ac, apply(a, b, diff_ba, ea)?));
                        }
                        MixedSign::Neg => next.push((ac, apply(b, a, diff_ab, eb)?)),
                        MixedSign::NonPos | MixedSign::Unknown => {
                            if let Some(c1) = ac.with_ineq(diff_ba, false).ok()? {
                                next.push((c1, apply(a, b, diff_ba, ea)?));
                            }
                            if let Some(c2) = ac.with_ineq(diff_ab, true).ok()? {
                                next.push((c2, apply(b, a, diff_ab, eb)?));
                            }
                        }
                    }
                }
                if next.len() > max_branches {
                    return None;
                }
            }
        }
        branches = next;
    }
    Some(branches)
}

pub(super) fn states_equal_on_cone(
    cone: &PastCone,
    a: &[PastExpr],
    b: &[PastExpr],
    orig_w: usize,
) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(ea, eb)| {
            ea.sub(eb, orig_w)
                .is_some_and(|d| cone.classify_sign(&d) == MixedSign::Zero)
        })
}

fn classify_with_basin(
    cone: &PastCone,
    bslice: Option<(&[PastCone], usize)>,
) -> (PhaseKind, PhaseCertKind) {
    if let Some((bcs, layers)) = bslice {
        if bcs.iter().any(|b| cone_subsumes(b, cone)) {
            return (
                PhaseKind::Halts {
                    exact_bound: Some(layers as u64),
                },
                PhaseCertKind::BackwardBasin,
            );
        }
        if bcs.iter().all(|b| past_cones_disjoint(cone, b)) {
            return (PhaseKind::NeverHalt, PhaseCertKind::BackwardBasin);
        }
    }
    (PhaseKind::Open, PhaseCertKind::Open)
}

// ---- Route 1: Exact 1-pass `reduce_l1_to_l0` -> L0 `PhaseAtlas` / relay-slice projection ----

fn try_route1_zero_extra(red: &L1Reduction, orig_w: usize, stop_var: usize) -> Option<PhaseAtlas> {
    let flat_sv = *red.orig_to_flat.get(stop_var)?;
    let flat = build_phase_atlas(&red.flat_ops, red.flat_width, flat_sv)?;
    let mut regions = Vec::with_capacity(flat.regions.len());
    for reg in &flat.regions {
        let cone = project_cone_from_flat(&reg.cone, orig_w, &red.orig_to_flat, None)?;
        regions.push(PhaseRegion {
            cone,
            phase: reg.phase,
            density_num: reg.density_num.clone(),
            density_den: reg.density_den.clone(),
            cert_kind: reg.cert_kind,
            arith_filter: reg
                .arith_filter
                .as_ref()
                .map(|f| f.project_from_flat(orig_w, &red.orig_to_flat)),
        });
    }
    let bb = flat
        .backward_basin
        .as_ref()
        .and_then(|b| remap_basin_from_flat(b, orig_w, stop_var, &red.orig_to_flat));
    Some(PhaseAtlas {
        width: orig_w,
        stop_var,
        regions,
        backward_basin: bb,
        halt_density: flat.halt_density,
        cycle_density: flat.cycle_density,
        div_density: flat.div_density,
        never_density: flat.never_density,
        open_density: flat.open_density,
    })
}

fn classify_relay_branch(
    ops: &[CompactOp],
    orig_w: usize,
    flat_sv: usize,
    cone: &PastCone,
    st1: &[PastExpr],
    bslice: Option<(&[PastCone], usize)>,
) -> (PhaseKind, PhaseCertKind) {
    if cone.classify_sign(&st1[flat_sv]) == MixedSign::Zero {
        return (HALTS_1, PhaseCertKind::LinearMatrix);
    }
    if let Some(s2) = sym_step_ops(ops, orig_w, cone.clone(), st1.to_vec(), 4) {
        if s2.len() == 1 {
            let (ref c2, ref st2) = s2[0];
            if c2.classify_sign(&st2[flat_sv]) == MixedSign::Zero {
                return (
                    PhaseKind::Halts {
                        exact_bound: Some(2),
                    },
                    PhaseCertKind::LinearMatrix,
                );
            }
            if states_equal_on_cone(cone, st2, st1, orig_w)
                && cone.classify_sign(&st1[flat_sv]) == MixedSign::Pos
            {
                return (PERIODIC_1, PhaseCertKind::LinearMatrix);
            }
            if let Some(s3) = sym_step_ops(ops, orig_w, cone.clone(), st2.clone(), 2) {
                if s3.len() == 1 {
                    let (_, ref st3) = s3[0];
                    if cone.classify_sign(&st3[flat_sv]) == MixedSign::Zero {
                        return (
                            PhaseKind::Halts {
                                exact_bound: Some(3),
                            },
                            PhaseCertKind::LinearMatrix,
                        );
                    }
                    if states_equal_on_cone(cone, st3, st2, orig_w)
                        && cone.classify_sign(&st1[flat_sv]) == MixedSign::Pos
                        && cone.classify_sign(&st2[flat_sv]) == MixedSign::Pos
                    {
                        return (PERIODIC_1, PhaseCertKind::LinearMatrix);
                    }
                }
            }
        }
    }
    classify_with_basin(cone, bslice)
}

fn try_route1_guard_relay(red: &L1Reduction, orig_w: usize, stop_var: usize) -> Option<PhaseAtlas> {
    let r = red.relay_var()?;
    let flat_sv = *red.orig_to_flat.get(stop_var)?;

    let (mut orig_bcones, mut orig_bb_cert) = (None, None);
    if red.flat_width <= MAX_PAST_VARS && valid_proof_ops(&red.flat_ops, red.flat_width) {
        let bb = compute_backward_basin(
            &red.flat_ops,
            red.flat_width,
            flat_sv,
            BACKWARD_BASIN_MAX_DEPTH,
            BACKWARD_BASIN_MAX_CONES,
        );
        if bb.saturated && !bb.cones.is_empty() {
            let sliced: Vec<PastCone> = bb
                .cones
                .iter()
                .filter_map(|c| project_cone_from_flat(c, orig_w, &red.orig_to_flat, Some(r)))
                .collect();
            if !sliced.is_empty() {
                orig_bb_cert = Some(BackwardBasinCert {
                    stop_var,
                    width: orig_w,
                    layers: bb.layers,
                    cones: sliced.iter().map(past_cone_to_spec).collect(),
                });
                orig_bcones = Some((sliced, bb.layers));
            }
        }
    }

    let mut init_st = vec![PastExpr::ZERO; red.flat_width];
    for (ov, &fv) in red.orig_to_flat.iter().enumerate() {
        init_st[fv] = PastExpr::unit(ov);
    }
    let root = PastCone::with_pos_var(orig_w, stop_var);
    let branches = sym_step_ops(&red.flat_ops, orig_w, root, init_st, MAX_SYM_BRANCHES)?;
    let bslice = orig_bcones.as_ref().map(|(v, l)| (v.as_slice(), *l));

    let mut regions: Vec<PhaseRegion> = Vec::with_capacity(branches.len());
    for (cone, st1) in branches {
        let (phase, ck) =
            classify_relay_branch(&red.flat_ops, orig_w, flat_sv, &cone, &st1, bslice);
        if phase != PhaseKind::Open {
            push_region(
                &mut regions,
                cone.clone(),
                phase,
                &past_cone_density(&cone)?,
                ck,
            );
            continue;
        }
        let (pos_c, zero_c) = split_expr_pos_zero(&cone, &st1[flat_sv], orig_w)?;
        if let Some(zc) = zero_c {
            push_region(
                &mut regions,
                zc.clone(),
                HALTS_1,
                &past_cone_density(&zc)?,
                PhaseCertKind::LinearMatrix,
            );
        }
        if let Some(pc) = pos_c {
            let (p2, ck2) =
                classify_relay_branch(&red.flat_ops, orig_w, flat_sv, &pc, &st1, bslice);
            if p2 != PhaseKind::Open {
                push_region(&mut regions, pc.clone(), p2, &past_cone_density(&pc)?, ck2);
            } else if let Some(s2) = sym_step_ops(&red.flat_ops, orig_w, pc.clone(), st1, 8) {
                for (c2, st2) in s2 {
                    let (p3, ck3) = if c2.classify_sign(&st2[flat_sv]) == MixedSign::Zero {
                        (
                            PhaseKind::Halts {
                                exact_bound: Some(2),
                            },
                            PhaseCertKind::LinearMatrix,
                        )
                    } else {
                        classify_with_basin(&c2, bslice)
                    };
                    push_region(&mut regions, c2.clone(), p3, &past_cone_density(&c2)?, ck3);
                }
            } else {
                push_region(
                    &mut regions,
                    pc.clone(),
                    PhaseKind::Open,
                    &past_cone_density(&pc)?,
                    PhaseCertKind::Open,
                );
            }
        }
    }
    Some(assemble_atlas(orig_w, stop_var, regions, orig_bb_cert))
}

fn try_build_route1(region: &RegionIr, stop_var: usize) -> Option<PhaseAtlas> {
    let red = reduce_l1_to_l0(region)?;
    if !red.is_exact_one_pass() {
        return None;
    }
    match red.regime {
        L1ReduceRegime::DeadCallElim | L1ReduceRegime::IdempotentPreGuard => {
            try_route1_zero_extra(&red, region.width, stop_var)
        }
        L1ReduceRegime::IdempotentGuardRelay => {
            try_route1_guard_relay(&red, region.width, stop_var)
        }
        L1ReduceRegime::StutteringFlatten => None,
    }
}

fn lift_cone_from_slice(cone: &PastCone, orig_w: usize, kept_vars: &[usize]) -> Option<PastCone> {
    if orig_w == 0 || orig_w > MAX_PAST_VARS || cone.k != kept_vars.len() {
        return None;
    }
    let (mut zm, mut pm) = (0u16, 0u16);
    for (j, &ov) in kept_vars.iter().enumerate() {
        if ov >= orig_w {
            return None;
        }
        if (cone.zero_mask >> j) & 1 != 0 {
            zm |= 1u16 << ov;
        }
        if (cone.pos_mask >> j) & 1 != 0 {
            pm |= 1u16 << ov;
        }
    }
    let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
    for &(e, strict) in &cone.ineqs {
        let mut c = [0i64; MAX_PAST_VARS];
        for (j, &ov) in kept_vars.iter().enumerate() {
            c[ov] = e.c[j];
        }
        ineqs.push((PastExpr { c }.normalize(orig_w), strict));
    }
    Some(PastCone {
        k: orig_w,
        zero_mask: zm,
        pos_mask: pm,
        ineqs,
    })
}

fn lift_arith_filter_from_slice(
    f: &ArithFilter,
    orig_w: usize,
    kept_vars: &[usize],
) -> ArithFilter {
    let lift_cs = |cs: &SmallVec<[i64; 8]>| -> SmallVec<[i64; 8]> {
        let mut out: SmallVec<[i64; 8]> = SmallVec::from_elem(0, orig_w);
        for (j, &ov) in kept_vars.iter().enumerate() {
            if let Some(&val) = cs.get(j) {
                if ov < orig_w {
                    out[ov] = val;
                }
            }
        }
        out
    };
    match f {
        ArithFilter::LinearCongruence {
            coeffs,
            modulus,
            remainder,
            negated,
        } => ArithFilter::LinearCongruence {
            coeffs: lift_cs(coeffs),
            modulus: *modulus,
            remainder: *remainder,
            negated: *negated,
        },
        ArithFilter::LinearDivisibility {
            dividend,
            divisor,
            negated,
        } => ArithFilter::LinearDivisibility {
            dividend: lift_cs(dividend),
            divisor: lift_cs(divisor),
            negated: *negated,
        },
        ArithFilter::ModBound {
            dividend,
            divisor,
            bound,
            strict_lo,
            negated,
        } => ArithFilter::ModBound {
            dividend: lift_cs(dividend),
            divisor: lift_cs(divisor),
            bound: lift_cs(bound),
            strict_lo: *strict_lo,
            negated: *negated,
        },
        ArithFilter::And(fs) => ArithFilter::And(
            fs.iter()
                .map(|sub| lift_arith_filter_from_slice(sub, orig_w, kept_vars))
                .collect(),
        ),
    }
}

fn lift_basin_from_slice(
    bb: &BackwardBasinCert,
    orig_w: usize,
    stop_var: usize,
    kept_vars: &[usize],
) -> Option<BackwardBasinCert> {
    if bb.width != kept_vars.len() {
        return None;
    }
    let mut cones = Vec::with_capacity(bb.cones.len());
    for spec in &bb.cones {
        let (mut zm, mut pm) = (0u16, 0u16);
        for (j, &ov) in kept_vars.iter().enumerate() {
            if ov >= orig_w {
                return None;
            }
            if (spec.zero_mask >> j) & 1 != 0 {
                zm |= 1u16 << ov;
            }
            if (spec.pos_mask >> j) & 1 != 0 {
                pm |= 1u16 << ov;
            }
        }
        let mut ineqs = Vec::with_capacity(spec.ineqs.len());
        for (coeffs, strict) in &spec.ineqs {
            if coeffs.len() != bb.width {
                return None;
            }
            let mut lifted = vec![0i64; orig_w];
            for (j, &ov) in kept_vars.iter().enumerate() {
                lifted[ov] = coeffs[j];
            }
            ineqs.push((lifted, *strict));
        }
        cones.push(BackwardBasinConeSpec {
            zero_mask: zm,
            pos_mask: pm,
            ineqs,
        });
    }
    Some(BackwardBasinCert {
        stop_var,
        width: orig_w,
        layers: bb.layers,
        cones,
    })
}

fn try_build_hier_sliced_atlas(
    region: &RegionIr,
    stop_var: usize,
    budget: &BitBudget,
) -> Option<PhaseAtlas> {
    let slice = compute_hier_sink_slice(region, stop_var)?;
    if slice.sliced_ir.depth > 1 {
        return None;
    }
    let sub = if !slice.sliced_ir.has_calls {
        build_phase_atlas(
            slice.sliced_ir.flat_ops()?,
            slice.sliced_ir.width,
            slice.stop_var,
        )?
    } else {
        build_l1_phase_atlas(&slice.sliced_ir, slice.stop_var, budget)?
    };
    let orig_w = region.width;
    let dropped_vars = slice.kept_vars.len() < orig_w;
    let mut regions = Vec::with_capacity(sub.regions.len());
    for reg in &sub.regions {
        let cone = lift_cone_from_slice(&reg.cone, orig_w, &slice.kept_vars)?;
        // When sink variables were dropped, a periodic or diverging sliced subsystem only proves
        // `NeverHalt` on the full state (a dropped sink variable may diverge independently!).
        let phase = if dropped_vars && reg.phase.is_never_halt() {
            PhaseKind::NeverHalt
        } else {
            reg.phase
        };
        regions.push(PhaseRegion {
            cone,
            phase,
            density_num: reg.density_num.clone(),
            density_den: reg.density_den.clone(),
            cert_kind: reg.cert_kind,
            arith_filter: reg
                .arith_filter
                .as_ref()
                .map(|f| lift_arith_filter_from_slice(f, orig_w, &slice.kept_vars)),
        });
    }
    let bb = sub
        .backward_basin
        .as_ref()
        .and_then(|b| lift_basin_from_slice(b, orig_w, stop_var, &slice.kept_vars));
    Some(assemble_atlas(orig_w, stop_var, regions, bb))
}

fn pick_best_atlas(a: Option<PhaseAtlas>, b: Option<PhaseAtlas>) -> Option<PhaseAtlas> {
    match (a, b) {
        (Some(a1), Some(a2)) => Some(if open_density_le(&a1.open_density, &a2.open_density) {
            a1
        } else {
            a2
        }),
        (Some(a1), None) => Some(a1),
        (None, Some(a2)) => Some(a2),
        (None, None) => None,
    }
}

/// Build the global zero-float [`PhaseAtlas`] for a hierarchical (`depth >= 1`) [`RegionIr`] and `stop_var`.
#[must_use]
pub fn build_l1_phase_atlas(
    region: &RegionIr,
    stop_var: usize,
    budget: &BitBudget,
) -> Option<PhaseAtlas> {
    if region.width == 0 || region.width > MAX_PAST_VARS || stop_var >= region.width {
        return None;
    }
    if !region.has_calls {
        return build_phase_atlas(region.flat_ops()?, region.width, stop_var);
    }
    if region.depth != 1 {
        return try_build_hier_sliced_atlas(region, stop_var, budget);
    }

    let r1 = try_build_route1(region, stop_var);
    if r1.as_ref().is_some_and(|a| a.open_density.0.is_zero()) {
        return r1;
    }
    let r2 = try_build_route2_single_call(region, stop_var);
    let best = pick_best_atlas(r1, r2);
    if best.as_ref().is_some_and(|a| a.open_density.0.is_zero()) {
        return best;
    }
    let d0 = try_build_l1h1_d0_atlas(region, stop_var);
    let best = pick_best_atlas(best, d0);
    if best.as_ref().is_some_and(|a| a.open_density.0.is_zero()) {
        return best;
    }
    let sliced = try_build_hier_sliced_atlas(region, stop_var, budget);
    pick_best_atlas(best, sliced)
}
