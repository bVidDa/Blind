//! Internal cone & matrix dynamical phase classifier for `PhaseAtlas` (Wave 71).

use blind_bigint::BitBudget;
use blind_ir::past::{PastCone, MAX_PAST_VARS};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use super::{PhaseCertKind, PhaseKind};
use crate::d0::matrix::NatMatrix;
use crate::d0::semigroup_growth::{classify_semigroup_growth, SemigroupGrowth};
use crate::l0::cone_algebra::{
    build_full_nat_matrix, step_symbolic_ops, Cone, LinExpr, Sign, MAX_CORE_VARS,
};
use crate::l0::cone_unroll::ConeLeafKind;
use crate::l0::ehrhart::{core_cone_to_past_cone, ConePhaseLeaf, ConePhaseLeafKind};

fn cone_open_interior_local(cone: &Cone) -> Cone {
    let mut c = cone.clone();
    let all_pos = if c.k >= 8 { u8::MAX } else { (1u8 << c.k) - 1 };
    c.pos_mask = all_pos & !c.zero_mask;
    for (_, strict) in &mut c.ineqs {
        *strict = true;
    }
    c
}

/// If `e` is a positive multiple of a single coordinate `x_v`, return `Some(v)`.
fn single_pos_var(e: &LinExpr, k: usize) -> Option<usize> {
    let mut found = None;
    for (i, &c) in e.c.iter().enumerate().take(k) {
        if c < 0 {
            return None;
        }
        if c > 0 {
            if found.is_some() {
                return None;
            }
            found = Some(i);
        }
    }
    found
}

pub(in crate::l0) struct AtlasCtx<'a> {
    pub ops: &'a [CompactOp],
    pub width: usize,
    pub stop_var: usize,
    pub core_vars: &'a [usize],
    pub sink_vars: &'a [usize],
    pub core_idx: Vec<Option<usize>>,
    pub sink_idx: Vec<Option<usize>>,
    pub never_src_mask: u8,
}

type UnbranchedReplay = (Vec<SmallVec<[LinExpr; MAX_CORE_VARS]>>, Vec<Vec<LinExpr>>);

impl<'a> AtlasCtx<'a> {
    pub(super) fn new(
        ops: &'a [CompactOp],
        width: usize,
        stop_var: usize,
        core_vars: &'a [usize],
        sink_vars: &'a [usize],
        never_src_mask: u16,
    ) -> Self {
        let (mut core_idx, mut sink_idx) = (vec![None; width], vec![None; width]);
        for (ci, &gv) in core_vars.iter().enumerate() {
            core_idx[gv] = Some(ci);
        }
        for (si, &sv) in sink_vars.iter().enumerate() {
            sink_idx[sv] = Some(si);
        }
        Self {
            ops,
            width,
            stop_var,
            core_vars,
            sink_vars,
            core_idx,
            sink_idx,
            never_src_mask: (never_src_mask & 0xff) as u8,
        }
    }

    fn replay_unbranched(&self, cone: &Cone, steps: usize) -> Option<UnbranchedReplay> {
        let k = cone.k;
        let mut core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
        let mut sinks = vec![LinExpr::ZERO; self.sink_vars.len()];
        let (mut ch, mut sh) = (vec![core.clone()], vec![sinks.clone()]);
        for _ in 0..steps {
            let mut stepped = Vec::new();
            step_symbolic_ops(
                self.ops,
                0,
                0,
                &self.core_idx,
                &self.sink_idx,
                cone.clone(),
                core,
                sinks,
                &mut stepped,
                2,
            )?;
            if stepped.len() != 1 {
                return None;
            }
            let out = stepped.pop().unwrap();
            (core, sinks) = (out.core, out.sinks);
            ch.push(core.clone());
            sh.push(sinks.clone());
        }
        Some((ch, sh))
    }

    fn classify_periodic_growth(
        &self,
        cone: &Cone,
        ch: &[SmallVec<[LinExpr; MAX_CORE_VARS]>],
        sh: &[Vec<LinExpr>],
        t0: usize,
        period: usize,
        latched_mask: u8,
    ) -> PhaseKind {
        let (t1, k) = (t0 + period, cone.k);
        let (mut any_pos, mut all_zero) = (false, true);
        let mut check_diff = |a: &LinExpr, b: &LinExpr| -> bool {
            let Some(diff) = a.sub(b, k) else {
                return false;
            };
            match cone.classify_sign(&diff) {
                Sign::Zero => {}
                Sign::Pos => {
                    any_pos = true;
                    all_zero = false;
                }
                _ => all_zero = false,
            }
            true
        };
        for si in 0..self.sink_vars.len() {
            if !check_diff(&sh[t1][si], &sh[t0][si]) {
                return PhaseKind::NeverHalt;
            }
        }
        for i in 0..k {
            if ((latched_mask >> i) & 1 != 0) && !check_diff(&ch[t1][i], &ch[t0][i]) {
                return PhaseKind::NeverHalt;
            }
        }
        if any_pos {
            PhaseKind::Diverges { growth_degree: 1 }
        } else if all_zero {
            PhaseKind::Periodic {
                period: period as u64,
            }
        } else {
            PhaseKind::NeverHalt
        }
    }

    fn classify_idemp_or_periodic(
        &self,
        eval_cone: &Cone,
        transient: usize,
        period: usize,
        latched_mask: u8,
    ) -> Option<PhaseKind> {
        let (ch, sh) = self.replay_unbranched(eval_cone, transient + period)?;
        if let Some(sv_c) = self.core_idx[self.stop_var] {
            for (s, st) in ch.iter().enumerate().take(transient + period) {
                match eval_cone.classify_sign(&st[sv_c]) {
                    Sign::Zero => {
                        return Some(PhaseKind::Halts {
                            exact_bound: Some(s as u64),
                        });
                    }
                    Sign::Pos => {}
                    _ => return None,
                }
            }
        }
        Some(self.classify_periodic_growth(eval_cone, &ch, &sh, transient, period, latched_mask))
    }

    /// Minimal single-variable positivity mask needed for `Idempotent`/`Periodic` `stop_var > 0`.
    fn minimal_pos_mask_for_idemp(
        &self,
        base_cone: &Cone,
        transient: usize,
        period: usize,
    ) -> Option<u8> {
        let sv_c = self.core_idx[self.stop_var]?;
        let (ch, _) = self.replay_unbranched(base_cone, transient + period)?;
        let mut extra = base_cone.pos_mask;
        for st in ch.iter().take(transient + period) {
            match base_cone.classify_sign(&st[sv_c]) {
                Sign::Pos => {}
                Sign::NonNeg => {
                    let v = single_pos_var(&st[sv_c], base_cone.k)?;
                    if (base_cone.zero_mask >> v) & 1 != 0 {
                        return None;
                    }
                    extra |= 1u8 << v;
                }
                _ => return None,
            }
        }
        (extra != base_cone.pos_mask).then_some(extra)
    }

    fn classify_linear_matrix(
        &self,
        eval_cone: &Cone,
        transient: usize,
        stride: usize,
        matrix: &NatMatrix,
    ) -> Option<PhaseKind> {
        if matrix.rows != self.width || matrix.cols != self.width {
            return None;
        }
        let (ch, sh) = self.replay_unbranched(eval_cone, transient)?;
        if let Some(sv_c) = self.core_idx[self.stop_var] {
            for (s, st) in ch.iter().enumerate().take(transient + 1) {
                match eval_cone.classify_sign(&st[sv_c]) {
                    Sign::Zero => {
                        return Some(PhaseKind::Halts {
                            exact_bound: Some(s as u64),
                        });
                    }
                    Sign::Pos => {}
                    _ => return None,
                }
            }
        }
        let (mut must_pos, mut may_pos) = (0u16, 0u16);
        for v in 0..self.width {
            if let Some(ci) = self.core_idx[v] {
                match eval_cone.classify_sign(&ch[transient][ci]) {
                    Sign::Pos => {
                        must_pos |= 1u16 << v;
                        may_pos |= 1u16 << v;
                    }
                    Sign::Zero => {}
                    _ => may_pos |= 1u16 << v,
                }
            } else if v == self.stop_var {
                must_pos |= 1u16 << v;
                may_pos |= 1u16 << v;
            } else if let Some(si) = self.sink_idx[v] {
                may_pos |= 1u16 << v;
                if matches!(eval_cone.classify_sign(&sh[transient][si]), Sign::Pos) {
                    must_pos |= 1u16 << v;
                }
            } else {
                may_pos |= 1u16 << v;
            }
        }
        let phase =
            classify_nat_matrix_phase(matrix, self.stop_var, transient, stride, must_pos, may_pos)?;
        if stride > 1 && phase.is_never_halt() {
            let Some(sv_c) = self.core_idx[self.stop_var] else {
                return Some(phase);
            };
            let (ch_odd, _) = self.replay_unbranched(eval_cone, transient + stride)?;
            for row in ch_odd.iter().take(transient + stride).skip(transient + 1) {
                if !matches!(eval_cone.classify_sign(&row[sv_c]), Sign::Pos) {
                    return None;
                }
            }
            if (step_support_mask(matrix, must_pos) & must_pos) != must_pos {
                return None;
            }
        }
        Some(phase)
    }

    fn classify_cyclic_leaf(
        &self,
        cone: &Cone,
        core1: &SmallVec<[LinExpr; MAX_CORE_VARS]>,
        sinks1: &[LinExpr],
        parametric_never: bool,
    ) -> PhaseKind {
        let (k, sv_c) = (cone.k, self.core_idx[self.stop_var]);
        if sv_c.is_some_and(|c| matches!(cone.classify_sign(&core1[c]), Sign::Zero)) {
            return PhaseKind::Halts {
                exact_bound: Some(1),
            };
        }
        let self_inv_nonneg = cone.linear_image_enters_cone(core1, cone) == Some(true)
            && core1.iter().chain(sinks1.iter()).all(|e| {
                e.mask_zeros(cone.zero_mask, k).c[..k]
                    .iter()
                    .all(|&c| c >= 0)
            });
        if self_inv_nonneg {
            if let Some(mat) =
                build_full_nat_matrix(self.width, self.core_vars, self.sink_vars, core1, sinks1)
            {
                if let Some(pk) = self.classify_linear_matrix(cone, 0, 1, &mat) {
                    return pk;
                }
            }
        }
        let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
        let mut ch = vec![init_core, core1.clone()];
        let mut sh = vec![vec![LinExpr::ZERO; self.sink_vars.len()], sinks1.to_vec()];
        if let Some(pk) = self.detect_orbit_or_halt(cone, &mut ch, &mut sh, 3) {
            return pk;
        }
        if sv_c.is_none() || parametric_never {
            PhaseKind::NeverHalt
        } else {
            PhaseKind::Open
        }
    }

    pub(in crate::l0) fn detect_orbit_or_halt(
        &self,
        cone: &Cone,
        ch: &mut Vec<SmallVec<[LinExpr; MAX_CORE_VARS]>>,
        sh: &mut Vec<Vec<LinExpr>>,
        extra_steps: usize,
    ) -> Option<PhaseKind> {
        let (k, sv_c) = (cone.k, self.core_idx[self.stop_var]);
        if let Some(c) = sv_c {
            for (s, st) in ch.iter().enumerate() {
                if matches!(cone.classify_sign(&st[c]), Sign::Zero) {
                    return Some(PhaseKind::Halts {
                        exact_bound: Some(s as u64),
                    });
                }
            }
        }
        let check_match =
            |ch: &[SmallVec<[LinExpr; MAX_CORE_VARS]>], sh: &[Vec<LinExpr>]| -> Option<PhaseKind> {
                let last = ch.len() - 1;
                let nxt = &ch[last];
                if sv_c.is_some_and(|c| {
                    !ch.iter()
                        .all(|st| matches!(cone.classify_sign(&st[c]), Sign::Pos))
                }) {
                    return None;
                }
                for prev in 0..last {
                    let latched = (0..k).fold(0u8, |acc, i| {
                        if ((self.never_src_mask >> i) & 1 != 0)
                            && matches!(cone.classify_sign(&ch[prev][i]), Sign::Pos)
                            && matches!(cone.classify_sign(&nxt[i]), Sign::Pos)
                        {
                            acc | (1 << i)
                        } else {
                            acc
                        }
                    });
                    if cone.states_equal_masked(nxt, &ch[prev], latched) {
                        return Some(self.classify_periodic_growth(
                            cone,
                            ch,
                            sh,
                            prev,
                            last - prev,
                            latched,
                        ));
                    }
                }
                None
            };
        if let Some(pk) = check_match(ch, sh) {
            return Some(pk);
        }
        for _ in 0..extra_steps {
            let mut stepped = Vec::new();
            step_symbolic_ops(
                self.ops,
                0,
                0,
                &self.core_idx,
                &self.sink_idx,
                cone.clone(),
                ch.last().unwrap().clone(),
                sh.last().unwrap().clone(),
                &mut stepped,
                2,
            )?;
            if stepped.len() != 1 || stepped[0].cone.zero_mask != 0 || stepped[0].cone.has_eq {
                break;
            }
            let out = stepped.pop().unwrap();
            ch.push(out.core);
            sh.push(out.sinks);
            if sv_c
                .is_some_and(|c| matches!(cone.classify_sign(&ch.last().unwrap()[c]), Sign::Zero))
            {
                return Some(PhaseKind::Halts {
                    exact_bound: Some((ch.len() - 1) as u64),
                });
            }
            if let Some(pk) = check_match(ch, sh) {
                return Some(pk);
            }
        }
        None
    }
}

fn step_support_mask(mat: &NatMatrix, mask: u16) -> u16 {
    let mut next = 0u16;
    for r in 0..mat.rows {
        for c in 0..mat.cols {
            if ((mask >> c) & 1 != 0) && !mat.get(r, c).is_zero() {
                next |= 1u16 << r;
                break;
            }
        }
    }
    next
}

fn forward_reachable_mask(mat: &NatMatrix, start: u16) -> u16 {
    let mut reach = start;
    loop {
        let next = reach | step_support_mask(mat, reach);
        if next == reach {
            return reach;
        }
        reach = next;
    }
}

fn submatrix_for_mask(mat: &NatMatrix, mask: u16) -> Option<NatMatrix> {
    let vars: SmallVec<[usize; MAX_PAST_VARS]> =
        (0..mat.rows).filter(|&i| (mask >> i) & 1 != 0).collect();
    let m = vars.len();
    if m == 0 {
        return None;
    }
    let mut data = Vec::with_capacity(m * m);
    for &r in &vars {
        for &c in &vars {
            data.push(mat.get(r, c).clone());
        }
    }
    Some(NatMatrix::from_dense(m, m, data))
}

fn bounded_matrix_period(mat: &NatMatrix) -> Option<u64> {
    let budget = BitBudget::default();
    let mut powers: Vec<NatMatrix> = Vec::with_capacity(16);
    let mut cur = mat.clone();
    for _ in 0..64 {
        if let Some(prev) = powers.iter().position(|p| p == &cur) {
            return Some((powers.len() - prev) as u64);
        }
        powers.push(cur.clone());
        cur = cur.mul_mat(mat, &budget).ok()?;
    }
    None
}

fn classify_nat_matrix_phase(
    mat: &NatMatrix,
    stop_var: usize,
    transient: usize,
    stride: usize,
    must_pos_0: u16,
    may_pos_0: u16,
) -> Option<PhaseKind> {
    let sv_bit = 1u16 << stop_var;
    let (mut seen_may, mut cur_may) = (SmallVec::<[u16; 32]>::new(), may_pos_0);
    for m in 0..64usize {
        if (cur_may & sv_bit) == 0 {
            return Some(PhaseKind::Halts {
                exact_bound: Some((transient + m * stride) as u64),
            });
        }
        if seen_may.contains(&cur_may) {
            break;
        }
        seen_may.push(cur_may);
        cur_may = step_support_mask(mat, cur_may);
    }
    let (mut seen_must, mut cur_must, mut must_never) =
        (SmallVec::<[u16; 32]>::new(), must_pos_0, false);
    for _ in 0..64usize {
        if (cur_must & sv_bit) == 0 {
            break;
        }
        if seen_must.contains(&cur_must) {
            must_never = true;
            break;
        }
        seen_must.push(cur_must);
        cur_must = step_support_mask(mat, cur_must);
    }
    if !must_never {
        return None;
    }
    let reach_must = forward_reachable_mask(mat, must_pos_0);
    let reach_may = forward_reachable_mask(mat, may_pos_0);
    let g_must = submatrix_for_mask(mat, reach_must).map_or(SemigroupGrowth::Zero, |sub| {
        classify_semigroup_growth(&[sub])
    });
    match g_must {
        SemigroupGrowth::Exponential => Some(PhaseKind::Diverges {
            growth_degree: u8::MAX,
        }),
        SemigroupGrowth::Polynomial(d) if d >= 1 => Some(PhaseKind::Diverges {
            growth_degree: d.min(u32::from(u8::MAX)) as u8,
        }),
        SemigroupGrowth::Bounded => {
            let sub_may = submatrix_for_mask(mat, reach_may)?;
            if classify_semigroup_growth(core::slice::from_ref(&sub_may))
                == SemigroupGrowth::Bounded
            {
                if let Some(p) = bounded_matrix_period(&sub_may) {
                    return Some(PhaseKind::Periodic {
                        period: p * (stride as u64),
                    });
                }
            }
            Some(PhaseKind::NeverHalt)
        }
        _ => Some(PhaseKind::NeverHalt),
    }
}

pub(super) fn classify_leaf(
    ctx: &AtlasCtx<'_>,
    leaf: &ConePhaseLeaf,
) -> (PastCone, PhaseKind, PhaseCertKind) {
    let mut past_cone = leaf.past_cone.clone();
    let sv_c = ctx.core_idx[ctx.stop_var];
    let (phase, cert_kind) = match &leaf.kind {
        ConePhaseLeafKind::PlanLeaf { kind } => {
            let core_cone = leaf.core_cone.as_ref().unwrap();
            if sv_c.is_some_and(|c| (core_cone.zero_mask >> c) & 1 != 0) {
                (
                    PhaseKind::Halts {
                        exact_bound: Some(0),
                    },
                    PhaseCertKind::LinearMatrix,
                )
            } else {
                let mut base_cone = core_cone.clone();
                if let Some(c) = sv_c {
                    base_cone.pos_mask |= 1u8 << c;
                }
                let run_on = |ec: &Cone| -> Option<(PhaseKind, PhaseCertKind)> {
                    match kind {
                        ConeLeafKind::Idempotent {
                            transient,
                            latched_mask,
                        } => ctx
                            .classify_idemp_or_periodic(ec, *transient, 1, *latched_mask)
                            .map(|p| (p, PhaseCertKind::LinearMatrix)),
                        ConeLeafKind::Periodic {
                            transient,
                            period,
                            latched_mask,
                        } => ctx
                            .classify_idemp_or_periodic(ec, *transient, *period, *latched_mask)
                            .map(|p| (p, PhaseCertKind::LinearMatrix)),
                        ConeLeafKind::LinearMatrix {
                            transient,
                            stride,
                            matrix,
                            ..
                        } => ctx
                            .classify_linear_matrix(ec, *transient, *stride, matrix)
                            .map(|p| (p, PhaseCertKind::LinearMatrix)),
                        ConeLeafKind::EuclideanReflect {
                            transient, c_local, ..
                        } => {
                            let (ch, _) = ctx.replay_unbranched(ec, *transient)?;
                            if let Some(c) = sv_c {
                                for (s, st) in ch.iter().enumerate() {
                                    if matches!(ec.classify_sign(&st[c]), Sign::Zero) {
                                        return Some((
                                            PhaseKind::Halts {
                                                exact_bound: Some(s as u64),
                                            },
                                            PhaseCertKind::EuclideanReflect,
                                        ));
                                    }
                                }
                                (c != *c_local
                                    && ch
                                        .iter()
                                        .all(|st| matches!(ec.classify_sign(&st[c]), Sign::Pos)))
                                .then_some((PhaseKind::NeverHalt, PhaseCertKind::EuclideanReflect))
                            } else {
                                Some((PhaseKind::NeverHalt, PhaseCertKind::EuclideanReflect))
                            }
                        }
                        ConeLeafKind::TransientMatrix(tp) => {
                            let (ch, _) = ctx.replay_unbranched(ec, tp.transient)?;
                            if let Some(c) = sv_c {
                                for (s, st) in ch.iter().enumerate() {
                                    if matches!(ec.classify_sign(&st[c]), Sign::Zero) {
                                        return Some((
                                            PhaseKind::Halts {
                                                exact_bound: Some(s as u64),
                                            },
                                            PhaseCertKind::TransientSubCone,
                                        ));
                                    }
                                }
                                None
                            } else {
                                Some((PhaseKind::NeverHalt, PhaseCertKind::TransientSubCone))
                            }
                        }
                    }
                };
                if let Some(res) = run_on(&base_cone) {
                    if sv_c.is_some() {
                        past_cone.pos_mask |= 1u16 << ctx.stop_var;
                    }
                    res
                } else {
                    let min_tight = match kind {
                        ConeLeafKind::Idempotent { transient, .. } => {
                            ctx.minimal_pos_mask_for_idemp(&base_cone, *transient, 1)
                        }
                        ConeLeafKind::Periodic {
                            transient, period, ..
                        } => ctx.minimal_pos_mask_for_idemp(&base_cone, *transient, *period),
                        ConeLeafKind::LinearMatrix { transient, .. } => {
                            ctx.minimal_pos_mask_for_idemp(&base_cone, *transient, 1)
                        }
                        _ => None,
                    };
                    if let Some(pm) = min_tight {
                        let mut tight = base_cone.clone();
                        tight.pos_mask = pm;
                        if let Some(res) = run_on(&tight) {
                            if let Some(pc) =
                                core_cone_to_past_cone(&tight, ctx.width, ctx.core_vars, false)
                            {
                                past_cone = pc;
                                return (past_cone, res.0, res.1);
                            }
                        }
                    }
                    if core_cone.zero_mask == 0 {
                        let int_cone = cone_open_interior_local(&base_cone);
                        if let Some(res) = run_on(&int_cone) {
                            if let Some(pc) =
                                core_cone_to_past_cone(&int_cone, ctx.width, ctx.core_vars, true)
                            {
                                past_cone = pc;
                                res
                            } else {
                                (PhaseKind::Open, PhaseCertKind::Open)
                            }
                        } else {
                            (PhaseKind::Open, PhaseCertKind::Open)
                        }
                    } else {
                        (PhaseKind::Open, PhaseCertKind::Open)
                    }
                }
            }
        }
        ConePhaseLeafKind::TransientSubCone {
            hist,
            sink_hist,
            parametric_never,
        } => {
            let core_cone = leaf.core_cone.as_ref().unwrap();
            let (mut ch, mut sh) = (hist.clone(), sink_hist.clone());
            if let Some(pk) = ctx.detect_orbit_or_halt(core_cone, &mut ch, &mut sh, 2) {
                (pk, PhaseCertKind::TransientSubCone)
            } else if sv_c.is_none() || *parametric_never {
                (PhaseKind::NeverHalt, PhaseCertKind::TransientSubCone)
            } else {
                (PhaseKind::Open, PhaseCertKind::Open)
            }
        }
        ConePhaseLeafKind::CyclicCone {
            core_after_1,
            sinks_after_1,
            parametric_never,
        } => {
            let core_cone = leaf.core_cone.as_ref().unwrap();
            let pk =
                ctx.classify_cyclic_leaf(core_cone, core_after_1, sinks_after_1, *parametric_never);
            let ck = if pk == PhaseKind::Open {
                PhaseCertKind::Open
            } else {
                PhaseCertKind::CyclicCone
            };
            (pk, ck)
        }
        ConePhaseLeafKind::WideOrderCone {
            sv_zero_after_1,
            parametric_never,
        } => {
            if *sv_zero_after_1 {
                (
                    PhaseKind::Halts {
                        exact_bound: Some(1),
                    },
                    PhaseCertKind::CyclicCone,
                )
            } else if sv_c.is_none() || *parametric_never {
                (PhaseKind::NeverHalt, PhaseCertKind::CyclicCone)
            } else {
                (PhaseKind::Open, PhaseCertKind::Open)
            }
        }
    };
    (past_cone, phase, cert_kind)
}
