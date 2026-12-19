use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::matrix::NatMatrix;
use crate::l0::cone_algebra::{
    build_full_nat_matrix, gcd_u64, split_core_and_sinks, step_symbolic_ops, work_budget_exhausted,
    Cone, LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::parametric_util::{
    build_var_indices, find_eq_pairs, find_hist_periodic, state_enters_cone, state_sign_masks,
};

pub(crate) use crate::l0::cone_eval::{
    canonicalize_l0_ops, is_cone_closed_l0_prechecked, try_eval_cone_unroll_peeled,
};
pub use crate::l0::cone_eval::{
    is_cone_closed_l0, try_eval_cone_unroll, try_eval_cone_unroll_with_plan,
};

const MAX_CONES: usize = 48;
const MAX_UNROLL_PASSES: usize = 3;

#[derive(Clone, Debug)]
pub(super) struct TransientPlan {
    pub transient: usize,
    pub trans_cone: Cone,
    pub exit_ineq: LinExpr,
    pub exit_strict: bool,
    pub dec_expr: LinExpr,
    pub lin_core_delta: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    pub lin_sink_u: Vec<LinExpr>,
    pub lin_sink_du: Vec<LinExpr>,
    pub geometric: bool,
    pub exits: Vec<CertifiedLeaf>,
}

/// Certified execution strategy for a single reachable cone leaf.
#[derive(Clone, Debug)]
pub(super) enum ConeLeafKind {
    /// Core (excluding `latched_mask` vars) is fixed after `transient` passes; sinks + latched grow linearly.
    Idempotent { transient: usize, latched_mask: u8 },
    /// Core (excluding `latched_mask` vars) cycles with `period` (`2..=3`) after `transient` passes.
    Periodic {
        transient: usize,
        period: usize,
        latched_mask: u8,
    },
    /// After `transient` passes, full state evolves by invariant `NatMatrix` (`stride` passes per matmul, 1 or 2).
    LinearMatrix {
        transient: usize,
        stride: usize,
        matrix: NatMatrix,
        odd_matrix: Option<NatMatrix>,
    },
    /// After `transient` passes, `c_local` reduces modulo `alpha * modulus` with reflection/absorption on `< modulus`.
    EuclideanReflect {
        transient: usize,
        c_local: usize,
        latched_mask: u8,
        modulus: LinExpr,
        alpha: u64,
        acc_vars: Vec<usize>,
        acc_high_u: Vec<LinExpr>,
        acc_high_v: Vec<u128>,
    },
    /// Boxed single-exit linear/geometric transient plan + certified terminal exit leaves.
    TransientMatrix(Box<TransientPlan>),
}

impl ConeLeafKind {
    pub(super) fn transient(&self) -> usize {
        match self {
            Self::Idempotent { transient, .. }
            | Self::Periodic { transient, .. }
            | Self::LinearMatrix { transient, .. }
            | Self::EuclideanReflect { transient, .. } => *transient,
            Self::TransientMatrix(tp) => tp.transient,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct CertifiedLeaf {
    pub cone: Cone,
    pub kind: ConeLeafKind,
}

/// Compiled exact cone-unrolling plan for a read-only-guard-free flat L0 branch.
#[derive(Clone, Debug)]
pub struct ConeBranchPlan {
    pub(super) core_vars: SmallVec<[usize; MAX_CORE_VARS]>,
    pub(super) sink_vars: Vec<usize>,
    pub(super) leaves: Vec<CertifiedLeaf>,
}

fn is_self_invariant_nonneg(gleaf: &PassOut, k: usize) -> bool {
    if !state_enters_cone(&gleaf.cone, &gleaf.core, &gleaf.cone) {
        return false;
    }
    let zm = gleaf.cone.zero_mask;
    gleaf
        .core
        .iter()
        .chain(&gleaf.sinks)
        .all(|e| e.mask_zeros(zm, k).c[..k].iter().all(|&c| c >= 0))
}

#[allow(clippy::too_many_arguments)]
fn try_certify_linear_leaf_prechecked(
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    child_cone: &Cone,
    st: &[LinExpr],
    gleaf: &PassOut,
    transient: usize,
    stride: usize,
    build_matrix: bool,
) -> Option<ConeLeafKind> {
    let k = core_vars.len();
    if !state_enters_cone(child_cone, st, &gleaf.cone) {
        return None;
    }
    let matrix = if build_matrix {
        let mut mc = gleaf.core.clone();
        let mut ms = gleaf.sinks.clone();
        for e in mc.iter_mut().chain(ms.iter_mut()) {
            *e = e.mask_zeros(gleaf.cone.zero_mask, k);
        }
        build_full_nat_matrix(width, core_vars, sink_vars, &mc, &ms)?
    } else {
        NatMatrix::from_dense(0, 0, Vec::new())
    };
    Some(ConeLeafKind::LinearMatrix {
        transient,
        stride,
        matrix,
        odd_matrix: None,
    })
}

struct UnrollCtx<'a> {
    ops: &'a [CompactOp],
    width: usize,
    core_vars: &'a [usize],
    sink_vars: &'a [usize],
    core_idx: &'a [Option<usize>],
    sink_idx: &'a [Option<usize>],
    never_src_mask: u8,
}

/// Rule 5: Partition of `(zm, pm, eqs)` into 1 shrinking linear/geometric transient leaf
/// (`H' == H` or `H' >= 2*H`) plus certified terminal leaves (`Idempotent` / `LinearMatrix`).
fn try_certify_transient_partition(
    ctx: &UnrollCtx<'_>,
    all_gen: &[PassOut],
    transient: usize,
) -> Option<ConeLeafKind> {
    if all_gen.len() < 2 || all_gen.len() > 6 {
        return None;
    }
    let k = ctx.core_vars.len();
    let mut exits: Vec<CertifiedLeaf> = Vec::with_capacity(all_gen.len());
    let mut trans_leaf: Option<&PassOut> = None;
    for gl in all_gen {
        if let Some(term_kind) = certify_gen_leaf_terminal(ctx, gl) {
            exits.push(CertifiedLeaf {
                cone: gl.cone.clone(),
                kind: term_kind,
            });
        } else if trans_leaf.is_none() {
            trans_leaf = Some(gl);
        } else {
            return None; // More than 1 non-terminal leaf -> bail cleanly.
        }
    }
    let Some(gleaf) = trans_leaf else {
        // Every leaf in `all_gen` is ALREADY terminal! Pick trivial dummy non-matching trans_cone?
        // Even better: emit `TransientMatrix` with empty/impossible trans_cone? No, check `exits`!
        // Actually if EVERY leaf is terminal, dispatch directly through `exits` with `exits` non-empty!
        return Some(ConeLeafKind::TransientMatrix(Box::new(TransientPlan {
            transient,
            trans_cone: Cone::from_masks(k, u8::MAX, u8::MAX),
            exit_ineq: LinExpr::ZERO,
            exit_strict: true,
            dec_expr: LinExpr::ZERO,
            lin_core_delta: SmallVec::new(),
            lin_sink_u: Vec::new(),
            lin_sink_du: Vec::new(),
            geometric: true,
            exits,
        })));
    };
    // Base masks (`zero_mask`, `pos_mask`) must be preserved inside the transient.
    for i in 0..k {
        if (gleaf.cone.zero_mask >> i) & 1 != 0
            && !matches!(gleaf.cone.classify_sign(&gleaf.core[i]), Sign::Zero)
        {
            return None;
        }
        if (gleaf.cone.pos_mask >> i) & 1 != 0
            && !matches!(gleaf.cone.classify_sign(&gleaf.core[i]), Sign::Pos)
        {
            return None;
        }
    }
    let mut failing: SmallVec<[(LinExpr, bool); 4]> = SmallVec::new();
    for &(ineq, strict) in &gleaf.cone.ineqs {
        let next = ineq.compose(&gleaf.core, k)?;
        let s = gleaf.cone.classify_sign(&next);
        let kept = if strict {
            matches!(s, Sign::Pos)
        } else {
            matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg)
        };
        if !kept {
            failing.push((ineq, strict));
        }
    }
    if failing.len() != 1 {
        return None;
    }
    let (exit_ineq, exit_strict) = failing[0];
    let g_next = exit_ineq.compose(&gleaf.core, k)?;
    let dec_expr = exit_ineq
        .sub(&g_next, k)?
        .mask_zeros(gleaf.cone.zero_mask, k);
    if dec_expr.is_zero(k)
        || !matches!(
            gleaf.cone.classify_sign(&dec_expr),
            Sign::Pos | Sign::NonNeg
        )
    {
        return None;
    }
    let h_next = dec_expr.compose(&gleaf.core, k)?;
    let is_linear = gleaf.cone.exprs_equal(&h_next, &dec_expr);
    let is_geo = !is_linear && {
        let h2 = dec_expr.add(&dec_expr, k)?;
        let gap = h_next.sub(&h2, k)?;
        matches!(
            gleaf.cone.classify_sign(&gap),
            Sign::Zero | Sign::Pos | Sign::NonNeg
        )
    };
    if !is_linear && !is_geo {
        return None;
    }
    if let Some(c_h0) = gleaf.cone.with_eq_zero(dec_expr) {
        let s0 = c_h0.classify_sign(&g_next);
        let ok0 = if exit_strict {
            matches!(s0, Sign::Pos)
        } else {
            matches!(s0, Sign::Zero | Sign::Pos | Sign::NonNeg)
        };
        if !ok0 {
            return None;
        }
    }
    if is_geo {
        return Some(ConeLeafKind::TransientMatrix(Box::new(TransientPlan {
            transient,
            trans_cone: gleaf.cone.clone(),
            exit_ineq,
            exit_strict,
            dec_expr,
            lin_core_delta: SmallVec::new(),
            lin_sink_u: Vec::new(),
            lin_sink_du: Vec::new(),
            geometric: true,
            exits,
        })));
    }
    let mut lin_core_delta = SmallVec::new();
    for i in 0..k {
        let d = gleaf.core[i]
            .sub(&LinExpr::unit(i), k)?
            .mask_zeros(gleaf.cone.zero_mask, k);
        if !gleaf.cone.exprs_equal(&d.compose(&gleaf.core, k)?, &d) {
            return None;
        }
        lin_core_delta.push(d);
    }
    let mut lin_sink_u = Vec::with_capacity(gleaf.sinks.len());
    let mut lin_sink_du = Vec::with_capacity(gleaf.sinks.len());
    for s_expr in &gleaf.sinks {
        let u = s_expr.mask_zeros(gleaf.cone.zero_mask, k);
        let du = u
            .compose(&gleaf.core, k)?
            .sub(&u, k)?
            .mask_zeros(gleaf.cone.zero_mask, k);
        if !gleaf.cone.exprs_equal(&du.compose(&gleaf.core, k)?, &du) {
            return None;
        }
        lin_sink_u.push(u);
        lin_sink_du.push(du);
    }
    Some(ConeLeafKind::TransientMatrix(Box::new(TransientPlan {
        transient,
        trans_cone: gleaf.cone.clone(),
        exit_ineq,
        exit_strict,
        dec_expr,
        lin_core_delta,
        lin_sink_u,
        lin_sink_du,
        geometric: false,
        exits,
    })))
}

/// Certify a generic leaf `gl` as terminal (`LinearMatrix` at stride 1, or 1-step `Idempotent`/`LinearMatrix`).
fn certify_gen_leaf_terminal(ctx: &UnrollCtx<'_>, gl: &PassOut) -> Option<ConeLeafKind> {
    let k = ctx.core_vars.len();
    let latched0 = (0..k).fold(0u8, |acc, i| {
        if ((ctx.never_src_mask >> i) & 1 != 0) && ((gl.cone.pos_mask >> i) & 1 != 0) {
            acc | (1 << i)
        } else {
            acc
        }
    });
    let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k)
        .map(|i| {
            if (gl.cone.zero_mask >> i) & 1 != 0 {
                LinExpr::ZERO
            } else {
                LinExpr::unit(i)
            }
        })
        .collect();
    if gl.cone.states_equal_masked(&gl.core, &id_core, latched0) {
        return Some(ConeLeafKind::Idempotent {
            transient: 0,
            latched_mask: latched0,
        });
    }
    if state_enters_cone(&gl.cone, &gl.core, &gl.cone) {
        let mut mc = gl.core.clone();
        let mut ms = gl.sinks.clone();
        for e in mc.iter_mut().chain(ms.iter_mut()) {
            *e = e.mask_zeros(gl.cone.zero_mask, k);
        }
        if let Some(matrix) =
            build_full_nat_matrix(ctx.width, ctx.core_vars, ctx.sink_vars, &mc, &ms)
        {
            return Some(ConeLeafKind::LinearMatrix {
                transient: 0,
                stride: 1,
                matrix,
                odd_matrix: None,
            });
        }
    }
    let mut p2 = Vec::new();
    step_symbolic_ops(
        ctx.ops,
        0,
        0,
        ctx.core_idx,
        ctx.sink_idx,
        gl.cone.clone(),
        gl.core.clone(),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
        &mut p2,
        4,
    )?;
    if !p2.is_empty() {
        let check_all = |target: &[LinExpr], use_pos_mask: bool| -> Option<u8> {
            let mut common = u8::MAX;
            for c2 in &p2 {
                let latched = (0..k).fold(0u8, |acc, i| {
                    if (ctx.never_src_mask >> i) & 1 == 0 {
                        return acc;
                    }
                    let prev_pos = if use_pos_mask {
                        (c2.cone.pos_mask >> i) & 1 != 0
                    } else {
                        matches!(c2.cone.classify_sign(&target[i]), Sign::Pos)
                    };
                    if prev_pos && matches!(c2.cone.classify_sign(&c2.core[i]), Sign::Pos) {
                        acc | (1 << i)
                    } else {
                        acc
                    }
                });
                if !c2.cone.states_equal_masked(&c2.core, target, latched) {
                    return None;
                }
                common &= latched;
            }
            Some(common)
        };
        if let Some(latched_mask) = check_all(&gl.core, false) {
            return Some(ConeLeafKind::Idempotent {
                transient: 1,
                latched_mask,
            });
        }
        if let Some(latched_mask) = check_all(&id_core, true) {
            return Some(ConeLeafKind::Periodic {
                transient: 0,
                period: 2,
                latched_mask,
            });
        }
    }
    if p2.len() == 1 {
        let c2 = &p2[0];
        let (zm, pm) = state_sign_masks(&c2.cone, &c2.core, k);
        let sub_gen = build_generic_pass(ctx, zm, pm, &[], 6)?;
        if let Some(lk) = sub_gen.iter().find_map(|sg| {
            is_self_invariant_nonneg(sg, k)
                .then(|| {
                    try_certify_linear_leaf_prechecked(
                        ctx.width,
                        ctx.core_vars,
                        ctx.sink_vars,
                        &c2.cone,
                        &c2.core,
                        sg,
                        2,
                        1,
                        true,
                    )
                })
                .flatten()
        }) {
            return Some(lk);
        }
        let latched2 = ctx.never_src_mask & pm;
        if let Some(ek) =
            try_certify_euclidean(ctx.core_vars, ctx.sink_vars, zm, latched2, &sub_gen, 2)
        {
            return Some(ek);
        }
    }
    None
}

/// Rule 4: 1-Euclidean modulo reduction + reflection / absorption from generic pass leaves.
fn try_certify_euclidean(
    core_vars: &[usize],
    sink_vars: &[usize],
    z_mask: u8,
    latched_mask: u8,
    gen_leaves: &[PassOut],
    transient: usize,
) -> Option<ConeLeafKind> {
    let k = core_vars.len();
    if gen_leaves.len() < 2 || gen_leaves.len() > 6 {
        return None;
    }
    for c_local in 0..k {
        if (z_mask >> c_local) & 1 != 0 || (latched_mask >> c_local) & 1 != 0 {
            continue;
        }
        let others_inv = gen_leaves.iter().all(|gl| {
            (0..k)
                .filter(|&j| j != c_local && ((latched_mask >> j) & 1 == 0))
                .all(|j| gl.cone.exprs_equal(&gl.core[j], &LinExpr::unit(j)))
        });
        if !others_inv {
            continue;
        }
        let mut found_high: Option<(&PassOut, LinExpr, u64)> = None;
        let mut ok = true;
        for gl in gen_leaves {
            let diff = LinExpr::unit(c_local).sub(&gl.core[c_local], k)?;
            let diff_m = diff.mask_zeros(gl.cone.zero_mask, k);
            if diff_m.is_zero(k) {
                continue;
            }
            if diff_m.c[c_local] == 0
                && diff_m.c[..k]
                    .iter()
                    .enumerate()
                    .all(|(j, &v)| v >= 0 && (v == 0 || ((latched_mask >> j) & 1 == 0)))
            {
                let norm = diff_m.normalize(k);
                let mut g = 0u64;
                for &v in &diff_m.c[..k] {
                    g = gcd_u64(g, v.unsigned_abs());
                }
                let alpha = g;
                if alpha == 0 {
                    ok = false;
                    break;
                }
                if let Some((_, prev_mod, prev_a)) = found_high {
                    if prev_mod != norm || prev_a != alpha {
                        ok = false;
                        break;
                    }
                } else {
                    found_high = Some((gl, norm, alpha));
                }
            }
        }
        let Some((high_leaf, modulus, alpha)) = found_high.filter(|_| ok) else {
            continue;
        };
        let mut step_expr = LinExpr::ZERO;
        let alpha_i64 = i64::try_from(alpha).ok()?;
        for i in 0..k {
            step_expr.c[i] = modulus.c[i].checked_mul(alpha_i64)?;
        }
        let mut low_valid = true;
        for gl in gen_leaves {
            let dc = LinExpr::unit(c_local).sub(&gl.core[c_local], k)?;
            if gl.cone.exprs_equal(&dc, &step_expr) {
                let sinks_same = gl.sinks.len() == high_leaf.sinks.len()
                    && gl
                        .sinks
                        .iter()
                        .zip(&high_leaf.sinks)
                        .all(|(a, b)| gl.cone.exprs_equal(a, b));
                let latched_same = (0..k).all(|j| {
                    ((latched_mask >> j) & 1 == 0)
                        || gl.cone.exprs_equal(&gl.core[j], &high_leaf.core[j])
                });
                if !sinks_same || !latched_same {
                    low_valid = false;
                    break;
                }
                continue;
            }
            let gap = step_expr.sub(&LinExpr::unit(c_local), k)?;
            if !matches!(
                gl.cone.classify_sign(&gap),
                Sign::Zero | Sign::Pos | Sign::NonNeg
            ) {
                low_valid = false;
                break;
            }
            let is_fixed = gl
                .cone
                .exprs_equal(&gl.core[c_local], &LinExpr::unit(c_local));
            let is_zero = gl.cone.exprs_equal(&gl.core[c_local], &LinExpr::ZERO);
            let is_reflect = alpha == 1
                && modulus
                    .sub(&LinExpr::unit(c_local), k)
                    .is_some_and(|ref_e| gl.cone.exprs_equal(&gl.core[c_local], &ref_e));
            if !(is_fixed || is_zero || is_reflect) {
                low_valid = false;
                break;
            }
        }
        if !low_valid {
            continue;
        }
        let mut acc_vars = Vec::with_capacity(sink_vars.len() + 2);
        let mut acc_exprs: Vec<LinExpr> = Vec::with_capacity(sink_vars.len() + 2);
        for (si, &sv) in sink_vars.iter().enumerate() {
            acc_vars.push(sv);
            acc_exprs.push(high_leaf.sinks[si]);
        }
        for (ci, &cv) in core_vars.iter().enumerate().take(k) {
            if (latched_mask >> ci) & 1 != 0 {
                acc_vars.push(cv);
                acc_exprs.push(high_leaf.core[ci].sub(&LinExpr::unit(ci), k)?);
            }
        }
        let mut acc_high_u = Vec::with_capacity(acc_vars.len());
        let mut acc_high_v = Vec::with_capacity(acc_vars.len());
        let mut acc_ok = true;
        for expr in acc_exprs {
            let sm = expr.mask_zeros(high_leaf.cone.zero_mask, k);
            let vc = sm.c[c_local];
            if vc < 0 {
                acc_ok = false;
                break;
            }
            let mut u = sm;
            u.c[c_local] = 0;
            if u.c[..k]
                .iter()
                .enumerate()
                .any(|(j, &x)| x < 0 || (x > 0 && ((latched_mask >> j) & 1 != 0)))
            {
                acc_ok = false;
                break;
            }
            acc_high_u.push(u);
            acc_high_v.push(vc as u128);
        }
        if !acc_ok {
            continue;
        }
        return Some(ConeLeafKind::EuclideanReflect {
            transient,
            c_local,
            latched_mask,
            modulus,
            alpha,
            acc_vars,
            acc_high_u,
            acc_high_v,
        });
    }
    None
}

fn build_generic_pass(
    ctx: &UnrollCtx<'_>,
    zm: u8,
    pm: u8,
    eq_pairs: &[(usize, usize)],
    max_leaves: usize,
) -> Option<Vec<PassOut>> {
    let k = ctx.core_vars.len();
    let g_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k)
        .map(|i| {
            if (zm >> i) & 1 != 0 {
                LinExpr::ZERO
            } else {
                LinExpr::unit(i)
            }
        })
        .collect();
    let mut g_out = Vec::new();
    step_symbolic_ops(
        ctx.ops,
        0,
        0,
        ctx.core_idx,
        ctx.sink_idx,
        Cone::from_masks_and_eqs(k, zm, pm, eq_pairs),
        g_core,
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
        &mut g_out,
        max_leaves,
    )?;
    Some(g_out)
}

fn build_odd_stride2_matrix(
    ctx: &UnrollCtx<'_>,
    o1: &PassOut,
    gleaf: &PassOut,
) -> Option<NatMatrix> {
    let k = ctx.core_vars.len();
    let (zm1, pm1) = state_sign_masks(&gleaf.cone, &o1.core, k);
    let p1_next = build_generic_pass(ctx, zm1, pm1, &[], 8)?;
    let l1 = p1_next
        .iter()
        .find(|cand| state_enters_cone(&gleaf.cone, &o1.core, &cand.cone))?;
    let (zm0, zm_odd) = (gleaf.cone.zero_mask, l1.cone.zero_mask);
    let o1_c: SmallVec<[LinExpr; MAX_CORE_VARS]> =
        o1.core.iter().map(|e| e.mask_zeros(zm0, k)).collect();
    let o1_s: Vec<LinExpr> = o1.sinks.iter().map(|e| e.mask_zeros(zm0, k)).collect();
    let l1_c: SmallVec<[LinExpr; MAX_CORE_VARS]> =
        l1.core.iter().map(|e| e.mask_zeros(zm_odd, k)).collect();
    let l1_s: Vec<LinExpr> = l1.sinks.iter().map(|e| e.mask_zeros(zm_odd, k)).collect();
    for i in 0..k {
        let comp = l1_c[i].compose(&o1_c, k)?.mask_zeros(zm0, k);
        if !gleaf.cone.exprs_equal(&comp, &gleaf.core[i]) {
            return None;
        }
    }
    for si in 0..ctx.sink_vars.len() {
        let comp = o1_s[si]
            .add(&l1_s[si].compose(&o1_c, k)?, k)?
            .mask_zeros(zm0, k);
        if !gleaf.cone.exprs_equal(&comp, &gleaf.sinks[si]) {
            return None;
        }
    }
    let odd_c: SmallVec<[LinExpr; MAX_CORE_VARS]> = o1_c
        .iter()
        .map(|e| Some(e.compose(&l1_c, k)?.mask_zeros(zm_odd, k)))
        .collect::<Option<_>>()?;
    let odd_s: Vec<LinExpr> = (0..ctx.sink_vars.len())
        .map(|si| {
            Some(
                l1_s[si]
                    .add(&o1_s[si].compose(&l1_c, k)?, k)?
                    .mask_zeros(zm_odd, k),
            )
        })
        .collect::<Option<_>>()?;
    build_full_nat_matrix(ctx.width, ctx.core_vars, ctx.sink_vars, &odd_c, &odd_s)
}

/// Compile an exact symbolic cone-unrolling plan for a read-only-guard-free flat L0 branch.
#[must_use]
pub fn compile_cone_branch_plan(ops: &[CompactOp], width: usize) -> Option<ConeBranchPlan> {
    compile_cone_branch_plan_budgeted(ops, width, MAX_CONES, true)
}

pub(super) fn compile_cone_branch_plan_budgeted(
    ops: &[CompactOp],
    width: usize,
    max_cones: usize,
    build_matrices: bool,
) -> Option<ConeBranchPlan> {
    if ops.is_empty() || width == 0 || work_budget_exhausted() {
        return None;
    }
    let (core_vars, sink_vars, never_src_mask) = split_core_and_sinks(ops, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_CORE_VARS {
        return None;
    }
    let (core_idx, sink_idx) = build_var_indices(width, &core_vars, &sink_vars);
    let ctx = UnrollCtx {
        ops,
        width,
        core_vars: &core_vars,
        sink_vars: &sink_vars,
        core_idx: &core_idx,
        sink_idx: &sink_idx,
        never_src_mask,
    };

    struct ActiveLeaf {
        cone: Cone,
        hist: Vec<SmallVec<[LinExpr; MAX_CORE_VARS]>>,
    }

    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut active = vec![ActiveLeaf {
        cone: Cone::all(k),
        hist: vec![init_core],
    }];
    let mut certified: Vec<CertifiedLeaf> = Vec::new();
    type GenKey = (u8, u8, SmallVec<[(usize, usize); 3]>);
    struct GenEntry {
        leaves: Vec<PassOut>,
        self_inv: SmallVec<[usize; 4]>,
    }
    let wrap_gen = |leaves: Vec<PassOut>| -> GenEntry {
        let self_inv = leaves
            .iter()
            .enumerate()
            .filter(|(_, gl)| is_self_invariant_nonneg(gl, k))
            .map(|(idx, _)| idx)
            .collect();
        GenEntry { leaves, self_inv }
    };
    struct Gen2Entry {
        leaves: Vec<(PassOut, PassOut)>,
        self_inv: SmallVec<[usize; 4]>,
    }
    let mut gen_cache: FxHashMap<GenKey, Option<GenEntry>> = FxHashMap::default();
    let mut part_cache: FxHashMap<(GenKey, u8), Option<ConeLeafKind>> = FxHashMap::default();
    let mut gen2_cache: FxHashMap<(u8, u8), Option<Gen2Entry>> = FxHashMap::default();

    for t in 1..=(MAX_UNROLL_PASSES + 1) {
        let mut next_active = Vec::new();
        for leaf in active {
            let cur_core = leaf.hist.last().unwrap().clone();
            let mut stepped = Vec::new();
            step_symbolic_ops(
                ops,
                0,
                0,
                &core_idx,
                &sink_idx,
                leaf.cone,
                cur_core,
                vec![LinExpr::ZERO; sink_vars.len()],
                &mut stepped,
                max_cones
                    .saturating_sub(certified.len() + next_active.len())
                    .max(1),
            )?;
            for out in stepped {
                if work_budget_exhausted() {
                    return None;
                }
                let (zm, pm) = state_sign_masks(&out.cone, &out.core, k);
                let latched_now = never_src_mask & pm;

                // Rule 1 & Rule 2: Idempotence or Periodic Orbit.
                if let Some((k_pre, latched_mask)) =
                    find_hist_periodic(&out.cone, &out.core, &leaf.hist, k, latched_now)
                {
                    let period = t - k_pre;
                    let kind = if period == 1 {
                        ConeLeafKind::Idempotent {
                            transient: k_pre,
                            latched_mask,
                        }
                    } else {
                        ConeLeafKind::Periodic {
                            transient: k_pre,
                            period,
                            latched_mask,
                        }
                    };
                    certified.push(CertifiedLeaf {
                        cone: out.cone,
                        kind,
                    });
                    continue;
                }

                // Rules 3, 4, 5 for `t <= MAX_UNROLL_PASSES`.
                if t <= MAX_UNROLL_PASSES {
                    let eqs = find_eq_pairs(&out.cone, &out.core, zm, k);
                    let mut try_gen = |zm_q: u8, pm_q: u8, eq_q: SmallVec<[(usize, usize); 3]>| {
                        let gkey: GenKey = (zm_q, pm_q, eq_q.clone());
                        let entry = gen_cache
                            .entry(gkey.clone())
                            .or_insert_with(|| {
                                build_generic_pass(&ctx, zm_q, pm_q, &eq_q, 8).map(&wrap_gen)
                            })
                            .as_ref()?;
                        if let Some(lk) = entry.self_inv.iter().find_map(|&idx| {
                            try_certify_linear_leaf_prechecked(
                                width,
                                &core_vars,
                                &sink_vars,
                                &out.cone,
                                &out.core,
                                &entry.leaves[idx],
                                t,
                                1,
                                build_matrices,
                            )
                        }) {
                            return Some(lk);
                        }
                        let mut res = part_cache
                            .entry((gkey, latched_now))
                            .or_insert_with(|| {
                                try_certify_euclidean(
                                    &core_vars,
                                    &sink_vars,
                                    zm_q,
                                    latched_now,
                                    &entry.leaves,
                                    0,
                                )
                                .or_else(|| try_certify_transient_partition(&ctx, &entry.leaves, 0))
                            })
                            .clone()?;
                        match &mut res {
                            ConeLeafKind::EuclideanReflect { transient, .. } => *transient = t,
                            ConeLeafKind::TransientMatrix(tp) => tp.transient = t,
                            _ => {}
                        }
                        Some(res)
                    };
                    if let Some(kind) = try_gen(zm, pm, eqs.clone())
                        .or_else(|| {
                            (!eqs.is_empty())
                                .then(|| try_gen(zm, pm, SmallVec::new()))
                                .flatten()
                        })
                        .or_else(|| {
                            (pm != latched_now)
                                .then(|| try_gen(zm, latched_now, eqs.clone()))
                                .flatten()
                        })
                        .or_else(|| {
                            (pm != latched_now && !eqs.is_empty())
                                .then(|| try_gen(zm, latched_now, SmallVec::new()))
                                .flatten()
                        })
                    {
                        certified.push(CertifiedLeaf {
                            cone: out.cone,
                            kind,
                        });
                        continue;
                    }
                    // Rule 3b: Period-2 invariant linear cone (`F^2 = M2`).
                    if t <= 2 {
                        let gl2 = gen2_cache
                            .entry((zm, pm))
                            .or_insert_with(|| {
                                let p1 = build_generic_pass(&ctx, zm, pm, &[], 4)?;
                                let mut pairs: Vec<(PassOut, PassOut)> = Vec::new();
                                for o1 in p1 {
                                    let mut sub = Vec::new();
                                    step_symbolic_ops(
                                        ops,
                                        0,
                                        0,
                                        &core_idx,
                                        &sink_idx,
                                        o1.cone.clone(),
                                        o1.core.clone(),
                                        o1.sinks.clone(),
                                        &mut sub,
                                        8,
                                    )?;
                                    for o2 in sub {
                                        pairs.push((
                                            PassOut {
                                                cone: o1.cone.clone(),
                                                core: o1.core.clone(),
                                                sinks: o1.sinks.clone(),
                                            },
                                            o2,
                                        ));
                                    }
                                }
                                let self_inv = pairs
                                    .iter()
                                    .enumerate()
                                    .filter(|(_, (_, gl))| is_self_invariant_nonneg(gl, k))
                                    .map(|(idx, _)| idx)
                                    .collect();
                                Some(Gen2Entry {
                                    leaves: pairs,
                                    self_inv,
                                })
                            })
                            .as_ref();
                        if let Some(lin2) = gl2.and_then(|entry| {
                            entry.self_inv.iter().find_map(|&idx| {
                                let (o1, o2) = &entry.leaves[idx];
                                let mut lk = try_certify_linear_leaf_prechecked(
                                    width,
                                    &core_vars,
                                    &sink_vars,
                                    &out.cone,
                                    &out.core,
                                    o2,
                                    t,
                                    2,
                                    build_matrices,
                                )?;
                                if build_matrices {
                                    if let ConeLeafKind::LinearMatrix {
                                        ref mut odd_matrix, ..
                                    } = lk
                                    {
                                        *odd_matrix = build_odd_stride2_matrix(&ctx, o1, o2);
                                    }
                                }
                                Some(lk)
                            })
                        }) {
                            certified.push(CertifiedLeaf {
                                cone: out.cone,
                                kind: lin2,
                            });
                            continue;
                        }
                    }
                }
                if t > MAX_UNROLL_PASSES {
                    return None;
                }
                let mut hist = leaf.hist.clone();
                hist.push(out.core);
                next_active.push(ActiveLeaf {
                    cone: out.cone,
                    hist,
                });
                if certified.len() + next_active.len() > max_cones || work_budget_exhausted() {
                    return None;
                }
            }
        }
        active = next_active;
        if active.is_empty() {
            return Some(ConeBranchPlan {
                core_vars,
                sink_vars,
                leaves: certified,
            });
        }
    }
    None
}
