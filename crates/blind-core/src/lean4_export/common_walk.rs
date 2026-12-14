//! Shared symbolic branch walkers (`PastCone` & pass-linear) for Lean 4 proof emission.

use blind_bigint::SignedInt;
use blind_ir::past::{cone_subsumes, PastCone, PastExpr, MAX_PAST_VARS};
use blind_ir::CompactOp;
use core::fmt::Write;

use super::{
    and_omega, and_omega_strict, and_tac, dedup_guards, op_branch_eq_prop_all, wrap_disj, OpBranch,
};

/// Classification of a symbolic leaf in backward-basin Lean 4 emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PastLeafStatus {
    Infeasible,
    Subsumed(usize),
    Fallback,
}

/// Callback emitting leaf proof obligations at the end of a `PastCone` branch walk.
pub(crate) type PastLeafEmitFn<'a> =
    dyn Fn(&mut String, &PastCone, &[PastExpr; MAX_PAST_VARS], usize) + 'a;

/// Identity valuation `vals[i] = x_i` for `0..width`.
pub(crate) fn identity_past_vals(width: usize) -> [PastExpr; MAX_PAST_VARS] {
    let mut vals = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in vals.iter_mut().enumerate().take(width) {
        *slot = PastExpr::unit(i);
    }
    vals
}

/// Apply a single-source firing (`s0 -> targets`) to symbolic `PastExpr` state.
pub(crate) fn apply_fire_one_vals(
    vals: &[PastExpr; MAX_PAST_VARS],
    op: &CompactOp,
    s0: usize,
    width: usize,
) -> Option<[PastExpr; MAX_PAST_VARS]> {
    let mut next = *vals;
    let amt = next[s0];
    next[s0] = PastExpr::ZERO;
    for &t in op.target_slice() {
        next[t as usize] = next[t as usize].add(&amt, width)?;
    }
    Some(next)
}

/// Apply a 2-source delta firing (`s_min <= s_rem`) to symbolic `PastExpr` state.
pub(crate) fn apply_fire_delta_vals(
    vals: &[PastExpr; MAX_PAST_VARS],
    op: &CompactOp,
    s_min: usize,
    s_rem: usize,
    width: usize,
) -> Option<[PastExpr; MAX_PAST_VARS]> {
    let mut next = *vals;
    let amt = next[s_min];
    next[s_min] = PastExpr::ZERO;
    next[s_rem] = next[s_rem].sub(&amt, width)?;
    for &t in op.target_slice() {
        next[t as usize] = next[t as usize].add(&amt, width)?;
    }
    Some(next)
}

/// Pull back linear expression `u` through valuation `vals` over `0..width`.
pub(crate) fn compose_past_expr(
    u: &PastExpr,
    vals: &[PastExpr; MAX_PAST_VARS],
    width: usize,
) -> Option<PastExpr> {
    let mut acc = PastExpr::ZERO;
    for (v, &expr) in vals.iter().enumerate().take(width) {
        if u.c[v] != 0 {
            acc = acc.add_scaled(&expr, u.c[v], width)?;
        }
    }
    Some(acc)
}

/// Classify a backward-basin leaf by pulling `post_cone` through `vals` into `pre_cone`.
pub(crate) fn classify_past_leaf(
    post_cone: &PastCone,
    pre_cone: &PastCone,
    vals: &[PastExpr; MAX_PAST_VARS],
    basin_cones: &[PastCone],
) -> PastLeafStatus {
    let k = post_cone.k;
    let mut acc = pre_cone.clone();
    for (v, &expr) in vals.iter().enumerate().take(k) {
        if (post_cone.zero_mask >> v) & 1 != 0 {
            match acc.with_eq_zero(expr) {
                Ok(Some(next)) => acc = next,
                Ok(None) => return PastLeafStatus::Infeasible,
                Err(_) => return PastLeafStatus::Fallback,
            }
        }
        if (post_cone.pos_mask >> v) & 1 != 0 {
            match acc.with_ineq(expr, true) {
                Ok(Some(next)) => acc = next,
                Ok(None) => return PastLeafStatus::Infeasible,
                Err(_) => return PastLeafStatus::Fallback,
            }
        }
    }
    for &(u, strict) in &post_cone.ineqs {
        let Some(pulled) = compose_past_expr(&u, vals, k) else {
            return PastLeafStatus::Fallback;
        };
        match acc.with_ineq(pulled, strict) {
            Ok(Some(next)) => acc = next,
            Ok(None) => return PastLeafStatus::Infeasible,
            Err(_) => return PastLeafStatus::Fallback,
        }
    }
    basin_cones
        .iter()
        .position(|c| cone_subsumes(c, &acc))
        .map_or(PastLeafStatus::Fallback, PastLeafStatus::Subsumed)
}

/// Emit the standard backward-basin leaf proof closing `inBasin st` from `hpost : basinCone{q} ...`.
pub(crate) fn emit_basin_leaf(
    s: &mut String,
    q: usize,
    pre_cone: &PastCone,
    vals: &[PastExpr; MAX_PAST_VARS],
    basin_cones: &[PastCone],
    cone_lens: &[usize],
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    let n_cones = basin_cones.len();
    let _ = writeln!(s, "{ind}simp only [basinCone{q}] at hpost");
    match classify_past_leaf(&basin_cones[q], pre_cone, vals, basin_cones) {
        PastLeafStatus::Infeasible => {
            let _ = writeln!(s, "{ind}omega");
        }
        PastLeafStatus::Subsumed(tgt) => {
            let prf = format!(
                "by simp only [basinCone{tgt}]; {}",
                and_omega(cone_lens[tgt])
            );
            let _ = writeln!(
                s,
                "{ind}unfold inBasin\n{ind}exact {}",
                wrap_disj(&prf, tgt, n_cones)
            );
        }
        PastLeafStatus::Fallback => {
            let mut arms = vec!["(omega)".to_string()];
            for (tgt, &len) in cone_lens.iter().enumerate() {
                let prf = format!("by simp only [basinCone{tgt}]; {}", and_omega(len));
                arms.push(format!(
                    "(unfold inBasin; exact {})",
                    wrap_disj(&prf, tgt, n_cones)
                ));
            }
            let _ = writeln!(s, "{ind}first | {}", arms.join(" | "));
        }
    }
}

struct PastWalkCtx<'a> {
    ops: &'a [(usize, CompactOp)],
    width: usize,
    leaf_fn: &'a PastLeafEmitFn<'a>,
}

impl PastWalkCtx<'_> {
    fn walk(
        &self,
        s: &mut String,
        idx: usize,
        gp: usize,
        pre_cone: &PastCone,
        vals: [PastExpr; MAX_PAST_VARS],
        ind_n: usize,
    ) {
        let ind = " ".repeat(ind_n);
        if idx == self.ops.len() {
            (self.leaf_fn)(s, pre_cone, &vals, ind_n);
            return;
        }
        let (op_id, op) = self.ops[idx];
        let guards = dedup_guards(&op);
        let prev = if idx == 0 {
            "st".into()
        } else {
            format!("s{idx}")
        };
        let next = format!("s{}", idx + 1);
        if gp == 0 {
            let _ = writeln!(s, "{ind}unfold stepOp{op_id} at h{idx}");
        }
        let rfl_tac = and_tac(self.width, "rfl", "rfl");
        let finish = |s: &mut String,
                      pad: &str,
                      br: OpBranch,
                      nc: &PastCone,
                      nv: [PastExpr; MAX_PAST_VARS],
                      ni: usize| {
            let eqs = op_branch_eq_prop_all(&op, self.width, &prev, &next, br);
            let _ = writeln!(
                s,
                "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {rfl_tac}\n{pad}clear h{idx}"
            );
            self.walk(s, idx + 1, 0, nc, nv, ni);
        };

        if gp < guards.len() {
            let g = guards[gp];
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            match pre_cone.with_ineq(vals[g], true) {
                Ok(None) => {
                    let _ = writeln!(s, "{ind}  omega");
                }
                Ok(Some(c)) => self.walk(s, idx, gp + 1, &c, vals, ind_n + 2),
                Err(_) => self.walk(s, idx, gp + 1, pre_cone, vals, ind_n + 2),
            }
            let _ = writeln!(s, "{ind}·");
            let pad = format!("{ind}  ");
            match pre_cone.with_eq_zero(vals[g]) {
                Ok(None) => {
                    let _ = writeln!(s, "{ind}  omega");
                }
                Ok(Some(c)) => finish(s, &pad, OpBranch::Unchanged, &c, vals, ind_n + 2),
                Err(_) => finish(s, &pad, OpBranch::Unchanged, pre_cone, vals, ind_n + 2),
            }
            return;
        }

        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s0 = op.sources[0] as usize;
            let nv = apply_fire_one_vals(&vals, &op, s0, self.width).unwrap_or(vals);
            finish(s, &ind, OpBranch::FireOne(s0), pre_cone, nv, ind_n);
            return;
        }

        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let diff = vals[b].sub(&vals[a], self.width);
        let _ = writeln!(s, "{ind}split at h{idx}");
        let arms = [
            (a, b, diff.map(|d| pre_cone.with_ineq(d, false))),
            (
                b,
                a,
                diff.and_then(|d| d.neg(self.width))
                    .map(|nd| pre_cone.with_ineq(nd, true)),
            ),
        ];
        let pad = format!("{ind}  ");
        for (sm, bg, res) in arms {
            let _ = writeln!(s, "{ind}·");
            match res {
                Some(Ok(None)) => {
                    let _ = writeln!(s, "{ind}  omega");
                }
                Some(Ok(Some(c))) => {
                    let nv = apply_fire_delta_vals(&vals, &op, sm, bg, self.width).unwrap_or(vals);
                    finish(s, &pad, OpBranch::FireDelta(sm, bg), &c, nv, ind_n + 2);
                }
                _ => {
                    let nv = apply_fire_delta_vals(&vals, &op, sm, bg, self.width).unwrap_or(vals);
                    finish(
                        s,
                        &pad,
                        OpBranch::FireDelta(sm, bg),
                        pre_cone,
                        nv,
                        ind_n + 2,
                    );
                }
            }
        }
    }
}

/// Symbolic `PastCone` branch walker emitting `unfold stepOp{op_id}`, `split at h{idx}`,
/// `have h{idx}_eq`, and pruning infeasible branches with `omega`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_past_cone_branch(
    s: &mut String,
    ops: &[(usize, CompactOp)],
    width: usize,
    idx: usize,
    gp: usize,
    pre_cone: &PastCone,
    vals: [PastExpr; MAX_PAST_VARS],
    ind_n: usize,
    leaf_fn: &PastLeafEmitFn<'_>,
) {
    PastWalkCtx {
        ops,
        width,
        leaf_fn,
    }
    .walk(s, idx, gp, pre_cone, vals, ind_n);
}

// ============================================================================
// Shared Pass-Linear Symbolic Branch Walker
// ============================================================================

/// Apply a single symbolic linear op update (`sm` drained, optional `bg` decremented, `tgts` added).
pub(crate) fn apply_sym_linear(
    exprs: &[Vec<SignedInt>],
    sm: usize,
    bg: Option<usize>,
    tgts: &[u32],
) -> Vec<Vec<SignedInt>> {
    let mut nx = exprs.to_vec();
    let amt = core::mem::replace(&mut nx[sm], vec![SignedInt::ZERO; exprs.len()]);
    if let Some(b) = bg {
        for (d, a) in nx[b].iter_mut().zip(&amt) {
            *d = d.sub_ref(a);
        }
    }
    for &t in tgts {
        for (d, a) in nx[t as usize].iter_mut().zip(&amt) {
            *d = d.add_ref(a);
        }
    }
    nx
}

struct LinearWalkCtx<'a> {
    ops: &'a [CompactOp],
    width: usize,
    pred: &'a str,
    n_ineqs: usize,
    strict_leaf: bool,
}

impl LinearWalkCtx<'_> {
    fn walk(&self, s: &mut String, idx: usize, gp: usize, exprs: &[Vec<SignedInt>], ind_n: usize) {
        let ind = " ".repeat(ind_n);
        if idx == self.ops.len() {
            let closer = if self.strict_leaf {
                and_omega_strict(self.n_ineqs)
            } else {
                and_omega(self.n_ineqs)
            };
            let _ = writeln!(s, "{ind}simp only [{}]\n{ind}{closer}", self.pred);
            return;
        }
        let (op, guards) = (&self.ops[idx], dedup_guards(&self.ops[idx]));
        let (prev, next) = (
            if idx == 0 {
                "st".into()
            } else {
                format!("s{idx}")
            },
            format!("s{}", idx + 1),
        );
        if gp == 0 {
            let _ = writeln!(s, "{ind}unfold stepOp{idx} at h{idx}");
        }
        let finish = |s: &mut String, pad: &str, br: OpBranch, nx: &[Vec<SignedInt>], ni: usize| {
            let eqs = op_branch_eq_prop_all(op, self.width, &prev, &next, br);
            let _ = writeln!(
                s,
                "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}",
                and_tac(self.width, "rfl", "rfl")
            );
            self.walk(s, idx + 1, 0, nx, ni);
        };
        if gp < guards.len() {
            let all_np = exprs[guards[gp]].iter().all(|x| !x.is_positive());
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            if all_np {
                let _ = writeln!(s, "{ind}  omega");
            } else {
                self.walk(s, idx, gp + 1, exprs, ind_n + 2);
            }
            let _ = writeln!(s, "{ind}·");
            finish(
                s,
                &format!("{ind}  "),
                OpBranch::Unchanged,
                exprs,
                ind_n + 2,
            );
            return;
        }
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s0 = op.sources[0] as usize;
            finish(
                s,
                &ind,
                OpBranch::FireOne(s0),
                &apply_sym_linear(exprs, s0, None, op.target_slice()),
                ind_n,
            );
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let ba_nonneg = exprs[b]
                .iter()
                .zip(&exprs[a])
                .all(|(x, y)| !x.sub_ref(y).is_negative());
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            finish(
                s,
                &format!("{ind}  "),
                OpBranch::FireDelta(a, b),
                &apply_sym_linear(exprs, a, Some(b), op.target_slice()),
                ind_n + 2,
            );
            let _ = writeln!(s, "{ind}·");
            if ba_nonneg {
                let _ = writeln!(s, "{ind}  omega");
            } else {
                finish(
                    s,
                    &format!("{ind}  "),
                    OpBranch::FireDelta(b, a),
                    &apply_sym_linear(exprs, b, Some(a), op.target_slice()),
                    ind_n + 2,
                );
            }
        }
    }
}

/// Symbolic pass-linear branch walker shared between `lean4_export/parametric.rs` and
/// `l0/pass_polyhedron_export.rs`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_linear_step_branch(
    s: &mut String,
    ops: &[CompactOp],
    width: usize,
    idx: usize,
    gp: usize,
    exprs: &[Vec<SignedInt>],
    pred: &str,
    n_ineqs: usize,
    strict_leaf: bool,
    ind_n: usize,
) {
    LinearWalkCtx {
        ops,
        width,
        pred,
        n_ineqs,
        strict_leaf,
    }
    .walk(s, idx, gp, exprs, ind_n);
}
