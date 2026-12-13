//! Parametric Global Lean 4.36.0 & `QF_LIA` SMT-LIB2 Proof Exporters for `PhaseAtlas` (Wave 71).
//!
//! Emits:
//! - Kernel-checkable Lean 4.36.0 (no Mathlib, no axioms, no `native_decide`) proving:
//!   `theorem phase_region_never_halts (s0 : State) (h0 : InPhaseRegion s0) : ∀ t : Nat, (runSteps t s0).x{sv} > 0`
//! - Quantifier-free `QF_LIA` SMT-LIB2 with 3 `(push 1) ... (check-sat) (pop 1)` VCs
//!   (Region Inclusion, Inductive Invariance, Safety — all `unsat` in Z3).

use core::fmt::Write;

use blind_cone::mixed::MixedSign;
use blind_ir::past::{
    compute_backward_basin, cone_subsumes, PastCone, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS,
};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use crate::l0::past_basin::{BACKWARD_BASIN_MAX_CONES, BACKWARD_BASIN_MAX_DEPTH};
use crate::l0::phase_atlas::{past_cones_disjoint, PhaseRegion};
use crate::proof_cert::valid_proof_ops;

#[path = "phase_atlas_export_smt2.rs"]
mod smt2;
pub use smt2::emit_smt2_phase_atlas_region;

#[derive(Clone, Copy)]
enum OpBranch {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
}

pub(super) enum RegionProofPlan {
    InductiveCone {
        inv: Box<PastCone>,
        same_as_region: bool,
    },
    BackwardBasinComplement {
        basin_cones: Vec<PastCone>,
        root_idx: usize,
    },
}

pub(super) fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::new();
    for &g in op.guard_slice() {
        if !out.contains(&(g as usize)) {
            out.push(g as usize);
        }
    }
    out
}

pub(super) fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() {
        if (t as usize) < width {
            m[t as usize] += 1;
        }
    }
    m
}

fn identity_past_vals(width: usize) -> [PastExpr; MAX_PAST_VARS] {
    let mut vals = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in vals.iter_mut().enumerate().take(width) {
        *slot = PastExpr::unit(i);
    }
    vals
}

fn apply_fire_one_vals(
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

fn apply_fire_delta_vals(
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

fn compose_past_expr(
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

fn collect_pass_leaves(
    ops: &[CompactOp],
    width: usize,
    pre_cone: &PastCone,
    max_leaves: usize,
) -> Option<Vec<(PastCone, [PastExpr; MAX_PAST_VARS])>> {
    #[allow(clippy::too_many_arguments)]
    fn rec(
        ops: &[CompactOp],
        width: usize,
        idx: usize,
        gp: usize,
        cone: &PastCone,
        vals: [PastExpr; MAX_PAST_VARS],
        out: &mut Vec<(PastCone, [PastExpr; MAX_PAST_VARS])>,
        max_leaves: usize,
    ) -> Option<()> {
        if out.len() > max_leaves {
            return None;
        }
        if idx == ops.len() {
            out.push((cone.clone(), vals));
            return Some(());
        }
        let (op, guards) = (&ops[idx], dedup_guards(&ops[idx]));
        if gp < guards.len() {
            let g = guards[gp];
            match cone.with_ineq(vals[g], true) {
                Ok(Some(c)) => rec(ops, width, idx, gp + 1, &c, vals, out, max_leaves)?,
                Ok(None) => {}
                Err(_) => return None,
            }
            match cone.with_eq_zero(vals[g]) {
                Ok(Some(c)) => rec(ops, width, idx + 1, 0, &c, vals, out, max_leaves)?,
                Ok(None) => {}
                Err(_) => return None,
            }
            return Some(());
        }
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s0 = op.sources[0] as usize;
            let nv = apply_fire_one_vals(&vals, op, s0, width)?;
            return rec(ops, width, idx + 1, 0, cone, nv, out, max_leaves);
        }
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let diff = vals[b].sub(&vals[a], width)?;
        match cone.with_ineq(diff, false) {
            Ok(Some(c)) => {
                let nv = apply_fire_delta_vals(&vals, op, a, b, width)?;
                rec(ops, width, idx + 1, 0, &c, nv, out, max_leaves)?;
            }
            Ok(None) => {}
            Err(_) => return None,
        }
        let nd = diff.neg(width)?;
        match cone.with_ineq(nd, true) {
            Ok(Some(c)) => {
                let nv = apply_fire_delta_vals(&vals, op, b, a, width)?;
                rec(ops, width, idx + 1, 0, &c, nv, out, max_leaves)?;
            }
            Ok(None) => {}
            Err(_) => return None,
        }
        Some(())
    }
    let mut out = Vec::new();
    rec(
        ops,
        width,
        0,
        0,
        pre_cone,
        identity_past_vals(width),
        &mut out,
        max_leaves,
    )?;
    Some(out)
}

pub(super) fn synthesize_region_proof_plan(
    ops: &[CompactOp],
    width: usize,
    sv: usize,
    region: &PhaseRegion,
) -> Option<RegionProofPlan> {
    if width == 0
        || width > MAX_PAST_VARS
        || sv >= width
        || region.cone.k != width
        || !region.phase.is_never_halt()
        || !valid_proof_ops(ops, width)
        || (region.cone.zero_mask >> sv) & 1 != 0
        || !region.cone.is_feasible()
        || region.cone.classify_sign(&PastExpr::unit(sv)) != MixedSign::Pos
    {
        return None;
    }
    if ops.is_empty() {
        return Some(RegionProofPlan::InductiveCone {
            inv: Box::new(region.cone.clone()),
            same_as_region: true,
        });
    }

    // Strategy 1: Iterative inductive super-cone relaxation (`InPhaseRegion ⊆ Inv`).
    let mut cand = region.cone.clone();
    for _round in 0..=8 {
        let Some(leaves) = collect_pass_leaves(ops, width, &cand, 48) else {
            break;
        };
        let (mut bad_z, mut bad_p) = (0u16, 0u16);
        let mut bad_iq = vec![false; cand.ineqs.len()];
        for (lcone, vals) in &leaves {
            for (v, val) in vals.iter().enumerate().take(width) {
                if (cand.zero_mask >> v) & 1 != 0 && lcone.classify_sign(val) != MixedSign::Zero {
                    bad_z |= 1u16 << v;
                }
                if (cand.pos_mask >> v) & 1 != 0 && lcone.classify_sign(val) != MixedSign::Pos {
                    bad_p |= 1u16 << v;
                }
            }
            for (idx, &(u, strict)) in cand.ineqs.iter().enumerate() {
                let ok = compose_past_expr(&u, vals, width).is_some_and(|pulled| {
                    let s = lcone.classify_sign(&pulled);
                    if strict {
                        s == MixedSign::Pos
                    } else {
                        matches!(s, MixedSign::Zero | MixedSign::Pos | MixedSign::NonNeg)
                    }
                });
                if !ok {
                    bad_iq[idx] = true;
                }
            }
        }
        if bad_z == 0 && bad_p == 0 && !bad_iq.iter().any(|&b| b) {
            let same_as_region = cand == region.cone;
            return Some(RegionProofPlan::InductiveCone {
                inv: Box::new(cand),
                same_as_region,
            });
        }
        let next = PastCone {
            k: width,
            zero_mask: cand.zero_mask & !bad_z,
            pos_mask: cand.pos_mask & !bad_p,
            ineqs: cand
                .ineqs
                .iter()
                .enumerate()
                .filter(|&(i, _)| !bad_iq[i])
                .map(|(_, &x)| x)
                .collect::<SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]>>(),
        };
        if next.classify_sign(&PastExpr::unit(sv)) != MixedSign::Pos {
            break;
        }
        cand = next;
    }

    // Strategy 2: Saturated `BackwardBasin` complement (`InPhaseRegion ∩ B == ∅`).
    let bres = compute_backward_basin(
        ops,
        width,
        sv,
        BACKWARD_BASIN_MAX_DEPTH,
        BACKWARD_BASIN_MAX_CONES,
    );
    if bres.saturated
        && !bres.cones.is_empty()
        && bres
            .cones
            .iter()
            .all(|b| past_cones_disjoint(&region.cone, b))
    {
        let root = PastCone::with_zero_var(width, sv);
        if let Some(root_idx) = bres.cones.iter().position(|c| cone_subsumes(c, &root)) {
            return Some(RegionProofPlan::BackwardBasinComplement {
                basin_cones: bres.cones,
                root_idx,
            });
        }
    }
    None
}

fn fmt_nat_past_ineq(st: &str, width: usize, expr: &PastExpr, strict: bool) -> String {
    let (mut lhs, mut rhs) = (Vec::new(), Vec::new());
    for (v, &c) in expr.c.iter().enumerate().take(width) {
        if c > 0 {
            lhs.push(if c == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{c} * {st}.x{v}")
            });
        } else if c < 0 {
            let m = c.unsigned_abs();
            rhs.push(if m == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{m} * {st}.x{v}")
            });
        }
    }
    let l = if lhs.is_empty() {
        "0".into()
    } else {
        lhs.join(" + ")
    };
    let r = if rhs.is_empty() {
        "0".into()
    } else {
        rhs.join(" + ")
    };
    format!("{l} {} {r}", if strict { ">" } else { ">=" })
}

fn fmt_past_cone_clauses(st: &str, cone: &PastCone) -> Vec<String> {
    let mut cl = Vec::new();
    for v in 0..cone.k {
        if (cone.zero_mask >> v) & 1 != 0 {
            cl.push(format!("{st}.x{v} = 0"));
        }
        if (cone.pos_mask >> v) & 1 != 0 {
            cl.push(format!("{st}.x{v} > 0"));
        }
    }
    for &(e, strict) in &cone.ineqs {
        cl.push(fmt_nat_past_ineq(st, cone.k, &e, strict));
    }
    if cl.is_empty() {
        cl.push("True".into());
    }
    cl
}

fn and_tac(n: usize, single: &str, elem: &str) -> String {
    match n {
        0 => "trivial".into(),
        1 => single.into(),
        k => format!("exact ⟨{}⟩", vec![elem; k].join(", ")),
    }
}

fn and_omega(n: usize) -> String {
    and_tac(
        n,
        "try (first | trivial | omega)",
        "by try (first | trivial | omega)",
    )
}

fn branch_updates(st: &str, branch: OpBranch, mults: &[usize]) -> Vec<(usize, String)> {
    let sc = |v: usize, m: usize| match m {
        0 => "0".into(),
        1 => format!("{st}.x{v}"),
        k => format!("{k} * {st}.x{v}"),
    };
    let add = |d: usize, s: usize, m: usize| match m {
        0 => format!("{st}.x{d}"),
        1 => format!("{st}.x{d} + {st}.x{s}"),
        k => format!("{st}.x{d} + {k} * {st}.x{s}"),
    };
    let mut up = Vec::new();
    match branch {
        OpBranch::Unchanged => {}
        OpBranch::FireOne(src) => {
            for (v, &m) in mults.iter().enumerate() {
                if v == src && m != 1 {
                    up.push((v, sc(src, m)));
                } else if v != src && m > 0 {
                    up.push((v, add(v, src, m)));
                }
            }
        }
        OpBranch::FireDelta(sm, bg) => {
            for (v, &m) in mults.iter().enumerate() {
                if v == sm && m != 1 {
                    up.push((v, sc(sm, m)));
                } else if v == bg && m == 0 {
                    up.push((v, format!("{st}.x{bg} - {st}.x{sm}")));
                } else if v == bg && m >= 2 {
                    up.push((v, add(bg, sm, m - 1)));
                } else if v != sm && v != bg && m > 0 {
                    up.push((v, add(v, sm, m)));
                }
            }
        }
    }
    up
}

fn fmt_struct_update(st: &str, up: &[(usize, String)]) -> String {
    if up.is_empty() {
        st.into()
    } else {
        format!(
            "{{ {st} with {} }}",
            up.iter()
                .map(|(v, e)| format!("x{v} := {e}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn op_branch_eq_prop(op: &CompactOp, width: usize, prev: &str, next: &str, br: OpBranch) -> String {
    let up = branch_updates(prev, br, &target_mults(op, width));
    (0..width)
        .map(|v| {
            format!(
                "{next}.x{v} = {}",
                up.iter()
                    .find(|&&(u, _)| u == v)
                    .map_or_else(|| format!("{prev}.x{v}"), |(_, e)| e.clone())
            )
        })
        .collect::<Vec<_>>()
        .join(" ∧ ")
}

fn emit_lean4_preamble(s: &mut String, ops: &[CompactOp], width: usize, sv: usize) {
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind PhaseAtlas Lean 4.36.0 Exporter (zero-float, zero-Mathlib)\n\
         -- width: {width} | stop_var: {sv} | ops: {}\n\
         namespace BlindPhaseAtlas\n\nstructure State where",
        ops.len()
    );
    for v in 0..width {
        let _ = writeln!(s, "  x{v} : Nat");
    }
    let _ = writeln!(s, "  deriving DecidableEq, Repr\n");
    for (idx, op) in ops.iter().enumerate() {
        let (guards, mults) = (dedup_guards(op), target_mults(op, width));
        let _ = writeln!(s, "def stepOp{idx} (st : State) : State :=");
        for (gi, &g) in guards.iter().enumerate() {
            let _ = writeln!(s, "{}if st.x{g} > 0 then", " ".repeat(2 + 2 * gi));
        }
        let ind = " ".repeat(2 + 2 * guards.len());
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let up = branch_updates("st", OpBranch::FireOne(op.sources[0] as usize), &mults);
            let _ = writeln!(s, "{ind}{}", fmt_struct_update("st", &up));
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let le = fmt_struct_update(
                "st",
                &branch_updates("st", OpBranch::FireDelta(a, b), &mults),
            );
            let gt = fmt_struct_update(
                "st",
                &branch_updates("st", OpBranch::FireDelta(b, a), &mults),
            );
            let _ = writeln!(
                s,
                "{ind}if st.x{a} <= st.x{b} then\n{ind}  {le}\n{ind}else\n{ind}  {gt}"
            );
        }
        for gi in (0..guards.len()).rev() {
            let _ = writeln!(s, "{}else st", " ".repeat(2 + 2 * gi));
        }
    }
    let pass_expr = (0..ops.len()).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    let _ = writeln!(
        s,
        "\ndef stepPass (st : State) : State := {pass_expr}\n\n\
         def runSteps : Nat -> State -> State\n  \
           | 0, st => st\n  | n + 1, st => runSteps n (stepPass st)\n"
    );
}

type LeafEmitFn<'a> = dyn Fn(&mut String, &PastCone, &[PastExpr; MAX_PAST_VARS], usize) + 'a;

#[allow(clippy::too_many_arguments)]
fn emit_cone_step_branch(
    s: &mut String,
    ops: &[CompactOp],
    width: usize,
    idx: usize,
    gp: usize,
    pre_cone: &PastCone,
    vals: [PastExpr; MAX_PAST_VARS],
    leaf_fn: &LeafEmitFn<'_>,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == ops.len() {
        leaf_fn(s, pre_cone, &vals, ind_n);
        return;
    }
    let (op, guards) = (&ops[idx], dedup_guards(&ops[idx]));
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
    let finish = |s: &mut String,
                  pad: &str,
                  br: OpBranch,
                  nc: &PastCone,
                  nv: [PastExpr; MAX_PAST_VARS],
                  ni: usize| {
        let eqs = op_branch_eq_prop(op, width, &prev, &next, br);
        let _ = writeln!(
            s,
            "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}",
            and_tac(width, "rfl", "rfl")
        );
        emit_cone_step_branch(s, ops, width, idx + 1, 0, nc, nv, leaf_fn, ni);
    };
    if gp < guards.len() {
        let g = guards[gp];
        let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
        match pre_cone.with_ineq(vals[g], true) {
            Ok(None) => {
                let _ = writeln!(s, "{ind}  omega");
            }
            Ok(Some(c)) => {
                emit_cone_step_branch(s, ops, width, idx, gp + 1, &c, vals, leaf_fn, ind_n + 2)
            }
            Err(_) => emit_cone_step_branch(
                s,
                ops,
                width,
                idx,
                gp + 1,
                pre_cone,
                vals,
                leaf_fn,
                ind_n + 2,
            ),
        }
        let _ = writeln!(s, "{ind}·");
        match pre_cone.with_eq_zero(vals[g]) {
            Ok(None) => {
                let _ = writeln!(s, "{ind}  omega");
            }
            Ok(Some(c)) => finish(
                s,
                &format!("{ind}  "),
                OpBranch::Unchanged,
                &c,
                vals,
                ind_n + 2,
            ),
            Err(_) => finish(
                s,
                &format!("{ind}  "),
                OpBranch::Unchanged,
                pre_cone,
                vals,
                ind_n + 2,
            ),
        }
        return;
    }
    if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        let s0 = op.sources[0] as usize;
        let nv = apply_fire_one_vals(&vals, op, s0, width).unwrap_or(vals);
        finish(s, &ind, OpBranch::FireOne(s0), pre_cone, nv, ind_n);
        return;
    }
    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
    let diff = vals[b].sub(&vals[a], width);
    let _ = writeln!(s, "{ind}split at h{idx}");
    let arms = [
        (a, b, diff.map(|d| pre_cone.with_ineq(d, false))),
        (
            b,
            a,
            diff.and_then(|d| d.neg(width))
                .map(|nd| pre_cone.with_ineq(nd, true)),
        ),
    ];
    for (sm, bg, res) in arms {
        let _ = writeln!(s, "{ind}·");
        match res {
            Some(Ok(None)) => {
                let _ = writeln!(s, "{ind}  omega");
            }
            Some(Ok(Some(c))) => {
                let nv = apply_fire_delta_vals(&vals, op, sm, bg, width).unwrap_or(vals);
                finish(
                    s,
                    &format!("{ind}  "),
                    OpBranch::FireDelta(sm, bg),
                    &c,
                    nv,
                    ind_n + 2,
                );
            }
            _ => {
                let nv = apply_fire_delta_vals(&vals, op, sm, bg, width).unwrap_or(vals);
                finish(
                    s,
                    &format!("{ind}  "),
                    OpBranch::FireDelta(sm, bg),
                    pre_cone,
                    nv,
                    ind_n + 2,
                );
            }
        }
    }
}

fn wrap_disj(inner: &str, idx: usize, total: usize) -> String {
    if total <= 1 {
        return inner.to_string();
    }
    (0..idx).fold(
        if idx + 1 == total {
            inner.to_string()
        } else {
            format!("Or.inl ({inner})")
        },
        |acc, _| format!("Or.inr ({acc})"),
    )
}

fn emit_disj_cases(s: &mut String, hyp: &str, n_cones: usize, arm: impl Fn(usize, &str) -> String) {
    if n_cones == 1 {
        let _ = writeln!(s, "  {}\n", arm(0, hyp));
        return;
    }
    for q in 0..n_cones {
        let ind = " ".repeat(2 + 2 * q);
        if q + 1 < n_cones {
            let _ = writeln!(
                s,
                "{ind}cases {hyp} with\n{ind}| inl h{q} => {}\n{ind}| inr {hyp} =>",
                arm(q, &format!("h{q}"))
            );
        } else {
            let _ = writeln!(s, "{ind}{}\n", arm(q, hyp));
        }
    }
}

fn classify_basin_post(
    post_cone: &PastCone,
    pre_cone: &PastCone,
    vals: &[PastExpr; MAX_PAST_VARS],
    basin_cones: &[PastCone],
) -> Option<Option<usize>> {
    let k = post_cone.k;
    let mut acc = pre_cone.clone();
    for (v, &expr) in vals.iter().enumerate().take(k) {
        if (post_cone.zero_mask >> v) & 1 != 0 {
            acc = match acc.with_eq_zero(expr) {
                Ok(Some(n)) => n,
                Ok(None) => return Some(None),
                Err(_) => return None,
            };
        }
        if (post_cone.pos_mask >> v) & 1 != 0 {
            acc = match acc.with_ineq(expr, true) {
                Ok(Some(n)) => n,
                Ok(None) => return Some(None),
                Err(_) => return None,
            };
        }
    }
    for &(u, strict) in &post_cone.ineqs {
        let pulled = compose_past_expr(&u, vals, k)?;
        acc = match acc.with_ineq(pulled, strict) {
            Ok(Some(n)) => n,
            Ok(None) => return Some(None),
            Err(_) => return None,
        };
    }
    Some(basin_cones.iter().position(|c| cone_subsumes(c, &acc)))
}

/// Emit a self-contained Lean 4.36.0 proof (zero axioms, zero Mathlib, zero `native_decide`) of:
/// `theorem phase_region_never_halts (s0 : State) (h0 : InPhaseRegion s0) : ∀ t : Nat, (runSteps t s0).x{sv} > 0`
#[must_use]
pub fn emit_lean4_phase_atlas_region(
    ops: &[CompactOp],
    width: usize,
    stop_var: usize,
    region: &PhaseRegion,
) -> Option<String> {
    let plan = synthesize_region_proof_plan(ops, width, stop_var, region)?;
    let mut s = String::with_capacity(4096);
    emit_lean4_preamble(&mut s, ops, width, stop_var);
    let reg_clauses = fmt_past_cone_clauses("st", &region.cone);
    let _ = writeln!(
        s,
        "def InPhaseRegion (st : State) : Prop :=\n  {}\n",
        reg_clauses.join(" ∧ ")
    );
    let hb = if ops.len() >= 4 {
        "set_option maxHeartbeats 1000000 in\n"
    } else {
        ""
    };
    match plan {
        RegionProofPlan::InductiveCone {
            inv,
            same_as_region,
        } => {
            let inv_clauses = fmt_past_cone_clauses("st", &inv);
            let inv_name = if same_as_region {
                "InPhaseRegion"
            } else {
                let _ = writeln!(
                    s,
                    "def Inv (st : State) : Prop :=\n  {}\n\n\
                     theorem region_implies_inv (st : State) (h : InPhaseRegion st) : Inv st := by\n  \
                       simp only [InPhaseRegion, Inv] at *\n  {}\n",
                    inv_clauses.join(" ∧ "),
                    and_omega(inv_clauses.len())
                );
                "Inv"
            };
            let _ = writeln!(
                s,
                "{hb}theorem inv_stepPass (st : State) (h : {inv_name} st) : {inv_name} (stepPass st) := by"
            );
            if ops.is_empty() {
                let _ = writeln!(s, "  exact h\n");
            } else {
                let _ = writeln!(s, "  simp only [{inv_name}] at h\n  unfold stepPass");
                for i in 0..ops.len() {
                    let prev = if i == 0 { "st".into() } else { format!("s{i}") };
                    let _ = writeln!(s, "  generalize h{i} : stepOp{i} {prev} = s{}", i + 1);
                }
                let n_cl = inv_clauses.len();
                let leaf_fn = |out: &mut String,
                               _: &PastCone,
                               _: &[PastExpr; MAX_PAST_VARS],
                               ind_n: usize| {
                    let ind = " ".repeat(ind_n);
                    let _ = writeln!(out, "{ind}simp only [{inv_name}]\n{ind}{}", and_omega(n_cl));
                };
                emit_cone_step_branch(
                    &mut s,
                    ops,
                    width,
                    0,
                    0,
                    &inv,
                    identity_past_vals(width),
                    &leaf_fn,
                    2,
                );
                let _ = writeln!(s);
            }
            let init_arg = if same_as_region {
                "h0"
            } else {
                "(region_implies_inv s0 h0)"
            };
            let _ = writeln!(
                s,
                "theorem inv_runSteps (t : Nat) (st : State) (h : {inv_name} st) : {inv_name} (runSteps t st) := by\n  \
                   induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) (inv_stepPass st h)\n\n\
                 theorem inv_implies_pos (st : State) (h : {inv_name} st) : st.x{stop_var} > 0 := by\n  \
                   simp only [{inv_name}] at h\n  omega\n\n\
                 theorem phase_region_never_halts (s0 : State) (h0 : InPhaseRegion s0) :\n    \
                     ∀ t : Nat, (runSteps t s0).x{stop_var} > 0 := by\n  \
                   intro t\n  exact inv_implies_pos _ (inv_runSteps t s0 {init_arg})\n\nend BlindPhaseAtlas"
            );
        }
        RegionProofPlan::BackwardBasinComplement {
            basin_cones,
            root_idx,
        } => {
            let n_cones = basin_cones.len();
            let mut cone_lens = Vec::with_capacity(n_cones);
            for (q, bc) in basin_cones.iter().enumerate() {
                let cl = fmt_past_cone_clauses("st", bc);
                cone_lens.push(cl.len());
                let _ = writeln!(
                    s,
                    "def basinCone{q} (st : State) : Prop :=\n  {}\n",
                    cl.join(" ∧ ")
                );
            }
            let disj = (0..n_cones)
                .map(|q| format!("basinCone{q} st"))
                .collect::<Vec<_>>()
                .join(" ∨ ");
            let _ = writeln!(
                s,
                "def inBasin (st : State) : Prop :=\n  {disj}\n\n\
                 theorem region_not_in_basin (st : State) (hreg : InPhaseRegion st) : ¬ inBasin st := by\n  \
                   intro h\n  simp only [InPhaseRegion] at hreg\n  simp only [inBasin] at h"
            );
            emit_disj_cases(&mut s, "h", n_cones, |q, hv| {
                format!("simp only [basinCone{q}] at {hv}; omega")
            });
            let (full_cone, id_vals) = (PastCone::full_nonneg(width), identity_past_vals(width));
            let hb_b = if ops.len() >= 4 || n_cones >= 6 {
                "set_option maxHeartbeats 1000000 in\n"
            } else {
                ""
            };
            for q in 0..n_cones {
                let _ = writeln!(
                    s,
                    "{hb_b}theorem basin_back_{q} (st : State) (hpost : basinCone{q} (stepPass st)) : inBasin st := by\n  \
                       revert hpost\n  unfold stepPass"
                );
                for i in 0..ops.len() {
                    let prev = if i == 0 { "st".into() } else { format!("s{i}") };
                    let _ = writeln!(s, "  generalize h{i} : stepOp{i} {prev} = s{}", i + 1);
                }
                let _ = writeln!(s, "  intro hpost");
                let leaf_fn = |out: &mut String,
                               pc: &PastCone,
                               vals: &[PastExpr; MAX_PAST_VARS],
                               ind_n: usize| {
                    let ind = " ".repeat(ind_n);
                    let _ = writeln!(out, "{ind}simp only [basinCone{q}] at hpost");
                    match classify_basin_post(&basin_cones[q], pc, vals, &basin_cones) {
                        Some(None) => {
                            let _ = writeln!(out, "{ind}omega");
                        }
                        Some(Some(tgt)) => {
                            let prf = format!(
                                "by simp only [basinCone{tgt}]; {}",
                                and_omega(cone_lens[tgt])
                            );
                            let _ = writeln!(
                                out,
                                "{ind}unfold inBasin\n{ind}exact {}",
                                wrap_disj(&prf, tgt, n_cones)
                            );
                        }
                        None => {
                            let mut arms = vec!["(omega)".to_string()];
                            for (tgt, &len) in cone_lens.iter().enumerate() {
                                let prf =
                                    format!("by simp only [basinCone{tgt}]; {}", and_omega(len));
                                arms.push(format!(
                                    "(unfold inBasin; exact {})",
                                    wrap_disj(&prf, tgt, n_cones)
                                ));
                            }
                            let _ = writeln!(out, "{ind}first | {}", arms.join(" | "));
                        }
                    }
                };
                emit_cone_step_branch(&mut s, ops, width, 0, 0, &full_cone, id_vals, &leaf_fn, 2);
                let _ = writeln!(s);
            }
            let _ = writeln!(
                s,
                "theorem basin_step_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepPass st) := by\n  \
                   intro hpost\n  apply h\n  simp only [inBasin] at hpost"
            );
            emit_disj_cases(&mut s, "hpost", n_cones, |q, hv| {
                format!("exact basin_back_{q} st {hv}")
            });
            let r_prf = format!(
                "by simp only [basinCone{root_idx}]; {}",
                and_omega(cone_lens[root_idx])
            );
            let _ = writeln!(
                s,
                "theorem not_in_basin_runSteps (t : Nat) (st : State) (h : ¬ inBasin st) :\n    \
                     ¬ inBasin (runSteps t st) := by\n  \
                   induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) (basin_step_closed st h)\n\n\
                 theorem not_in_basin_implies_pos (st : State) (h : ¬ inBasin st) : st.x{stop_var} > 0 := by\n  \
                   by_cases hz : st.x{stop_var} = 0\n  · exfalso\n    apply h\n    unfold inBasin\n    exact {}\n  · omega\n\n\
                 theorem phase_region_never_halts (s0 : State) (h0 : InPhaseRegion s0) :\n    \
                     ∀ t : Nat, (runSteps t s0).x{stop_var} > 0 := by\n  \
                   intro t\n  exact not_in_basin_implies_pos _ (not_in_basin_runSteps t s0 (region_not_in_basin s0 h0))\n\nend BlindPhaseAtlas",
                wrap_disj(&r_prf, root_idx, n_cones)
            );
        }
    }
    Some(s)
}
