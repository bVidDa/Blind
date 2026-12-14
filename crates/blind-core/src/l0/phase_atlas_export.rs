//! Parametric Global Lean 4.36.0 & `QF_LIA` SMT-LIB2 Proof Exporters for `PhaseAtlas` (Wave 71).
//!
//! Emits:
//! - Kernel-checkable Lean 4.36.0 (no Mathlib, no axioms, no `native_decide`) proving:
//!   `theorem phase_region_never_halts (s0 : State) (h0 : InPhaseRegion s0) : ∀ t : Nat, (runSteps t s0).x{sv} > 0`
//! - Quantifier-free `QF_LIA` SMT-LIB2 with 3 `(push 1) ... (check-sat) (pop 1)` VCs
//!   (Region Inclusion, Inductive Invariance, Safety — all `unsat` in Z3).

use core::fmt::Write;

use blind_bigint::SignedInt;
use blind_cone::mixed::MixedSign;
use blind_ir::past::{
    compute_backward_basin, cone_subsumes, PastCone, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS,
};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use crate::l0::past_basin::{BACKWARD_BASIN_MAX_CONES, BACKWARD_BASIN_MAX_DEPTH};
use crate::l0::phase_atlas::{past_cones_disjoint, PhaseRegion};
use crate::lean4_export::common::{
    and_omega, apply_fire_delta_vals, apply_fire_one_vals, compose_past_expr, dedup_guards,
    emit_basin_leaf, emit_disj_cases, emit_past_cone_branch, emit_runsteps_ind, emit_state_struct,
    emit_step_op_def, emit_step_pass_and_run_steps, fmt_nat_lin_cmp, identity_past_vals, wrap_disj,
};
use crate::proof_cert::valid_proof_ops;

#[path = "phase_atlas_export_smt2.rs"]
mod smt2;
pub use smt2::emit_smt2_phase_atlas_region;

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
        || region.arith_filter.is_some()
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
        cl.push(fmt_nat_lin_cmp(
            st,
            &e.c[..cone.k],
            &SignedInt::ZERO,
            if strict { ">" } else { ">=" },
        ));
    }
    if cl.is_empty() {
        cl.push("True".into());
    }
    cl
}

fn emit_lean4_preamble(s: &mut String, ops: &[CompactOp], width: usize, sv: usize) {
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind PhaseAtlas Lean 4.36.0 Exporter (zero-float, zero-Mathlib)\n\
         -- width: {width} | stop_var: {sv} | ops: {}\n\
         namespace BlindPhaseAtlas\n",
        ops.len()
    );
    emit_state_struct(s, width);
    for (idx, op) in ops.iter().enumerate() {
        emit_step_op_def(s, &format!("stepOp{idx}"), width, op);
    }
    let pass_expr = (0..ops.len()).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    let _ = writeln!(s);
    emit_step_pass_and_run_steps(s, &pass_expr);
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
    let indexed_ops: Vec<(usize, CompactOp)> = ops.iter().copied().enumerate().collect();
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
                emit_past_cone_branch(
                    &mut s,
                    &indexed_ops,
                    width,
                    0,
                    0,
                    &inv,
                    identity_past_vals(width),
                    2,
                    &|out, _, _, ind_n| {
                        let ind = " ".repeat(ind_n);
                        let _ =
                            writeln!(out, "{ind}simp only [{inv_name}]\n{ind}{}", and_omega(n_cl));
                    },
                );
                let _ = writeln!(s);
            }
            let init_arg = if same_as_region {
                "h0"
            } else {
                "(region_implies_inv s0 h0)"
            };
            emit_runsteps_ind(&mut s, "inv", inv_name);
            let _ = writeln!(
                s,
                "theorem inv_implies_pos (st : State) (h : {inv_name} st) : st.x{stop_var} > 0 := by\n  \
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
                emit_past_cone_branch(
                    &mut s,
                    &indexed_ops,
                    width,
                    0,
                    0,
                    &full_cone,
                    id_vals,
                    2,
                    &|out, pc, vals, ind_n| {
                        emit_basin_leaf(out, q, pc, vals, &basin_cones, &cone_lens, ind_n);
                    },
                );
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
