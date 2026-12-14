//! Zero-axiom, zero-sorry Lean 4.36.0 exporter for `BackwardBasinSaturation` (Axiom 18).
//!
//! Emits a standalone proof in `namespace BlindCert` with `def inBasin`, `init_not_in_basin`,
//! contrapositive `basin_step_closed` (splitting `stepOp0..stepOpK` + `omega`), and `never_zero`.

use blind_ir::past::{cone_subsumes, PastCone};

use super::common::{
    and_omega, emit_basin_leaf, emit_disj_cases, emit_past_cone_branch, format_basin_cone_clauses,
    identity_past_vals, wrap_disj,
};
use super::*;
use crate::l0::past_basin::{spec_to_past_cone, BackwardBasinCert};

impl LeanCtx<'_> {
    /// Zero-axiom, zero-sorry Lean 4.36.0 exporter for `BackwardBasinSaturation` (Axiom 18).
    pub(super) fn emit_backward_basin(&self, s: &mut String, bb: &BackwardBasinCert) {
        let n_cones = bb.cones.len();
        let basin_cones: Vec<PastCone> = bb
            .cones
            .iter()
            .filter_map(|spec| spec_to_past_cone(spec, self.width))
            .collect();
        if n_cones == 0 || basin_cones.len() != n_cones {
            let _ = writeln!(s, "-- Invalid BackwardBasinCert");
            return;
        }

        let mut cone_lens = Vec::with_capacity(n_cones);
        for (q, spec) in bb.cones.iter().enumerate() {
            let cl = format_basin_cone_clauses("st", self.width, spec);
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
        let _ = writeln!(s, "def inBasin (st : State) : Prop :=\n  {disj}\n");

        let _ = writeln!(
            s,
            "theorem init_not_in_basin : ¬ inBasin initState := by\n  intro h\n  simp only [inBasin] at h"
        );
        emit_disj_cases(s, "h", n_cones, |q, hvar| {
            format!("simp only [basinCone{q}, initState] at {hvar}; omega")
        });

        let hb = if self.ops.len() >= 4 || n_cones >= 6 {
            "set_option maxHeartbeats 1000000 in\n"
        } else {
            ""
        };
        let (full_cone, id_vals) = (
            PastCone::full_nonneg(self.width),
            identity_past_vals(self.width),
        );
        let indexed_ops: Vec<(usize, CompactOp)> = self.ops.iter().copied().enumerate().collect();
        for q in 0..n_cones {
            let _ = writeln!(
                s,
                "{hb}theorem basin_back_{q} (st : State) (hpost : basinCone{q} (stepPass st)) : inBasin st := by"
            );
            if self.ops.is_empty() {
                let _ = writeln!(
                    s,
                    "  unfold stepPass at hpost\n  unfold inBasin\n  exact {}\n",
                    wrap_disj("hpost", q, n_cones)
                );
            } else {
                let _ = writeln!(s, "  revert hpost\n  unfold stepPass");
                for i in 0..self.ops.len() {
                    let src = if i == 0 { "st".into() } else { format!("s{i}") };
                    let _ = writeln!(s, "  generalize h{i} : stepOp{i} {src} = s{}", i + 1);
                }
                let _ = writeln!(s, "  intro hpost");
                emit_past_cone_branch(
                    s,
                    &indexed_ops,
                    self.width,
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
        }

        let _ = writeln!(
            s,
            "theorem basin_step_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepPass st) := by\n  intro hpost\n  apply h\n  simp only [inBasin] at hpost"
        );
        emit_disj_cases(s, "hpost", n_cones, |q, hvar| {
            format!("exact basin_back_{q} st {hvar}")
        });

        let root = PastCone::with_zero_var(self.width, self.sv);
        let r_idx = basin_cones
            .iter()
            .position(|c| cone_subsumes(c, &root))
            .unwrap_or(0);
        let root_prf = format!(
            "by simp only [basinCone{r_idx}]; {}",
            and_omega(cone_lens[r_idx])
        );
        let _ = writeln!(
            s,
            "theorem not_in_basin_runSteps (t : Nat) (st : State) (h : ¬ inBasin st) :\n    ¬ inBasin (runSteps t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) (basin_step_closed st h)\n\ntheorem not_in_basin_implies_pos (st : State) (h : ¬ inBasin st) : st.x{} > 0 := by\n  by_cases hz : st.x{} = 0\n  · exfalso\n    apply h\n    unfold inBasin\n    exact {}\n  · omega\n\ntheorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 :=\n  not_in_basin_implies_pos _ (not_in_basin_runSteps t initState init_not_in_basin)",
            self.sv,
            self.sv,
            wrap_disj(&root_prf, r_idx, n_cones),
            self.sv
        );
    }
}
