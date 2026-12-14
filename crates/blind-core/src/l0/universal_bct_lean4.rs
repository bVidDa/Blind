//! Wave 4 (v2.7.0): Standalone Zero-`axiom`, Zero-`sorry`, Zero-Mathlib Lean 4.36.0 Proof
//! Exporters for:
//! 1. `export_lean4_universal_bct_soundness()`: Exact inductive step-by-step Bitwise Cyclic Tag
//!    (BCT) simulation soundness proof for the 340-bit `L0` (`347`-bit Canonical), 24-op, 12-var,
//!    8-delta, 29-guard Universal BCT `L0` Machine.
//! 2. `export_lean4_one_op_l0_bound()`: Exact theorem proving every 1-op `L0` program is
//!    idempotent (`stepOp op (stepOp op s) = stepOp op s`) and stabilizes in `<= 1` pass,
//!    establishing the strict `k >= 2` op lower bound for universal `L0`.

use crate::l0::universal_bct::{
    build_universal_bct_l0, UniversalBctL0, BCT_RAW_P_TOK, BCT_RAW_RD, BCT_RAW_RM, BCT_RAW_U,
};
use crate::lean4_export::common::{dedup_guards, emit_state_struct, emit_step_op_def};
use blind_ir::CompactOp;
use core::fmt::Write;

const RAW_PARAM_NAMES: [&str; 12] = [
    "d", "m", "h", "pr", "c", "x", "f", "rc", "rm", "rd", "u", "p",
];

fn emit_op_zero_lemma(
    s: &mut String,
    name: &str,
    idx: usize,
    op: &CompactOp,
    cv: usize,
    pat: &str,
) {
    let guards = dedup_guards(op);
    let _ = writeln!(
        s,
        "theorem {name} (st : State) (h : st.x{cv} = 0) : stepOp{idx} st = st := by\n  \
         cases st with | mk {pat} =>\n    dsimp only [stepOp{idx}] at *; subst h"
    );
    if guards.contains(&cv) {
        let _ = writeln!(s, "    simp only [Nat.lt_irrefl, ite_false, ite_self]\n");
        return;
    }
    let body = if op.nsrc == 1 {
        "simp only [Nat.add_zero, Nat.mul_zero]".to_string()
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        if a == cv {
            "simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.add_zero, Nat.mul_zero]".into()
        } else {
            debug_assert_eq!(b, cv);
            format!(
                "cases x{a} with | zero => simp only [Nat.le_refl, ite_true, Nat.sub_zero, Nat.add_zero, Nat.mul_zero] | succ _ => simp only [not_add_one_le_zero, ite_false, Nat.sub_zero, Nat.add_zero, Nat.mul_zero]"
            )
        }
    };
    if guards.is_empty() {
        let _ = writeln!(s, "    {body}\n");
    } else {
        let mut ind = 4usize;
        for _ in 0..guards.len() {
            let _ = writeln!(s, "{}split", " ".repeat(ind));
            let _ = writeln!(s, "{}·", " ".repeat(ind));
            ind += 2;
        }
        let _ = writeln!(s, "{}{body}", " ".repeat(ind));
        for g in (0..guards.len()).rev() {
            let _ = writeln!(s, "{}· rfl", " ".repeat(4 + 2 * g));
        }
        let _ = writeln!(s);
    }
}

fn emit_block_defs_and_inactive(s: &mut String, mach: &UniversalBctL0) {
    for (name, range) in [
        ("stepAPP", 0..6),
        ("stepDIVB", 6..13),
        ("stepCEVEN", 13..17),
        ("stepDIVA", 17..22),
        ("stepREL", 22..24),
    ] {
        let expr = range.fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
        let _ = writeln!(s, "def {name} (st : State) : State := {expr}");
    }
    let flat = (0..mach.ops_count).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    let _ = writeln!(
        s,
        "def stepPass (st : State) : State := stepREL (stepDIVA (stepCEVEN (stepDIVB (stepAPP st))))\n\
         def stepPassFlat (st : State) : State := {flat}\n\
         theorem stepPass_eq_flat (st : State) : stepPass st = stepPassFlat st := rfl\n\
         def runSteps : Nat -> State -> State | 0, st => st | n + 1, st => runSteps n (stepPass st)\n\
         theorem runSteps_add (a b : Nat) (st : State) : runSteps (a + b) st = runSteps b (runSteps a st) := by\n  \
         induction a generalizing st with\n  | zero => simp [runSteps]\n  | succ n ih =>\n    have h : n + 1 + b = (n + b) + 1 := by omega\n    rw [h]; exact ih (stepPass st)"
    );
    let mut field_for_canon = vec!["0"; mach.width];
    for (raw, &canon) in mach.var_of.iter().enumerate() {
        field_for_canon[canon] = RAW_PARAM_NAMES[raw];
    }
    let mk_f: Vec<String> = (0..mach.width)
        .map(|v| format!("x{v} := {}", field_for_canon[v]))
        .collect();
    let v_u = mach.var_of[BCT_RAW_U as usize];
    let v_p = mach.var_of[BCT_RAW_P_TOK as usize];
    let _ = writeln!(
        s,
        "def mkState (d m h pr c x f rc rm rd u p : Nat) : State := {{ {} }}\n\
         def controlTokenSum (st : State) : Nat := st.x{v_u} + st.x{v_p}",
        mk_f.join(", ")
    );
    let inactive_blocks: [(&str, &[usize], std::ops::Range<usize>); 5] = [
        ("stepAPP", &[8, 9], 0..6),
        ("stepDIVB", &[8, 9, 10], 6..13),
        ("stepCEVEN", &[10], 13..17),
        ("stepDIVA", &[11], 17..22),
        ("stepREL", &[11], 22..24),
    ];
    for (bfn, zeros, range) in inactive_blocks {
        let vars: Vec<&str> = RAW_PARAM_NAMES
            .iter()
            .enumerate()
            .filter_map(|(i, &n)| (!zeros.contains(&i)).then_some(n))
            .collect();
        let args: Vec<&str> = RAW_PARAM_NAMES
            .iter()
            .enumerate()
            .map(|(i, &n)| if zeros.contains(&i) { "0" } else { n })
            .collect();
        let rws: Vec<String> = range.map(|i| format!("stepOp{i}_zero _ rfl")).collect();
        let _ = writeln!(
            s,
            "theorem {bfn}_inactive ({} : Nat) : {bfn} (mkState {}) = mkState {} := by simp only [{bfn}]; rw [{}]",
            vars.join(" "),
            args.join(" "),
            args.join(" "),
            rws.join(", ")
        );
    }
    let _ = writeln!(s);
}

fn emit_simulation_theorems(s: &mut String) {
    s.push_str(
        r#"private theorem not_succ_succ_le_one (k : Nat) : ¬(k + 1 + 1 <= 1) := by omega
private theorem one_le_succ_succ (k : Nat) : 1 <= k + 1 + 1 := by omega
private theorem add_two_sub_one (k : Nat) : k + 2 - 1 = k + 1 := by omega
private theorem add_two_gt_one (k : Nat) : ¬(k + 2 <= 1) := by omega
private theorem one_le_add_two (k : Nat) : 1 <= k + 2 := by omega

local macro "simp_op " id:ident : tactic =>
  `(tactic| simp only [$id:ident, mkState, Nat.zero_lt_succ, Nat.lt_irrefl, Nat.le_refl,
    Nat.zero_le, not_add_one_le_zero, one_le_add_two, add_two_gt_one, one_le_succ_succ,
    not_succ_succ_le_one, add_two_sub_one, Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero,
    Nat.zero_add, Nat.add_zero, ite_true, ite_false, ite_self])

theorem stepOp6_ge2 (d m h pr c x f rc rm rd : Nat) : stepOp6 (mkState d m h pr c (x + 2) f rc rm rd 1 0) = mkState d m h pr c (x + 1) f rc rm rd 0 1 := by simp_op stepOp6
theorem stepOp6_one (d m h pr c f rc rm rd : Nat) : stepOp6 (mkState d m h pr c 1 f rc rm rd 1 0) = mkState d m h pr c 0 f rc rm rd 0 1 := by simp_op stepOp6
theorem stepOp6_zero_x (d m h pr c f rc rm rd u p : Nat) : stepOp6 (mkState d m h pr c 0 f rc rm rd u p) = mkState d m h pr c 0 f rc rm rd u p := by simp_op stepOp6
theorem stepOp17_succ (d m h pr c x f rc rm rd : Nat) : stepOp17 (mkState d m h pr c (x + 1) f rc rm rd 0 1) = mkState d m h pr (c + 1) x f rc rm rd 1 0 := by cases x <;> simp_op stepOp17
theorem stepOp17_zero_x (d m h pr c f rc rm rd u p : Nat) : stepOp17 (mkState d m h pr c 0 f rc rm rd u p) = mkState d m h pr c 0 f rc rm rd u p := by simp_op stepOp17
theorem stepDIVA_load (d m' h pr c' : Nat) : stepDIVA (mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 0 1 0 0 1 0 := by
  simp only [stepDIVA]
  rw [stepOp17_zero_x,
    show stepOp18 (mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1) = mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp18,
    show stepOp19 (mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1) = mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp19,
    show stepOp20 (mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 0 0 0 0 0 1 by simp_op stepOp20,
    show stepOp21 (mkState d (m' + 1) h pr 0 (c' + 1) 0 0 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 0 1 0 0 1 0 by simp_op stepOp21]
theorem pass_halt_fixed (pr c rm : Nat) : stepPass (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 := by
  unfold stepPass
  rw [show stepAPP (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by
        simp only [stepAPP]; rw [show stepOp0 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by cases rm <;> simp_op stepOp0,
        stepOp1_zero _ rfl, stepOp2_zero _ rfl, stepOp3_zero _ rfl, stepOp4_zero _ rfl, stepOp5_zero _ rfl],
      show stepDIVB (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by
        simp only [stepDIVB]; rw [stepOp6_zero _ rfl, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl,
        show stepOp10 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by simp_op stepOp10,
        show stepOp11 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by simp_op stepOp11,
        show stepOp12 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by cases rm <;> simp_op stepOp12],
      stepCEVEN_inactive,
      show stepDIVA (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by
        simp only [stepDIVA]; rw [stepOp17_zero_x,
        show stepOp18 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by cases c <;> simp_op stepOp18,
        show stepOp19 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by cases c <;> simp_op stepOp19,
        show stepOp20 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by simp_op stepOp20,
        show stepOp21 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by simp_op stepOp21],
      show stepREL (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by
        simp only [stepREL]; rw [show stepOp22 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by simp_op stepOp22,
        show stepOp23 (mkState 0 0 0 pr c 0 0 0 rm 0 0 1) = mkState 0 0 0 pr c 0 0 0 rm 0 0 1 by simp_op stepOp23]]
theorem pass_init_active (d m' h pr c' : Nat) : stepPass (mkState d (m' + 1) h pr (c' + 1) 0 0 0 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 0 1 0 0 1 0 := by
  unfold stepPass; rw [stepAPP_inactive, stepDIVB_inactive, stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]
theorem div_c_loop (q : Nat) (d m h pr c x f : Nat) : runSteps q (mkState d m h pr c (2 * q + x) f 1 0 0 1 0) = mkState d m h pr (c + q) x f 1 0 0 1 0 := by
  induction q generalizing c with
  | zero => simp [runSteps]
  | succ k ih =>
    have h1 : 2 * (k + 1) + x = (2 * k + x) + 2 := by omega
    have h2 : c + (k + 1) = (c + 1) + k := by omega
    rw [h1, runSteps]; unfold stepPass
    rw [stepAPP_inactive,
      show stepDIVB (mkState d m h pr c ((2 * k + x) + 2) f 1 0 0 1 0) = mkState d m h pr c ((2 * k + x) + 1) f 1 0 0 0 1 by
        simp only [stepDIVB]; rw [stepOp6_ge2, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
      stepCEVEN_inactive,
      show stepDIVA (mkState d m h pr c ((2 * k + x) + 1) f 1 0 0 0 1) = mkState d m h pr (c + 1) (2 * k + x) f 1 0 0 1 0 by
        simp only [stepDIVA]; rw [stepOp17_succ, stepOp18_zero _ rfl, stepOp19_zero _ rfl, stepOp20_zero _ rfl, stepOp21_zero _ rfl],
      stepREL_inactive, h2]
    exact ih (c + 1)
theorem pass_reload_1 (d m h pr' f : Nat) : stepPass (mkState d m h (pr' + 1) 0 1 f 1 0 0 1 0) = mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1 := by
  unfold stepPass
  rw [stepAPP_inactive,
    show stepDIVB (mkState d m h (pr' + 1) 0 1 f 1 0 0 1 0) = mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1 by
      simp only [stepDIVB]; rw [stepOp6_one, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
    stepCEVEN_inactive,
    show stepDIVA (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1 by
      simp only [stepDIVA]; rw [stepOp17_zero_x,
      show stepOp18 (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1 by simp_op stepOp18,
      show stepOp19 (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1 by simp_op stepOp19,
      show stepOp20 (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1 by cases m <;> simp_op stepOp20,
      show stepOp21 (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1 by simp_op stepOp21],
    show stepREL (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1 by
      simp only [stepREL]; rw [show stepOp22 (mkState d m h (pr' + 1) 0 0 f 1 0 0 0 1) = mkState d m h 0 0 (pr' + 1) f 1 0 (pr' + 1) 0 1 by simp_op stepOp22,
      show stepOp23 (mkState d m h 0 0 (pr' + 1) f 1 0 (pr' + 1) 0 1) = mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1 by simp_op stepOp23]]
theorem pass_reload_2 (d m h pr' f : Nat) : stepPass (mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1) = mkState d m h (pr' + 1) 1 pr' f 1 0 0 1 0 := by
  unfold stepPass
  rw [stepAPP_inactive, stepDIVB_inactive, stepCEVEN_inactive,
    show stepDIVA (mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1) = mkState d m h (pr' + 1) 1 pr' f 1 0 0 1 0 by
      simp only [stepDIVA]; rw [stepOp17_succ, stepOp18_zero _ rfl, stepOp19_zero _ rfl, stepOp20_zero _ rfl, stepOp21_zero _ rfl],
    stepREL_inactive]
theorem pass_cmd1 (d m' h pr c' : Nat) : stepPass (mkState d (m' + 1) h pr (c' + 1) 1 0 1 0 0 1 0) = mkState d (m' + 1) h pr 0 (c' + 1) 1 1 0 0 1 0 := by
  unfold stepPass
  rw [stepAPP_inactive,
    show stepDIVB (mkState d (m' + 1) h pr (c' + 1) 1 0 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 0 1 0 0 0 1 by
      simp only [stepDIVB]; rw [stepOp6_one, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
    stepCEVEN_inactive,
    show stepDIVA (mkState d (m' + 1) h pr (c' + 1) 0 0 1 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 1 1 0 0 1 0 by
      simp only [stepDIVA]; rw [stepOp17_zero_x,
      show stepOp18 (mkState d (m' + 1) h pr (c' + 1) 0 0 1 0 0 0 1) = mkState d (m' + 1) h pr (c' + 1) 0 0 1 0 0 0 1 by simp_op stepOp18,
      show stepOp19 (mkState d (m' + 1) h pr (c' + 1) 0 0 1 0 0 0 1) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 0 0 0 1 by simp_op stepOp19,
      show stepOp20 (mkState d (m' + 1) h pr (c' + 1) 0 1 0 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 1 0 0 0 0 1 by simp_op stepOp20,
      show stepOp21 (mkState d (m' + 1) h pr 0 (c' + 1) 1 0 0 0 0 1) = mkState d (m' + 1) h pr 0 (c' + 1) 1 1 0 0 1 0 by simp_op stepOp21],
    stepREL_inactive]
theorem pass_arg0 (d m' h pr c' : Nat) : stepPass (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 0 1 0 0 := by
  unfold stepPass
  rw [stepAPP_inactive,
    show stepDIVB (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0 by
      simp only [stepDIVB]; rw [stepOp6_zero_x,
      show stepOp7 (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0 by simp_op stepOp7,
      stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
    show stepCEVEN (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 0 1 0 0 by
      simp only [stepCEVEN]; rw [show stepOp13 (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp13,
      stepOp14_zero _ rfl, stepOp15_zero _ rfl, stepOp16_zero _ rfl],
    stepDIVA_inactive, stepREL_inactive]
theorem pass_arg1 (d m' h pr c' : Nat) : stepPass (mkState d (m' + 1) h pr (c' + 1) 1 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 1 1 0 0 := by
  unfold stepPass
  rw [stepAPP_inactive,
    show stepDIVB (mkState d (m' + 1) h pr (c' + 1) 1 1 1 0 0 1 0) = mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 0 1 by
      simp only [stepDIVB]; rw [stepOp6_one, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
    stepCEVEN_inactive,
    show stepDIVA (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 0 1) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 1 1 0 0 by
      simp only [stepDIVA]; rw [stepOp17_zero_x,
      show stepOp18 (mkState d (m' + 1) h pr (c' + 1) 0 1 1 0 0 0 1) = mkState d (m' + 1) h pr (c' + 1) 0 1 0 1 1 0 0 by simp_op stepOp18,
      stepOp19_zero _ rfl, stepOp20_zero _ rfl, stepOp21_zero _ rfl],
    stepREL_inactive]

theorem pass_append (d m' h pr c' arg : Nat) (hh : h = 0 ∨ h = 1) (ha : arg = 0 ∨ arg = 1) :
    stepPass (mkState d (m' + 1) h pr (c' + 1) 0 1 0 arg 1 0 0) =
      (if h = 1 then mkState (d + arg * (m' + 1)) (2 * (m' + 1)) 1 pr 0 (c' + 1) 0 1 0 0 1 0
       else mkState d (m' + 1) 0 pr 0 (c' + 1) 0 1 0 0 1 0) := by
  rcases hh with rfl | rfl <;> rcases ha with rfl | rfl <;> unfold stepPass
  · rw [show stepAPP (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 0 0 1 by
          simp only [stepAPP]; rw [stepOp0_zero _ rfl,
          show stepOp1 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp1,
          show stepOp2 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp2,
          show stepOp3 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp3,
          show stepOp4 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp4,
          show stepOp5 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp5],
        stepDIVB_inactive, stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]; simp
  · rw [show stepAPP (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 1 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 0 0 1 by
          simp only [stepAPP]; rw [show stepOp0 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 1 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 1 1 0 0 by simp_op stepOp0,
          show stepOp1 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 1 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 1 1 0 0 by simp_op stepOp1,
          show stepOp2 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 1 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp2,
          show stepOp3 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp3,
          show stepOp4 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp4,
          show stepOp5 (mkState d (m' + 1) 0 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp5],
        stepDIVB_inactive, stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]; simp
  · have hm2 : (m' + 1) + (m' + 1) = (2 * m' + 1) + 1 := by omega
    rw [show stepAPP (mkState d (m' + 1) 1 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d ((2 * m' + 1) + 1) 1 pr (c' + 1) 0 0 0 0 0 0 1 by
          simp only [stepAPP]; rw [stepOp0_zero _ rfl,
          show stepOp1 (mkState d (m' + 1) 1 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d 0 1 pr (c' + 1) (m' + 1) 1 0 0 1 0 0 by simp_op stepOp1,
          show stepOp2 (mkState d 0 1 pr (c' + 1) (m' + 1) 1 0 0 1 0 0) = mkState d 0 1 pr (c' + 1) (m' + 1) 1 0 0 1 0 0 by simp_op stepOp2,
          show stepOp3 (mkState d 0 1 pr (c' + 1) (m' + 1) 1 0 0 1 0 0) = mkState d (m' + 1) 1 pr (c' + 1) 0 1 0 (m' + 1) 1 0 0 by simp_op stepOp3,
          show stepOp4 (mkState d (m' + 1) 1 pr (c' + 1) 0 1 0 (m' + 1) 1 0 0) = mkState d ((m' + 1) + (m' + 1)) 1 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp4,
          show stepOp5 (mkState d ((m' + 1) + (m' + 1)) 1 pr (c' + 1) 0 1 0 0 1 0 0) = mkState d ((m' + 1) + (m' + 1)) 1 pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp5, hm2],
        stepDIVB_inactive, stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]
    simp only [ite_true]; congr 1 <;> omega
  · have hm2 : (m' + 1) + (m' + 1) = (2 * m' + 1) + 1 := by omega
    rw [show stepAPP (mkState d (m' + 1) 1 pr (c' + 1) 0 1 0 1 1 0 0) = mkState (d + (m' + 1)) ((2 * m' + 1) + 1) 1 pr (c' + 1) 0 0 0 0 0 0 1 by
          simp only [stepAPP]; rw [show stepOp0 (mkState d (m' + 1) 1 pr (c' + 1) 0 1 0 1 1 0 0) = mkState (d + (m' + 1)) 0 1 pr (c' + 1) (m' + 1) 1 0 1 1 0 0 by simp_op stepOp0,
          show stepOp1 (mkState (d + (m' + 1)) 0 1 pr (c' + 1) (m' + 1) 1 0 1 1 0 0) = mkState (d + (m' + 1)) 0 1 pr (c' + 1) (m' + 1) 1 0 1 1 0 0 by simp_op stepOp1,
          show stepOp2 (mkState (d + (m' + 1)) 0 1 pr (c' + 1) (m' + 1) 1 0 1 1 0 0) = mkState (d + (m' + 1)) 0 1 pr (c' + 1) (m' + 1) 1 0 0 1 0 0 by simp_op stepOp2,
          show stepOp3 (mkState (d + (m' + 1)) 0 1 pr (c' + 1) (m' + 1) 1 0 0 1 0 0) = mkState (d + (m' + 1)) (m' + 1) 1 pr (c' + 1) 0 1 0 (m' + 1) 1 0 0 by simp_op stepOp3,
          show stepOp4 (mkState (d + (m' + 1)) (m' + 1) 1 pr (c' + 1) 0 1 0 (m' + 1) 1 0 0) = mkState (d + (m' + 1)) ((m' + 1) + (m' + 1)) 1 pr (c' + 1) 0 1 0 0 1 0 0 by simp_op stepOp4,
          show stepOp5 (mkState (d + (m' + 1)) ((m' + 1) + (m' + 1)) 1 pr (c' + 1) 0 1 0 0 1 0 0) = mkState (d + (m' + 1)) ((m' + 1) + (m' + 1)) 1 pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp5, hm2],
        stepDIVB_inactive, stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]
    simp only [ite_true]; congr 1 <;> omega

theorem pass_cmd0_start (d m h pr c' : Nat) : stepPass (mkState d m h pr (c' + 1) 0 0 1 0 0 1 0) = mkState d 0 0 pr (c' + 1) m 0 0 1 0 1 0 := by
  unfold stepPass
  rw [stepAPP_inactive,
    show stepDIVB (mkState d m h pr (c' + 1) 0 0 1 0 0 1 0) = mkState d m h pr (c' + 1) 0 0 1 0 0 1 0 by
      simp only [stepDIVB]; rw [stepOp6_zero_x,
      show stepOp7 (mkState d m h pr (c' + 1) 0 0 1 0 0 1 0) = mkState d m h pr (c' + 1) 0 0 1 0 0 1 0 by simp_op stepOp7,
      stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
    show stepCEVEN (mkState d m h pr (c' + 1) 0 0 1 0 0 1 0) = mkState d 0 0 pr (c' + 1) m 0 0 1 0 1 0 by
      simp only [stepCEVEN]; rw [show stepOp13 (mkState d m h pr (c' + 1) 0 0 1 0 0 1 0) = mkState d m h pr (c' + 1) 0 0 1 0 0 1 0 by simp_op stepOp13,
      show stepOp14 (mkState d m h pr (c' + 1) 0 0 1 0 0 1 0) = mkState d m 0 pr (c' + 1) 0 0 1 0 0 1 0 by simp_op stepOp14,
      show stepOp15 (mkState d m 0 pr (c' + 1) 0 0 1 0 0 1 0) = mkState d 0 0 pr (c' + 1) m 0 1 0 0 1 0 by simp_op stepOp15,
      show stepOp16 (mkState d 0 0 pr (c' + 1) m 0 1 0 0 1 0) = mkState d 0 0 pr (c' + 1) m 0 0 1 0 1 0 by simp_op stepOp16],
    stepDIVA_inactive, stepREL_inactive]
theorem pass_del_halt (pr c' : Nat) : stepPass (mkState 0 0 0 pr (c' + 1) 1 0 0 1 0 1 0) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 := by
  unfold stepPass
  rw [show stepAPP (mkState 0 0 0 pr (c' + 1) 1 0 0 1 0 1 0) = mkState 0 0 0 pr (c' + 1) 1 0 0 1 0 1 0 by
        simp only [stepAPP]; rw [show stepOp0 (mkState 0 0 0 pr (c' + 1) 1 0 0 1 0 1 0) = mkState 0 0 0 pr (c' + 1) 1 0 0 1 0 1 0 by simp_op stepOp0,
        stepOp1_zero _ rfl, stepOp2_zero _ rfl, stepOp3_zero _ rfl, stepOp4_zero _ rfl, stepOp5_zero _ rfl],
      show stepDIVB (mkState 0 0 0 pr (c' + 1) 1 0 0 1 0 1 0) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by
        simp only [stepDIVB]; rw [stepOp6_one, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl,
        show stepOp10 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp10,
        show stepOp11 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp11,
        show stepOp12 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp12],
      stepCEVEN_inactive,
      show stepDIVA (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by
        simp only [stepDIVA]; rw [stepOp17_zero_x,
        show stepOp18 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp18,
        show stepOp19 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp19,
        show stepOp20 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp20,
        show stepOp21 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp21],
      show stepREL (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by
        simp only [stepREL]; rw [show stepOp22 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp22,
        show stepOp23 (mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1) = mkState 0 0 0 pr (c' + 1) 0 0 0 1 0 0 1 by simp_op stepOp23]]
theorem div_m_loop (q : Nat) (d m pr c x : Nat) : runSteps q (mkState d m 0 pr c (2 * q + x) 0 0 1 0 1 0) = mkState d (m + q) 0 pr c x 0 0 1 0 1 0 := by
  induction q generalizing m with
  | zero => simp [runSteps]
  | succ k ih =>
    have h1 : 2 * (k + 1) + x = (2 * k + x) + 2 := by omega
    have h2 : m + (k + 1) = (m + 1) + k := by omega
    rw [h1, runSteps]; unfold stepPass
    rw [show stepAPP (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 1 0 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 1 0 1 0 by
          simp only [stepAPP]; rw [show stepOp0 (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 1 0 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 1 0 1 0 by simp_op stepOp0,
          stepOp1_zero _ rfl, stepOp2_zero _ rfl, stepOp3_zero _ rfl, stepOp4_zero _ rfl, stepOp5_zero _ rfl],
        show stepDIVB (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 1 0 1 0) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by
          simp only [stepDIVB]; rw [stepOp6_ge2, stepOp7_zero _ rfl, stepOp8_zero _ rfl, stepOp9_zero _ rfl,
          show stepOp10 (mkState d m 0 pr c ((2 * k + x) + 1) 0 0 1 0 0 1) = mkState d m 0 pr c ((2 * k + x) + 1) 0 0 1 0 0 1 by simp_op stepOp10,
          show stepOp11 (mkState d m 0 pr c ((2 * k + x) + 1) 0 0 1 0 0 1) = mkState d m 0 pr c ((2 * k + x) + 1) 0 0 1 0 0 1 by simp_op stepOp11,
          show stepOp12 (mkState d m 0 pr c ((2 * k + x) + 1) 0 0 1 0 0 1) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by cases (2 * k + x) <;> simp_op stepOp12],
        show stepCEVEN (mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by
          simp only [stepCEVEN]; rw [show stepOp13 (mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by simp_op stepOp13,
          show stepOp14 (mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by simp_op stepOp14,
          show stepOp15 (mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by simp_op stepOp15,
          show stepOp16 (mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0) = mkState d (m + 1) 0 pr c (2 * k + x) 0 0 1 0 1 0 by simp_op stepOp16],
        stepDIVA_inactive, stepREL_inactive, h2]
    exact ih (m + 1)
theorem pass_del_m_done (d m pr c : Nat) : stepPass (mkState d m 0 pr c 0 0 0 1 0 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 := by
  unfold stepPass
  rw [show stepAPP (mkState d m 0 pr c 0 0 0 1 0 1 0) = mkState d m 0 pr c 0 0 0 1 0 1 0 by
        simp only [stepAPP]; rw [show stepOp0 (mkState d m 0 pr c 0 0 0 1 0 1 0) = mkState d m 0 pr c 0 0 0 1 0 1 0 by simp_op stepOp0,
        stepOp1_zero _ rfl, stepOp2_zero _ rfl, stepOp3_zero _ rfl, stepOp4_zero _ rfl, stepOp5_zero _ rfl],
      show stepDIVB (mkState d m 0 pr c 0 0 0 1 0 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by
        simp only [stepDIVB]; rw [stepOp6_zero_x,
        show stepOp7 (mkState d m 0 pr c 0 0 0 1 0 1 0) = mkState d m 0 pr c 0 0 0 1 0 1 0 by simp_op stepOp7,
        stepOp8_zero _ rfl, stepOp9_zero _ rfl,
        show stepOp10 (mkState d m 0 pr c 0 0 0 1 0 1 0) = mkState 0 m 0 pr c d 0 0 1 0 1 0 by simp_op stepOp10,
        show stepOp11 (mkState 0 m 0 pr c d 0 0 1 0 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by simp_op stepOp11,
        stepOp12_zero _ rfl],
      show stepCEVEN (mkState 0 m 0 pr c d 0 0 0 1 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by
        simp only [stepCEVEN]; rw [show stepOp13 (mkState 0 m 0 pr c d 0 0 0 1 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by simp_op stepOp13,
        show stepOp14 (mkState 0 m 0 pr c d 0 0 0 1 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by simp_op stepOp14,
        show stepOp15 (mkState 0 m 0 pr c d 0 0 0 1 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by simp_op stepOp15,
        show stepOp16 (mkState 0 m 0 pr c d 0 0 0 1 1 0) = mkState 0 m 0 pr c d 0 0 0 1 1 0 by simp_op stepOp16],
      stepDIVA_inactive, stepREL_inactive]
theorem div_d_loop (q : Nat) (d m pr c x : Nat) : runSteps q (mkState d m 0 pr c (2 * q + x) 0 0 0 1 1 0) = mkState (d + q) m 0 pr c x 0 0 0 1 1 0 := by
  induction q generalizing d with
  | zero => simp [runSteps]
  | succ k ih =>
    have h1 : 2 * (k + 1) + x = (2 * k + x) + 2 := by omega
    have h2 : d + (k + 1) = (d + 1) + k := by omega
    rw [h1, runSteps]; unfold stepPass
    rw [show stepAPP (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0 by
          simp only [stepAPP]; rw [stepOp0_zero _ rfl,
          show stepOp1 (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0 by simp_op stepOp1,
          show stepOp2 (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0 by simp_op stepOp2,
          show stepOp3 (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0 by simp_op stepOp3,
          show stepOp4 (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0 by simp_op stepOp4,
          show stepOp5 (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0 by simp_op stepOp5],
        show stepDIVB (mkState d m 0 pr c ((2 * k + x) + 2) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by
          simp only [stepDIVB]; rw [stepOp6_ge2, stepOp7_zero _ rfl,
          show stepOp8 (mkState d m 0 pr c ((2 * k + x) + 1) 0 0 0 1 0 1) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by cases (2 * k + x) <;> simp_op stepOp8,
          show stepOp9 (mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by simp_op stepOp9,
          stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
        show stepCEVEN (mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by
          simp only [stepCEVEN]; rw [show stepOp13 (mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by simp_op stepOp13,
          show stepOp14 (mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by simp_op stepOp14,
          show stepOp15 (mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by simp_op stepOp15,
          show stepOp16 (mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0) = mkState (d + 1) m 0 pr c (2 * k + x) 0 0 0 1 1 0 by simp_op stepOp16],
        stepDIVA_inactive, stepREL_inactive, h2]
    exact ih (d + 1)

theorem pass_del_d_done (d m' pr c' r : Nat) (hr : r = 0 ∨ r = 1) :
    stepPass (mkState d (m' + 1) 0 pr (c' + 1) r 0 0 0 1 1 0) = mkState d (m' + 1) r pr 0 (c' + 1) 0 1 0 0 1 0 := by
  rcases hr with rfl | rfl <;> unfold stepPass
  · rw [show stepAPP (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0 by
          simp only [stepAPP]; rw [stepOp0_zero _ rfl,
          show stepOp1 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0 by simp_op stepOp1,
          show stepOp2 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0 by simp_op stepOp2,
          show stepOp3 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0 by simp_op stepOp3,
          show stepOp4 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0 by simp_op stepOp4,
          show stepOp5 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0 by simp_op stepOp5],
        show stepDIVB (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 0 0 1 by
          simp only [stepDIVB]; rw [stepOp6_zero_x,
          show stepOp7 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp7,
          stepOp8_zero _ rfl, stepOp9_zero _ rfl, stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
        stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]
  · rw [show stepAPP (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0 by
          simp only [stepAPP]; rw [stepOp0_zero _ rfl,
          show stepOp1 (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0 by simp_op stepOp1,
          show stepOp2 (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0 by simp_op stepOp2,
          show stepOp3 (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0 by simp_op stepOp3,
          show stepOp4 (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0 by simp_op stepOp4,
          show stepOp5 (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0 by simp_op stepOp5],
        show stepDIVB (mkState d (m' + 1) 0 pr (c' + 1) 1 0 0 0 1 1 0) = mkState d (m' + 1) 1 pr (c' + 1) 0 0 0 0 0 0 1 by
          simp only [stepDIVB]; rw [stepOp6_one, stepOp7_zero _ rfl,
          show stepOp8 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 0 1) = mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 0 1 by simp_op stepOp8,
          show stepOp9 (mkState d (m' + 1) 0 pr (c' + 1) 0 0 0 0 1 0 1) = mkState d (m' + 1) 1 pr (c' + 1) 0 0 0 0 0 0 1 by simp_op stepOp9,
          stepOp10_zero _ rfl, stepOp11_zero _ rfl, stepOp12_zero _ rfl],
        stepCEVEN_inactive, stepDIVA_load, stepREL_inactive]

-- Abstract Bitwise Cyclic Tag (BCT) specification & end-to-end simulation theorems
structure BctConfig where
  h : Nat
  d : Nat
  m : Nat
  p : Nat
  c : Nat
  deriving DecidableEq, Repr

def encodeBct (cfg : BctConfig) : State := mkState cfg.d cfg.m cfg.h (cfg.p - 1) 0 cfg.c 0 1 0 0 1 0
def encodeInit (cfg : BctConfig) : State := mkState cfg.d cfg.m cfg.h (cfg.p - 1) cfg.c 0 0 0 0 0 0 1
def encodeHalt (p c rm : Nat) : State := mkState 0 0 0 (p - 1) c 0 0 0 rm 0 0 1
def fetchBit (p c : Nat) : Nat × Nat := if c / 2 > 0 then (c % 2, c / 2) else (p % 2, p / 2)
def bctStep (cfg : BctConfig) : BctConfig :=
  let (cmd, c1) := fetchBit cfg.p cfg.c
  if cmd = 0 then { cfg with h := cfg.d % 2, d := cfg.d / 2, m := cfg.m / 2, c := c1 }
  else
    let (arg, c2) := fetchBit cfg.p c1
    if cfg.h = 1 then { cfg with d := cfg.d + arg * cfg.m, m := 2 * cfg.m, c := c2 } else { cfg with c := c2 }

theorem control_token_conserved_bct (cfg : BctConfig) : controlTokenSum (encodeBct cfg) = 1 := rfl
theorem control_token_conserved_init (cfg : BctConfig) : controlTokenSum (encodeInit cfg) = 1 := rfl
theorem control_token_conserved_halt (p c rm : Nat) : controlTokenSum (encodeHalt p c rm) = 1 := rfl
theorem halt_fixed_point (p c rm : Nat) : stepPass (encodeHalt p c rm) = encodeHalt p c rm := pass_halt_fixed (p - 1) c rm
theorem init_to_active (cfg : BctConfig) (hm : cfg.m >= 1) (hc : cfg.c >= 1) :
    stepPass (encodeInit cfg) = encodeBct cfg := by
  cases cfg with | mk h d m p c =>
  simp only [] at hm hc
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  exact pass_init_active d m' h (p - 1) c'

theorem fetchBit_snd_pos (p c : Nat) (hp : p >= 2) : (fetchBit p c).2 >= 1 := by unfold fetchBit; split <;> omega
theorem fetchBit_fst_bit (p c : Nat) : (fetchBit p c).1 = 0 ∨ (fetchBit p c).1 = 1 := by unfold fetchBit; split <;> omega

theorem fetch_to_rem (d m h p c f : Nat) (hp : p >= 2) (hc : c >= 1) :
    ∃ t, runSteps t (mkState d m h (p - 1) 0 c f 1 0 0 1 0) =
      mkState d m h (p - 1) (fetchBit p c).2 (fetchBit p c).1 f 1 0 0 1 0 := by
  by_cases hcz : c / 2 > 0
  · refine ⟨c / 2, ?_⟩
    have hsp : 2 * (c / 2) + c % 2 = c := by omega
    have hdiv := div_c_loop (c / 2) d m h (p - 1) 0 (c % 2) f
    rw [hsp, Nat.zero_add] at hdiv
    rw [hdiv]; simp only [fetchBit, hcz, ite_true]
  · have hc1 : c = 1 := by omega
    subst hc1
    obtain ⟨pr', hpr'⟩ : ∃ pr', p - 1 = pr' + 1 := ⟨p - 2, by omega⟩
    have hsp : 2 * (pr' / 2) + pr' % 2 = pr' := by omega
    have hq : 1 + pr' / 2 = p / 2 := by omega
    have hr : pr' % 2 = p % 2 := by omega
    refine ⟨1 + 1 + (pr' / 2), ?_⟩
    rw [runSteps_add (1 + 1) (pr' / 2), runSteps_add 1 1, hpr']
    rw [show runSteps 1 (mkState d m h (pr' + 1) 0 1 f 1 0 0 1 0) = mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1 by simp only [runSteps, pass_reload_1],
      show runSteps 1 (mkState d m h (pr' + 1) 0 (pr' + 1) f 1 0 0 0 1) = mkState d m h (pr' + 1) 1 (2 * (pr' / 2) + pr' % 2) f 1 0 0 1 0 by simp only [runSteps, pass_reload_2, hsp],
      div_c_loop, hq, hr]
    simp only [fetchBit, hcz, ite_false]

theorem bct_step_halts (h p c : Nat) (hp : p >= 2) (hc : c >= 1) (hcmd : (fetchBit p c).1 = 0) :
    ∃ t, t >= 1 ∧ runSteps t (encodeBct ⟨h, 0, 1, p, c⟩) = encodeHalt p (fetchBit p c).2 1 := by
  obtain ⟨t1, hf1⟩ := fetch_to_rem 0 1 h p c 0 hp hc
  have hc1 := fetchBit_snd_pos p c hp
  obtain ⟨c1', hc1'⟩ : ∃ c1', (fetchBit p c).2 = c1' + 1 := ⟨(fetchBit p c).2 - 1, by omega⟩
  refine ⟨t1 + 1 + 1, by omega, ?_⟩
  rw [runSteps_add (t1 + 1) 1, runSteps_add t1 1]; dsimp only [encodeBct]; rw [hf1, hcmd, hc1']
  rw [show runSteps 1 (mkState 0 1 h (p - 1) (c1' + 1) 0 0 1 0 0 1 0) = mkState 0 0 0 (p - 1) (c1' + 1) 1 0 0 1 0 1 0 by simp only [runSteps, pass_cmd0_start]]
  simp only [runSteps, pass_del_halt, encodeHalt]

theorem bct_step_simulates (cfg : BctConfig) (hh : cfg.h = 0 ∨ cfg.h = 1)
    (hp : cfg.p >= 2) (hc : cfg.c >= 1) (hm : cfg.m >= 1)
    (hdel : (fetchBit cfg.p cfg.c).1 = 0 -> ∃ k, cfg.m = 2 * (k + 1)) :
    ∃ t, t >= 1 ∧ runSteps t (encodeBct cfg) = encodeBct (bctStep cfg) := by
  cases cfg with | mk h d m p c =>
  simp only [] at hh hp hc hm hdel
  obtain ⟨t1, hf1⟩ := fetch_to_rem d m h p c 0 hp hc
  have hc1 := fetchBit_snd_pos p c hp
  obtain ⟨c1', hc1'⟩ : ∃ c1', (fetchBit p c).2 = c1' + 1 := ⟨(fetchBit p c).2 - 1, by omega⟩
  rcases fetchBit_fst_bit p c with hcmd0 | hcmd1
  · obtain ⟨k, rfl⟩ := hdel hcmd0
    have hmsp : 2 * (k + 1) + 0 = 2 * (k + 1) := by omega
    have hdsp : 2 * (d / 2) + d % 2 = d := by omega
    have hdr : d % 2 = 0 ∨ d % 2 = 1 := by omega
    have hmhalf : 2 * (k + 1) / 2 = k + 1 := by omega
    refine ⟨t1 + 1 + (k + 1) + 1 + (d / 2) + 1, by omega, ?_⟩
    rw [runSteps_add (t1 + 1 + (k + 1) + 1 + (d / 2)) 1,
      runSteps_add (t1 + 1 + (k + 1) + 1) (d / 2),
      runSteps_add (t1 + 1 + (k + 1)) 1,
      runSteps_add (t1 + 1) (k + 1),
      runSteps_add t1 1]
    dsimp only [encodeBct]; rw [hf1, hcmd0, hc1']
    rw [show runSteps 1 (mkState d (2 * (k + 1)) h (p - 1) (c1' + 1) 0 0 1 0 0 1 0) = mkState d 0 0 (p - 1) (c1' + 1) (2 * (k + 1) + 0) 0 0 1 0 1 0 by simp only [runSteps, pass_cmd0_start, hmsp],
      div_m_loop, Nat.zero_add,
      show runSteps 1 (mkState d (k + 1) 0 (p - 1) (c1' + 1) 0 0 0 1 0 1 0) = mkState 0 (k + 1) 0 (p - 1) (c1' + 1) (2 * (d / 2) + d % 2) 0 0 0 1 1 0 by simp only [runSteps, pass_del_m_done, hdsp],
      div_d_loop, Nat.zero_add]
    simp only [runSteps, pass_del_d_done (d / 2) k (p - 1) c1' (d % 2) hdr, bctStep, hcmd0, ite_true, encodeBct, hmhalf, hc1']
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t2, hf2⟩ := fetch_to_rem d (m' + 1) h p (c1' + 1) 1 hp (by omega)
    have hc2 := fetchBit_snd_pos p (c1' + 1) hp
    obtain ⟨c2', hc2'⟩ : ∃ c2', (fetchBit p (c1' + 1)).2 = c2' + 1 := ⟨(fetchBit p (c1' + 1)).2 - 1, by omega⟩
    rcases fetchBit_fst_bit p (c1' + 1) with harg0 | harg1
    · refine ⟨t1 + 1 + t2 + 1 + 1, by omega, ?_⟩
      rw [runSteps_add (t1 + 1 + t2 + 1) 1, runSteps_add (t1 + 1 + t2) 1, runSteps_add (t1 + 1) t2, runSteps_add t1 1]
      dsimp only [encodeBct]; rw [hf1, hcmd1, hc1']
      rw [show runSteps 1 (mkState d (m' + 1) h (p - 1) (c1' + 1) 1 0 1 0 0 1 0) = mkState d (m' + 1) h (p - 1) 0 (c1' + 1) 1 1 0 0 1 0 by simp only [runSteps, pass_cmd1],
        hf2, harg0, hc2',
        show runSteps 1 (mkState d (m' + 1) h (p - 1) (c2' + 1) 0 1 1 0 0 1 0) = mkState d (m' + 1) h (p - 1) (c2' + 1) 0 1 0 0 1 0 0 by simp only [runSteps, pass_arg0]]
      simp only [runSteps, pass_append d m' h (p - 1) c2' 0 hh (Or.inl rfl), bctStep, hcmd1, hc1', harg0, hc2', show (1 = 0) = False from by decide, ite_false, encodeBct]
      rcases hh with rfl | rfl <;> simp
    · refine ⟨t1 + 1 + t2 + 1 + 1, by omega, ?_⟩
      rw [runSteps_add (t1 + 1 + t2 + 1) 1, runSteps_add (t1 + 1 + t2) 1, runSteps_add (t1 + 1) t2, runSteps_add t1 1]
      dsimp only [encodeBct]; rw [hf1, hcmd1, hc1']
      rw [show runSteps 1 (mkState d (m' + 1) h (p - 1) (c1' + 1) 1 0 1 0 0 1 0) = mkState d (m' + 1) h (p - 1) 0 (c1' + 1) 1 1 0 0 1 0 by simp only [runSteps, pass_cmd1],
        hf2, harg1, hc2',
        show runSteps 1 (mkState d (m' + 1) h (p - 1) (c2' + 1) 1 1 1 0 0 1 0) = mkState d (m' + 1) h (p - 1) (c2' + 1) 0 1 0 1 1 0 0 by simp only [runSteps, pass_arg1]]
      simp only [runSteps, pass_append d m' h (p - 1) c2' 1 hh (Or.inr rfl), bctStep, hcmd1, hc1', harg1, hc2', show (1 = 0) = False from by decide, ite_false, encodeBct]
      rcases hh with rfl | rfl <;> simp

end BlindUniversalBCT
"#,
    );
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 soundness proof
/// verifying step-by-step Bitwise Cyclic Tag (BCT) simulation by the 340-bit, 24-op, 12-var
/// Guarded Native BCT Universal `L0` Machine.
pub fn export_lean4_universal_bct_soundness() -> Result<String, String> {
    let mach = build_universal_bct_l0()?;
    let (w, m) = (mach.width, mach.ops_count);
    let raw_ctrl = |idx: usize| -> u32 {
        match idx {
            0 | 10..=12 => BCT_RAW_RM,
            1..=5 | 8 | 9 => BCT_RAW_RD,
            6 | 7 | 13..=16 => BCT_RAW_U,
            _ => BCT_RAW_P_TOK,
        }
    };
    let mut s = String::with_capacity(48_000);
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind v2.7.0 Wave 4 Universal BCT 340-bit L0 Proof Exporter\n\
         -- Standalone Lean 4.36.0 core soundness proof (kernel-checked, no external imports)\n\
         -- Compiled L0 PID: {} ({} bits L0 / {} bits Canonical, {} ops, {} vars, {} deltas, {} guards)\n\
         namespace BlindUniversalBCT\n\n\
         set_option linter.unusedSimpArgs false\n\
         set_option linter.unusedVariables false\n\n\
         private theorem not_add_one_le_zero (k : Nat) : ¬(k + 1 <= 0) := by omega\n",
        mach.pid_dec, mach.pid_bits, mach.canonical_pid_bits, m, w, mach.delta_count, mach.guard_count
    );
    emit_state_struct(&mut s, w);
    for (idx, op) in mach.ops.iter().enumerate() {
        emit_step_op_def(&mut s, &format!("stepOp{idx}"), w, op);
        let _ = writeln!(s);
    }
    let pat = (0..w)
        .map(|v| format!("x{v}"))
        .collect::<Vec<_>>()
        .join(" ");
    for (idx, op) in mach.ops.iter().enumerate() {
        emit_op_zero_lemma(
            &mut s,
            &format!("stepOp{idx}_zero"),
            idx,
            op,
            mach.var_of[raw_ctrl(idx) as usize],
            &pat,
        );
    }
    emit_block_defs_and_inactive(&mut s, &mach);
    emit_simulation_theorems(&mut s);
    Ok(s)
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 proof establishing
/// that every single-instruction (`k = 1`) `L0` TIPL program is idempotent
/// (`∀ (w : Nat) (op : L0Op w) (s : State w), stepOp op (stepOp op s) = stepOp op s`) and
/// stabilizes in `<= 1` pass, proving universal `L0` strictly requires `k >= 2` instructions.
#[must_use]
pub fn export_lean4_one_op_l0_bound() -> String {
    r#"-- Auto-generated by Blind v2.7.0 One-Op L0 Lower Bound Exporter
-- Standalone Lean 4.36.0 proof (kernel-checked, no external imports)
-- Proves universal L0 strictly requires k >= 2 instructions.
namespace BlindOneOpL0Bound

abbrev State (w : Nat) := Fin w -> Nat

inductive OpSources (w : Nat) where
  | one (s0 : Fin w) : OpSources w
  | two (s0 s1 : Fin w) (hne : s0 ≠ s1) : OpSources w

def OpSources.mem {w : Nat} (v : Fin w) : OpSources w -> Prop
  | .one s0 => v = s0
  | .two s0 s1 _ => v = s0 ∨ v = s1

structure L0Op (w : Nat) where
  sources : OpSources w
  guards : List (Fin w)
  targets : List (Fin w)
  disjoint_src_tgt : ∀ v, sources.mem v -> v ∉ targets
  disjoint_src_grd : ∀ v, sources.mem v -> v ∉ guards
  disjoint_grd_tgt : ∀ v, v ∈ guards -> v ∉ targets

def guardsHold {w : Nat} (gs : List (Fin w)) (s : State w) : Bool :=
  gs.all (fun g => decide (s g > 0))

def fireAmt {w : Nat} (srcs : OpSources w) (s : State w) : Nat :=
  match srcs with
  | .one s0 => s s0
  | .two s0 s1 _ => Nat.min (s s0) (s s1)

def addTargets {w : Nat} (ts : List (Fin w)) (amt : Nat) (s : State w) : State w :=
  fun v => s v + (ts.count v) * amt

def subSources {w : Nat} (srcs : OpSources w) (amt : Nat) (s : State w) : State w :=
  match srcs with
  | .one s0 => fun v => if v = s0 then s v - amt else s v
  | .two s0 s1 _ => fun v => if v = s0 ∨ v = s1 then s v - amt else s v

def stepOp {w : Nat} (op : L0Op w) (s : State w) : State w :=
  if guardsHold op.guards s then
    let d := fireAmt op.sources s
    addTargets op.targets d (subSources op.sources d s)
  else
    s

def runOneOp {w : Nat} (op : L0Op w) : Nat -> State w -> State w
  | 0, s => s
  | n + 1, s => runOneOp op n (stepOp op s)

private theorem addTargets_zero {w : Nat} (ts : List (Fin w)) (s : State w) :
    addTargets ts 0 s = s := by funext v; simp [addTargets]

private theorem subSources_zero {w : Nat} (srcs : OpSources w) (s : State w) :
    subSources srcs 0 s = s := by
  cases srcs with
  | one s0 => funext v; by_cases hv : v = s0 <;> simp [subSources, hv]
  | two s0 s1 _ => funext v; by_cases hv : v = s0 ∨ v = s1 <;> simp [subSources, hv]

private theorem fireAmt_after_fire_zero {w : Nat} (op : L0Op w) (s : State w) :
    let d := fireAmt op.sources s
    fireAmt op.sources (addTargets op.targets d (subSources op.sources d s)) = 0 := by
  cases hsrc : op.sources with
  | one s0 =>
    have hcnt : op.targets.count s0 = 0 :=
      List.count_eq_zero.mpr (op.disjoint_src_tgt s0 (by simp [hsrc, OpSources.mem]))
    simp [fireAmt, addTargets, subSources, hcnt]
  | two s0 s1 _ =>
    have hcnt0 : op.targets.count s0 = 0 :=
      List.count_eq_zero.mpr (op.disjoint_src_tgt s0 (by simp [hsrc, OpSources.mem]))
    have hcnt1 : op.targets.count s1 = 0 :=
      List.count_eq_zero.mpr (op.disjoint_src_tgt s1 (by simp [hsrc, OpSources.mem]))
    simp only [fireAmt, addTargets, subSources, hcnt0, hcnt1, Nat.zero_mul, Nat.add_zero,
      true_or, or_true, ite_true, Nat.min_def]
    split <;> split <;> omega

theorem one_op_l0_idempotent :
    ∀ (w : Nat) (op : L0Op w) (s : State w), stepOp op (stepOp op s) = stepOp op s := by
  intro w op s
  unfold stepOp
  by_cases hg : guardsHold op.guards s = true
  · simp only [hg, ite_true]
    by_cases hg2 : guardsHold op.guards
        (addTargets op.targets (fireAmt op.sources s) (subSources op.sources (fireAmt op.sources s) s)) = true
    · simp only [hg2, ite_true]
      rw [fireAmt_after_fire_zero op s, subSources_zero, addTargets_zero]
    · simp [hg2]
  · simp [hg]

theorem one_op_l0_stabilizes (w : Nat) (op : L0Op w) (s : State w) (n : Nat) :
    runOneOp op (n + 1) s = stepOp op s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => rw [runOneOp, ih (stepOp op s), one_op_l0_idempotent]

theorem one_op_cannot_step_twice (w : Nat) (op : L0Op w) (s : State w) :
    ¬(runOneOp op 2 s ≠ runOneOp op 1 s) := by
  intro hne; apply hne
  rw [one_op_l0_stabilizes w op s 1, one_op_l0_stabilizes w op s 0]

end BlindOneOpL0Bound
"#
    .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exported_lean4_proofs_have_zero_axioms_and_zero_sorry() {
        let bct_lean = export_lean4_universal_bct_soundness().unwrap();
        assert!(!bct_lean.contains("axiom "));
        assert!(!bct_lean.contains("sorry"));
        assert!(!bct_lean.contains("native_decide"));
        assert!(bct_lean.contains("theorem stepPass_eq_flat"));
        assert!(bct_lean.contains("theorem halt_fixed_point"));
        assert!(bct_lean.contains("theorem bct_step_halts"));
        assert!(bct_lean.contains("theorem bct_step_simulates"));
        assert!(bct_lean.contains("theorem control_token_conserved_bct"));

        let bound_lean = export_lean4_one_op_l0_bound();
        assert!(!bound_lean.contains("axiom "));
        assert!(!bound_lean.contains("sorry"));
        assert!(!bound_lean.contains("native_decide"));
        assert!(bound_lean.contains(
            "∀ (w : Nat) (op : L0Op w) (s : State w), stepOp op (stepOp op s) = stepOp op s"
        ));
        assert!(bound_lean.contains("theorem one_op_l0_stabilizes"));
        assert!(bound_lean.contains("theorem one_op_cannot_step_twice"));

        #[cfg(not(target_arch = "wasm32"))]
        if std::env::var_os("BLIND_DUMP_BCT_LEAN").is_some() {
            let tmp = std::env::temp_dir();
            std::fs::write(tmp.join("bct_340_sound.lean"), &bct_lean).unwrap();
            std::fs::write(tmp.join("one_op_bound.lean"), &bound_lean).unwrap();
        }
    }
}
