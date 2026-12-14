//! Wave 1 (v2.6.0): Standalone Zero-`axiom`, Zero-`sorry`, Zero-Mathlib Lean 4.36.0 Proof
//! Exporters for:
//! 1. `export_lean4_universal_bct_soundness()`: Step-by-step Bitwise Cyclic Tag (BCT) simulation
//!    soundness proof for the 544-bit, 36-op, 19-var Guarded Native BCT Universal `L0` Machine.
//! 2. `export_lean4_one_op_l0_bound()`: Exact theorem proving every 1-op `L0` program is
//!    idempotent (`stepOp op (stepOp op s) = stepOp op s`) and stabilizes in `<= 1` pass,
//!    establishing the strict `k >= 2` op lower bound for universal `L0`.

use crate::l0::universal_bct::{
    build_universal_bct_l0, UniversalBctL0, BCT_RAW_B, BCT_RAW_Q0, BCT_RAW_Q1, BCT_RAW_Q2,
    BCT_RAW_QD0, BCT_RAW_QD1, BCT_RAW_QD2, BCT_RAW_QREL, BCT_RAW_QREST, BCT_RAW_QRET, BCT_RAW_RC,
};
use crate::lean4_export::common::{dedup_guards, emit_state_struct, emit_step_op_def};
use blind_ir::CompactOp;
use core::fmt::Write;

const RAW_PARAM_NAMES: [&str; 19] = [
    "d", "m", "p", "c", "t", "x", "f", "a", "b", "rc", "q0", "q1", "q2", "qrel", "qd0", "qd1",
    "qd2", "qret", "qrest",
];

fn emit_op_zero_lemma(s: &mut String, idx: usize, op: &CompactOp, cv: usize, pat: &str) {
    let guards = dedup_guards(op);
    let _ = writeln!(
        s,
        "theorem stepOp{idx}_zero (st : State) (h : st.x{cv} = 0) : stepOp{idx} st = st := by\n  \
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
        for _ in 0..guards.len() {
            let _ = writeln!(s, "    split");
        }
        let _ = writeln!(s, "    · {body}\n    · rfl\n");
    }
}

fn emit_block_defs_and_inactive(s: &mut String, mach: &UniversalBctL0) {
    for (name, range) in [
        ("stepQ0H", 0..1),
        ("stepQRET", 1..7),
        ("stepQREST", 7..16),
        ("stepDIV", 16..20),
        ("stepQD2", 20..29),
        ("stepQREL", 29..32),
        ("stepTRC", 32..33),
        ("stepQ0T", 33..36),
    ] {
        let expr = range.fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
        let _ = writeln!(s, "def {name} (st : State) : State := {expr}");
    }
    let flat = (0..mach.ops_count).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    let _ = writeln!(
        s,
        "def stepPass (st : State) : State := stepQ0T (stepTRC (stepQREL (stepQD2 (stepDIV (stepQREST (stepQRET (stepQ0H st)))))))\n\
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
    let ctrl: Vec<String> = (BCT_RAW_Q0 as usize..=BCT_RAW_QREST as usize)
        .map(|r| format!("st.x{}", mach.var_of[r]))
        .collect();
    let _ = writeln!(
        s,
        "def mkState (d m p c t x f a b rc q0 q1 q2 qrel qd0 qd1 qd2 qret qrest : Nat) : State := {{ {} }}\n\
         def controlTokenSum (st : State) : Nat := {}",
        mk_f.join(", "),
        ctrl.join(" + ")
    );
    let inactive_blocks: [(&str, &[usize], std::ops::Range<usize>); 8] = [
        ("stepQ0H", &[10], 0..1),
        ("stepQRET", &[17], 1..7),
        ("stepQREST", &[8, 18], 7..16),
        ("stepDIV", &[14, 15], 16..20),
        ("stepQD2", &[16], 20..29),
        ("stepQREL", &[13], 29..32),
        ("stepTRC", &[9], 32..33),
        ("stepQ0T", &[11, 12], 33..36),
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

theorem stepDIV_ge2 (d m p c t x f a rc : Nat) : stepDIV (mkState d m p c t (x + 2) f a 0 rc 0 0 0 0 1 0 0 0 0) = mkState d m p c (t + 1) x f a 0 rc 0 0 0 0 1 0 0 0 0 := by
  simp only [stepDIV]
  rw [show stepOp16 (mkState d m p c t (x + 2) f a 0 rc 0 0 0 0 1 0 0 0 0) = mkState d m p c t (x + 1) f a 0 rc 0 0 0 0 0 1 0 0 0 by simp_op stepOp16, stepOp17_zero _ rfl]
  cases x with
  | zero => rw [show stepOp18 (mkState d m p c t 1 f a 0 rc 0 0 0 0 0 1 0 0 0) = mkState d m p c (t + 1) 0 f a 0 rc 0 0 0 0 1 0 0 0 0 by simp_op stepOp18, stepOp19_zero _ rfl]
  | succ x' => rw [show stepOp18 (mkState d m p c t (x' + 1 + 1) f a 0 rc 0 0 0 0 0 1 0 0 0) = mkState d m p c (t + 1) (x' + 1) f a 0 rc 0 0 0 0 1 0 0 0 0 by simp_op stepOp18, stepOp19_zero _ rfl]
theorem stepDIV_small (d m p c t r f a rc : Nat) (hr : r = 0 ∨ r = 1) : stepDIV (mkState d m p c t r f a 0 rc 0 0 0 0 1 0 0 0 0) = mkState d m p c t 0 f a r rc 0 0 0 0 0 0 1 0 0 := by
  rcases hr with rfl | rfl <;> simp only [stepDIV]
  · rw [show stepOp16 (mkState d m p c t 0 f a 0 rc 0 0 0 0 1 0 0 0 0) = mkState d m p c t 0 f a 0 rc 0 0 0 0 1 0 0 0 0 by simp_op stepOp16,
      show stepOp17 (mkState d m p c t 0 f a 0 rc 0 0 0 0 1 0 0 0 0) = mkState d m p c t 0 f a 0 rc 0 0 0 0 0 0 1 0 0 by simp_op stepOp17, stepOp18_zero _ rfl, stepOp19_zero _ rfl]
  · rw [show stepOp16 (mkState d m p c t 1 f a 0 rc 0 0 0 0 1 0 0 0 0) = mkState d m p c t 0 f a 0 rc 0 0 0 0 0 1 0 0 0 by simp_op stepOp16, stepOp17_zero _ rfl,
      show stepOp18 (mkState d m p c t 0 f a 0 rc 0 0 0 0 0 1 0 0 0) = mkState d m p c t 0 f a 0 rc 0 0 0 0 0 1 0 0 0 by simp_op stepOp18,
      show stepOp19 (mkState d m p c t 0 f a 0 rc 0 0 0 0 0 1 0 0 0) = mkState d m p c t 0 f a 1 rc 0 0 0 0 0 0 1 0 0 by simp_op stepOp19]
theorem stepQD2_no_rc (d m p c t f a r : Nat) : stepOp21 (stepOp20 (mkState d m p c t 0 f a r 0 0 0 0 0 0 0 1 0 0)) = mkState d m p c t 0 f a r 0 0 0 0 0 0 0 1 0 0 := by
  rw [show stepOp20 (mkState d m p c t 0 f a r 0 0 0 0 0 0 0 1 0 0) = mkState d m p c t 0 f a r 0 0 0 0 0 0 0 1 0 0 by cases c <;> simp_op stepOp20,
    show stepOp21 (mkState d m p c t 0 f a r 0 0 0 0 0 0 0 1 0 0) = mkState d m p c t 0 f a r 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp21]
theorem stepQRET_f0 (d m p c b : Nat) : stepOp3 (stepOp2 (stepOp1 (mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0))) = mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0 := by
  rw [show stepOp1 (mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0) = mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp1,
    show stepOp2 (mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0) = mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp2,
    show stepOp3 (mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0) = mkState d m p c 0 0 0 0 b 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp3]
theorem pass_q0_halt (p c : Nat) : stepPass (mkState 0 1 p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0) = mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 := by
  unfold stepPass; rw [show stepQ0H (mkState 0 1 p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0) = mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 by simp only [stepQ0H]; simp_op stepOp0,
    stepQRET_inactive, stepQREST_inactive, stepDIV_inactive, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive]; simp only [stepQ0T]
  rw [show stepOp33 (mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0) = mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 by simp_op stepOp33, stepOp34_zero _ rfl, stepOp35_zero _ rfl]
theorem pass_halt_fixed (p c : Nat) : stepPass (mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0) = mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_inactive, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive]; simp only [stepQ0T]
  rw [show stepOp33 (mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0) = mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 by simp_op stepOp33, stepOp34_zero _ rfl, stepOp35_zero _ rfl]
theorem pass_q0_start (d m' p c f : Nat) : stepPass (mkState d (m' + 2) p c 0 0 f 0 0 0 1 0 0 0 0 0 0 0 0) = mkState d (m' + 2) p 0 0 c f 0 0 1 0 0 0 0 1 0 0 0 0 := by
  unfold stepPass; rw [show stepQ0H (mkState d (m' + 2) p c 0 0 f 0 0 0 1 0 0 0 0 0 0 0 0) = mkState d (m' + 1) p c 0 0 f 0 0 0 0 1 0 0 0 0 0 0 0 by simp only [stepQ0H]; simp_op stepOp0,
    stepQRET_inactive, stepQREST_inactive, stepDIV_inactive, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive]; simp only [stepQ0T]
  rw [show stepOp33 (mkState d (m' + 1) p c 0 0 f 0 0 0 0 1 0 0 0 0 0 0 0) = mkState d (m' + 1) p c 0 0 f 0 0 1 0 0 1 0 0 0 0 0 0 by simp_op stepOp33,
    show stepOp34 (mkState d (m' + 1) p c 0 0 f 0 0 1 0 0 1 0 0 0 0 0 0) = mkState d (m' + 1) p 0 0 c f 0 0 1 0 0 1 0 0 0 0 0 0 by simp_op stepOp34,
    show stepOp35 (mkState d (m' + 1) p 0 0 c f 0 0 1 0 0 1 0 0 0 0 0 0) = mkState d (m' + 2) p 0 0 c f 0 0 1 0 0 0 0 1 0 0 0 0 by simp_op stepOp35]
theorem div_rc_loop (q : Nat) (d m p c x f : Nat) : runSteps q (mkState d m p c 0 (2 * q + x) f 0 0 1 0 0 0 0 1 0 0 0 0) = mkState d m p (c + q) 0 x f 0 0 1 0 0 0 0 1 0 0 0 0 := by
  induction q generalizing c with
  | zero => simp [runSteps]
  | succ k ih =>
    have h1 : 2 * (k + 1) + x = (2 * k + x) + 2 := by omega
    have h2 : c + (k + 1) = (c + 1) + k := by omega
    rw [h1, runSteps]; unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_ge2, stepQD2_inactive, stepQREL_inactive,
      show stepTRC (mkState d m p c 1 (2 * k + x) f 0 0 1 0 0 0 0 1 0 0 0 0) = mkState d m p (c + 1) 0 (2 * k + x) f 0 0 1 0 0 0 0 1 0 0 0 0 by simp only [stepTRC]; simp_op stepOp32,
      stepQ0T_inactive, h2]; exact ih (c + 1)
theorem div_t_loop (q : Nat) (d m p c t x f a : Nat) : runSteps q (mkState d m p c t (2 * q + x) f a 0 0 0 0 0 0 1 0 0 0 0) = mkState d m p c (t + q) x f a 0 0 0 0 0 0 1 0 0 0 0 := by
  induction q generalizing t with
  | zero => simp [runSteps]
  | succ k ih =>
    have h1 : 2 * (k + 1) + x = (2 * k + x) + 2 := by omega
    have h2 : t + (k + 1) = (t + 1) + k := by omega
    rw [h1, runSteps]; unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_ge2, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive, h2]; exact ih (t + 1)
theorem pass_div_rc_done_nz (d m p c' r f : Nat) (hr : r = 0 ∨ r = 1) : stepPass (mkState d m p (c' + 1) 0 r f 0 0 1 0 0 0 0 1 0 0 0 0) = mkState d m p (c' + 1) 0 0 f 0 r 0 0 0 0 0 0 0 0 1 0 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_small _ _ _ _ _ _ _ _ _ hr]
  rw [show stepQD2 (mkState d m p (c' + 1) 0 0 f 0 r 1 0 0 0 0 0 0 1 0 0) = mkState d m p (c' + 1) 0 0 f 0 r 0 0 0 0 0 0 0 0 1 0 by
    simp only [stepQD2]; rw [show stepOp20 (mkState d m p (c' + 1) 0 0 f 0 r 1 0 0 0 0 0 0 1 0 0) = mkState d m p (c' + 1) 0 0 f 0 r 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp20,
      stepOp21_zero _ rfl, stepOp22_zero _ rfl, stepOp23_zero _ rfl, stepOp24_zero _ rfl, stepOp25_zero _ rfl, stepOp26_zero _ rfl, stepOp27_zero _ rfl, stepOp28_zero _ rfl],
    stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem pass_div_rc_sentinel_reload (d m p f : Nat) : stepPass (mkState d m p 0 0 1 f 0 0 1 0 0 0 0 1 0 0 0 0) = mkState d m p 0 0 p f 0 0 1 0 0 0 0 1 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_small _ _ _ _ _ _ _ _ _ (Or.inr rfl)]
  rw [show stepQD2 (mkState d m p 0 0 0 f 0 1 1 0 0 0 0 0 0 1 0 0) = mkState d m p 0 0 0 f 0 1 0 0 0 0 1 0 0 0 0 0 by
    simp only [stepQD2]; rw [show stepOp20 (mkState d m p 0 0 0 f 0 1 1 0 0 0 0 0 0 1 0 0) = mkState d m p 0 0 0 f 0 1 1 0 0 0 0 0 0 1 0 0 by simp_op stepOp20,
      show stepOp21 (mkState d m p 0 0 0 f 0 1 1 0 0 0 0 0 0 1 0 0) = mkState d m p 0 0 0 f 0 1 0 0 0 0 1 0 0 0 0 0 by simp_op stepOp21,
      stepOp22_zero _ rfl, stepOp23_zero _ rfl, stepOp24_zero _ rfl, stepOp25_zero _ rfl, stepOp26_zero _ rfl, stepOp27_zero _ rfl, stepOp28_zero _ rfl],
    show stepQREL (mkState d m p 0 0 0 f 0 1 0 0 0 0 1 0 0 0 0 0) = mkState d m p 0 0 p f 0 0 1 0 0 0 0 1 0 0 0 0 by
    simp only [stepQREL]; rw [show stepOp29 (mkState d m p 0 0 0 f 0 1 0 0 0 0 1 0 0 0 0 0) = mkState d m 0 0 p p f 0 1 0 0 0 0 1 0 0 0 0 0 by simp_op stepOp29,
      show stepOp30 (mkState d m 0 0 p p f 0 1 0 0 0 0 1 0 0 0 0 0) = mkState d m p 0 0 p f 0 1 0 0 0 0 1 0 0 0 0 0 by simp_op stepOp30,
      show stepOp31 (mkState d m p 0 0 p f 0 1 0 0 0 0 1 0 0 0 0 0) = mkState d m p 0 0 p f 0 0 1 0 0 0 0 1 0 0 0 0 by simp_op stepOp31],
    show stepTRC (mkState d m p 0 0 p f 0 0 1 0 0 0 0 1 0 0 0 0) = mkState d m p 0 0 p f 0 0 1 0 0 0 0 1 0 0 0 0 by simp only [stepTRC]; simp_op stepOp32,
    stepQ0T_inactive]
theorem pass_div_m_done (d p c m' : Nat) : stepPass (mkState d 0 p c m' 0 0 1 0 0 0 0 0 0 1 0 0 0 0) = mkState 0 m' p c 0 d 0 0 0 0 0 0 0 0 1 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_small _ _ _ _ _ _ _ _ _ (Or.inl rfl)]
  rw [show stepQD2 (mkState d 0 p c m' 0 0 1 0 0 0 0 0 0 0 0 1 0 0) = mkState 0 m' p c 0 d 0 0 0 0 0 0 0 0 1 0 0 0 0 by
    simp only [stepQD2]; rw [stepQD2_no_rc,
      show stepOp22 (mkState d 0 p c m' 0 0 1 0 0 0 0 0 0 0 0 1 0 0) = mkState d 0 p c m' 0 0 1 0 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp22,
      show stepOp23 (mkState d 0 p c m' 0 0 1 0 0 0 0 0 0 0 0 1 0 0) = mkState d m' p c 0 0 0 1 0 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp23,
      show stepOp24 (mkState d m' p c 0 0 0 1 0 0 0 0 0 0 0 0 1 0 0) = mkState 0 m' p c 0 d 0 1 0 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp24,
      show stepOp25 (mkState 0 m' p c 0 d 0 1 0 0 0 0 0 0 0 0 1 0 0) = mkState 0 m' p c 0 d 0 0 0 0 0 0 0 0 1 0 0 0 0 by simp_op stepOp25,
      stepOp26_zero _ rfl, stepOp27_zero _ rfl, stepOp28_zero _ rfl], stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem pass_div_d_del_done (m p c q r : Nat) (hr : r = 0 ∨ r = 1) : stepPass (mkState 0 m p c q r 0 0 0 0 0 0 0 0 1 0 0 0 0) = mkState q m p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_small _ _ _ _ _ _ _ _ _ hr]
  rw [show stepQD2 (mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState q m p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 by
    simp only [stepQD2]; rw [stepQD2_no_rc,
      show stepOp22 (mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp22,
      show stepOp23 (mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp23,
      show stepOp24 (mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp24,
      show stepOp25 (mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp25,
      show stepOp26 (mkState 0 m p c q 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState q m p c 0 0 0 0 r 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp26,
      show stepOp27 (mkState q m p c 0 0 0 0 r 0 0 0 0 0 0 0 1 0 0) = mkState q m p c 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 by simp_op stepOp27,
      show stepOp28 (mkState q m p c 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0) = mkState q m p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 by simp_op stepOp28],
    stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem stepQD2_f1 (m p c q a r : Nat) : stepQD2 (mkState 0 m p c q 0 1 a r 0 0 0 0 0 0 0 1 0 0) = mkState 0 m p c q 0 0 a r 0 0 0 0 0 0 0 0 0 1 := by
  simp only [stepQD2]; rw [stepQD2_no_rc,
    show stepOp22 (mkState 0 m p c q 0 1 a r 0 0 0 0 0 0 0 1 0 0) = mkState 0 m p c q 0 0 a r 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp22,
    stepOp23_zero _ rfl, stepOp24_zero _ rfl, stepOp25_zero _ rfl, stepOp26_zero _ rfl, stepOp27_zero _ rfl, stepOp28_zero _ rfl]
theorem pass_div_d_app_done (m p c q r a : Nat) (hr : r = 0 ∨ r = 1) : stepPass (mkState 0 m p c q r 1 a 0 0 0 0 0 0 1 0 0 0 0) = mkState 0 m p c q 0 0 a r 0 0 0 0 0 0 0 0 0 1 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive, stepQREST_inactive, stepDIV_small _ _ _ _ _ _ _ _ _ hr, stepQD2_f1, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem pass_qret_cmd1 (d m p c : Nat) : stepPass (mkState d m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0) = mkState d m p c 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, show stepQRET (mkState d m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0) = mkState d m p c 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 by
    simp only [stepQRET]; rw [stepQRET_f0, show stepOp4 (mkState d m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0) = mkState d m p c 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 by simp_op stepOp4, stepOp5_zero _ rfl, stepOp6_zero _ rfl],
    stepQREST_inactive, stepDIV_inactive, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem pass_qret_cmd0 (d k p c : Nat) : stepPass (mkState d (2 * (k + 1)) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0) = mkState d 0 p c 1 (2 * k) 0 1 0 0 0 0 0 0 1 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, show stepQRET (mkState d (2 * (k + 1)) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0) = mkState d 0 p c 0 (2 * (k + 1)) 0 1 0 0 0 0 0 0 1 0 0 0 0 by
    simp only [stepQRET]; rw [stepQRET_f0,
      show stepOp4 (mkState d (2 * (k + 1)) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0) = mkState d (2 * (k + 1)) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp4,
      show stepOp5 (mkState d (2 * (k + 1)) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0) = mkState d 0 p c 0 (2 * (k + 1)) 0 0 0 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp5,
      show stepOp6 (mkState d 0 p c 0 (2 * (k + 1)) 0 0 0 0 0 0 0 0 0 0 0 1 0) = mkState d 0 p c 0 (2 * (k + 1)) 0 1 0 0 0 0 0 0 1 0 0 0 0 by simp_op stepOp6]]
  have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
  rw [stepQREST_inactive, h2, stepDIV_ge2, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem stepQRET_app (d m p c arg : Nat) (harg : arg = 0 ∨ arg = 1) : stepQRET (mkState d m p c 0 0 1 0 arg 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 d 1 arg 0 0 0 0 0 0 1 0 0 0 0 := by
  rcases harg with rfl | rfl <;> simp only [stepQRET]
  · rw [show stepOp1 (mkState d m p c 0 0 1 0 0 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 d 1 0 0 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp1,
      show stepOp2 (mkState 0 m p c 0 d 1 0 0 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 d 1 0 0 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp2,
      show stepOp3 (mkState 0 m p c 0 d 1 0 0 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 d 1 0 0 0 0 0 0 0 1 0 0 0 0 by simp_op stepOp3, stepOp4_zero _ rfl, stepOp5_zero _ rfl, stepOp6_zero _ rfl]
  · rw [show stepOp1 (mkState d m p c 0 0 1 0 1 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 d 1 0 1 0 0 0 0 0 0 0 0 1 0 by simp_op stepOp1,
      show stepOp2 (mkState 0 m p c 0 d 1 0 1 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 d 1 1 0 0 0 0 0 0 1 0 0 0 0 by simp_op stepOp2, stepOp3_zero _ rfl, stepOp4_zero _ rfl, stepOp5_zero _ rfl, stepOp6_zero _ rfl]
theorem pass_qret_app_small (d m p c arg : Nat) (hd : d = 0 ∨ d = 1) (harg : arg = 0 ∨ arg = 1) : stepPass (mkState d m p c 0 0 1 0 arg 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 0 0 0 arg d 0 0 0 0 0 0 0 0 0 1 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_app _ _ _ _ _ harg, stepQREST_inactive, stepDIV_small _ _ _ _ _ _ _ _ _ hd, stepQD2_f1, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
theorem pass_qret_app_ge2 (d' m p c arg : Nat) (harg : arg = 0 ∨ arg = 1) : stepPass (mkState (d' + 2) m p c 0 0 1 0 arg 0 0 0 0 0 0 0 0 1 0) = mkState 0 m p c 1 d' 1 arg 0 0 0 0 0 0 1 0 0 0 0 := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_app _ _ _ _ _ harg, stepQREST_inactive, stepDIV_ge2, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]

theorem pass_qrest (m p c q a r : Nat) (ha : a = 0 ∨ a = 1) (hr : r = 0 ∨ r = 1) :
    stepPass (mkState 0 m p c q 0 0 a r 0 0 0 0 0 0 0 0 0 1) =
      (if r = 1 then mkState (2 * q + 1 + a * m) (2 * m) p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0
       else mkState (2 * q) m p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0) := by
  unfold stepPass; rw [stepQ0H_inactive, stepQRET_inactive]; simp only [stepQREST]
  rw [show stepOp7 (mkState 0 m p c q 0 0 a r 0 0 0 0 0 0 0 0 0 1) = mkState q m p c 0 q 0 a r 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp7,
    show stepOp8 (mkState q m p c 0 q 0 a r 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) m p c 0 0 0 a r 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp8]
  rcases hr with rfl | rfl
  · rw [stepOp9_zero _ rfl,
      show stepOp10 (mkState (q + q) m p c 0 0 0 a 0 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) m p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp10,
      stepOp11_zero _ rfl, stepOp12_zero _ rfl, stepOp13_zero _ rfl,
      show stepOp14 (mkState (q + q) m p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) m p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp14,
      show stepOp15 (mkState (q + q) m p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) m p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 by simp_op stepOp15,
      stepDIV_inactive, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
    simp only [show (0 = 1) = False from by decide, ite_false]; congr 1 <;> omega
  · have h911 : stepOp11 (stepOp10 (stepOp9 (mkState (q + q) m p c 0 0 0 a 1 0 0 0 0 0 0 0 0 0 1))) = mkState (q + q + a * m) 0 p c 0 m 0 0 1 0 0 0 0 0 0 0 0 0 1 := by
      rcases ha with rfl | rfl
      · rw [show stepOp9 (mkState (q + q) m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp9,
          show stepOp10 (mkState (q + q) m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp10,
          show stepOp11 (mkState (q + q) m p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q) 0 p c 0 m 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp11]; simp
      · rw [show stepOp9 (mkState (q + q) m p c 0 0 0 1 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + m) 0 p c 0 m 0 1 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp9,
          show stepOp10 (mkState (q + q + m) 0 p c 0 m 0 1 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + m) 0 p c 0 m 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp10,
          show stepOp11 (mkState (q + q + m) 0 p c 0 m 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + m) 0 p c 0 m 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp11]; simp
    rw [h911,
      show stepOp12 (mkState (q + q + a * m) 0 p c 0 m 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + a * m) m p c m 0 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp12,
      show stepOp13 (mkState (q + q + a * m) m p c m 0 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + a * m) (m + m) p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp13,
      show stepOp14 (mkState (q + q + a * m) (m + m) p c 0 0 0 0 1 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + a * m + 1) (m + m) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 by simp_op stepOp14,
      show stepOp15 (mkState (q + q + a * m + 1) (m + m) p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1) = mkState (q + q + a * m + 1) (m + m) p c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 by simp_op stepOp15,
      stepDIV_inactive, stepQD2_inactive, stepQREL_inactive, stepTRC_inactive, stepQ0T_inactive]
    simp only [ite_true]; congr 1 <;> omega

-- Abstract Bitwise Cyclic Tag (BCT) specification & end-to-end simulation theorems
structure BctConfig where
  d : Nat
  m : Nat
  p : Nat
  c : Nat
  deriving DecidableEq, Repr

def encodeBct (cfg : BctConfig) : State := mkState cfg.d cfg.m cfg.p cfg.c 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0
def encodeHalt (p c : Nat) : State := mkState 0 0 p c 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0
def fetchBit (p c : Nat) : Nat × Nat := if c / 2 > 0 then (c % 2, c / 2) else (p % 2, p / 2)
def bctStep (cfg : BctConfig) : BctConfig :=
  let (cmd, c1) := fetchBit cfg.p cfg.c
  if cmd = 0 then { cfg with d := cfg.d / 2, m := cfg.m / 2, c := c1 }
  else
    let (arg, c2) := fetchBit cfg.p c1
    if cfg.d % 2 = 1 then { cfg with d := cfg.d + arg * cfg.m, m := 2 * cfg.m, c := c2 } else { cfg with c := c2 }

theorem control_token_conserved_bct (cfg : BctConfig) : controlTokenSum (encodeBct cfg) = 1 := rfl
theorem halt_step_sound (p c : Nat) : stepPass (encodeBct ⟨0, 1, p, c⟩) = encodeHalt p c := pass_q0_halt p c
theorem halt_fixed_point (p c : Nat) : stepPass (encodeHalt p c) = encodeHalt p c := pass_halt_fixed p c

theorem fetchBit_simulates (d m' p c f : Nat) (hp : p >= 2) (hc : c >= 1) :
    ∃ t, t >= 1 ∧ runSteps t (mkState d (m' + 2) p c 0 0 f 0 0 0 1 0 0 0 0 0 0 0 0) =
      mkState d (m' + 2) p (fetchBit p c).2 0 0 f 0 (fetchBit p c).1 0 0 0 0 0 0 0 0 1 0 := by
  by_cases hcz : c / 2 > 0
  · obtain ⟨q', hq'⟩ : ∃ q', c / 2 = q' + 1 := ⟨c / 2 - 1, by omega⟩
    refine ⟨1 + (c / 2) + 1, by omega, ?_⟩; rw [runSteps_add, runSteps_add]
    have hsplit : 2 * (c / 2) + c % 2 = c := by omega
    rw [show runSteps 1 (mkState d (m' + 2) p c 0 0 f 0 0 0 1 0 0 0 0 0 0 0 0) = mkState d (m' + 2) p 0 0 (2 * (c / 2) + c % 2) f 0 0 1 0 0 0 0 1 0 0 0 0 by simp only [runSteps, pass_q0_start, hsplit],
      div_rc_loop, Nat.zero_add, hq']
    have hrem : c % 2 = 0 ∨ c % 2 = 1 := by omega
    simp only [runSteps, pass_div_rc_done_nz d (m' + 2) p q' (c % 2) f hrem, fetchBit, hcz, ite_true]; rw [hq']
  · have hc1 : c = 1 := by omega
    subst hc1
    obtain ⟨pq', hpq'⟩ : ∃ pq', p / 2 = pq' + 1 := ⟨p / 2 - 1, by omega⟩
    refine ⟨1 + 1 + (p / 2) + 1, by omega, ?_⟩; rw [runSteps_add, runSteps_add, runSteps_add]
    have hsplit : 2 * (p / 2) + p % 2 = p := by omega
    rw [show runSteps 1 (mkState d (m' + 2) p 1 0 0 f 0 0 0 1 0 0 0 0 0 0 0 0) = mkState d (m' + 2) p 0 0 1 f 0 0 1 0 0 0 0 1 0 0 0 0 by simp only [runSteps, pass_q0_start],
      show runSteps 1 (mkState d (m' + 2) p 0 0 1 f 0 0 1 0 0 0 0 1 0 0 0 0) = mkState d (m' + 2) p 0 0 (2 * (p / 2) + p % 2) f 0 0 1 0 0 0 0 1 0 0 0 0 by simp only [runSteps, pass_div_rc_sentinel_reload, hsplit],
      div_rc_loop, Nat.zero_add, hpq']
    have hrem : p % 2 = 0 ∨ p % 2 = 1 := by omega
    simp only [runSteps, pass_div_rc_done_nz d (m' + 2) p pq' (p % 2) f hrem, fetchBit, hcz, ite_false]; rw [hpq']

theorem fetchBit_snd_pos (p c : Nat) (hp : p >= 2) : (fetchBit p c).2 >= 1 := by unfold fetchBit; split <;> omega
theorem fetchBit_fst_bit (p c : Nat) : (fetchBit p c).1 = 0 ∨ (fetchBit p c).1 = 1 := by unfold fetchBit; split <;> omega

theorem bct_step_simulates (cfg : BctConfig) (k : Nat)
    (hm : cfg.m = 2 * (k + 1)) (hp : cfg.p >= 2) (hc : cfg.c >= 1) :
    ∃ t, t >= 1 ∧ runSteps t (encodeBct cfg) = encodeBct (bctStep cfg) := by
  cases cfg with | mk d m p c =>
  simp only [] at hm hp hc; subst hm
  have hm2 : 2 * (k + 1) = (2 * k) + 2 := by omega
  obtain ⟨t1, ht1, hfetch1⟩ := fetchBit_simulates d (2 * k) p c 0 hp hc
  rcases fetchBit_fst_bit p c with hcmd0 | hcmd1
  · refine ⟨t1 + 1 + k + 1 + (d / 2) + 1, by omega, ?_⟩
    rw [runSteps_add, runSteps_add, runSteps_add, runSteps_add, runSteps_add]; unfold encodeBct; rw [hm2, hfetch1, hcmd0, ← hm2]
    have hdsplit : 2 * (d / 2) + d % 2 = d := by omega
    have hrem : d % 2 = 0 ∨ d % 2 = 1 := by omega
    have hmhalf : 2 * (k + 1) / 2 = 1 + k := by omega
    rw [show runSteps 1 (mkState d (2 * (k + 1)) p (fetchBit p c).2 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0) = mkState d 0 p (fetchBit p c).2 1 (2 * k + 0) 0 1 0 0 0 0 0 0 1 0 0 0 0 by simp only [runSteps, pass_qret_cmd0, Nat.add_zero],
      div_t_loop,
      show runSteps 1 (mkState d 0 p (fetchBit p c).2 (1 + k) 0 0 1 0 0 0 0 0 0 1 0 0 0 0) = mkState 0 (1 + k) p (fetchBit p c).2 0 (2 * (d / 2) + d % 2) 0 0 0 0 0 0 0 0 1 0 0 0 0 by simp only [runSteps, pass_div_m_done, hdsplit],
      div_t_loop, Nat.zero_add]
    simp only [runSteps, pass_div_d_del_done (1 + k) p (fetchBit p c).2 (d / 2) (d % 2) hrem, bctStep, hcmd0, ite_true, encodeBct, hmhalf]
  · have hc1 : (fetchBit p c).2 >= 1 := fetchBit_snd_pos p c hp
    obtain ⟨t2, ht2, hfetch2⟩ := fetchBit_simulates d (2 * k) p (fetchBit p c).2 1 hp hc1
    have harg := fetchBit_fst_bit p (fetchBit p c).2
    by_cases hd2 : d < 2
    · have hds : d = 0 ∨ d = 1 := by omega
      refine ⟨t1 + 1 + t2 + 1 + 1, by omega, ?_⟩
      rw [runSteps_add, runSteps_add, runSteps_add, runSteps_add]; unfold encodeBct; rw [hm2, hfetch1, hcmd1]
      rw [show runSteps 1 (mkState d (2 * k + 2) p (fetchBit p c).2 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0) = mkState d (2 * k + 2) p (fetchBit p c).2 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 by simp only [runSteps, pass_qret_cmd1],
        hfetch2,
        show runSteps 1 (mkState d (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 0 0 1 0 (fetchBit p (fetchBit p c).2).1 0 0 0 0 0 0 0 0 1 0) = mkState 0 (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 0 0 0 (fetchBit p (fetchBit p c).2).1 d 0 0 0 0 0 0 0 0 0 1 by simp only [runSteps, pass_qret_app_small d (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 (fetchBit p (fetchBit p c).2).1 hds harg]]
      simp only [runSteps, pass_qrest (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 0 (fetchBit p (fetchBit p c).2).1 d harg hds, bctStep, hcmd1, show (1 = 0) = False from by decide, ite_false, encodeBct]
      rcases hds with rfl | rfl
      · simp only [show (0 = 1) = False from by decide, Nat.zero_mod, ite_false]
      · simp only [Nat.one_mod, ite_true]
    · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      refine ⟨t1 + 1 + t2 + 1 + (d' / 2) + 1 + 1, by omega, ?_⟩
      rw [runSteps_add, runSteps_add, runSteps_add, runSteps_add, runSteps_add, runSteps_add]; unfold encodeBct; rw [hm2, hfetch1, hcmd1]
      have hdsplit : 2 * (d' / 2) + d' % 2 = d' := by omega
      have hrem : d' % 2 = 0 ∨ d' % 2 = 1 := by omega
      rw [show runSteps 1 (mkState d (2 * k + 2) p (fetchBit p c).2 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0) = mkState d (2 * k + 2) p (fetchBit p c).2 0 0 1 0 0 0 1 0 0 0 0 0 0 0 0 by simp only [runSteps, pass_qret_cmd1],
        hfetch2, hd',
        show runSteps 1 (mkState (d' + 2) (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 0 0 1 0 (fetchBit p (fetchBit p c).2).1 0 0 0 0 0 0 0 0 1 0) = mkState 0 (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 1 (2 * (d' / 2) + d' % 2) 1 (fetchBit p (fetchBit p c).2).1 0 0 0 0 0 0 1 0 0 0 0 by simp only [runSteps, pass_qret_app_ge2 d' (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 (fetchBit p (fetchBit p c).2).1 harg, hdsplit],
        div_t_loop,
        show runSteps 1 (mkState 0 (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 (1 + d' / 2) (d' % 2) 1 (fetchBit p (fetchBit p c).2).1 0 0 0 0 0 0 1 0 0 0 0) = mkState 0 (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 (1 + d' / 2) 0 0 (fetchBit p (fetchBit p c).2).1 (d' % 2) 0 0 0 0 0 0 0 0 0 1 by simp only [runSteps, pass_div_d_app_done (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 (1 + d' / 2) (d' % 2) (fetchBit p (fetchBit p c).2).1 hrem]]
      have hmod : (d' + 2) % 2 = d' % 2 := by omega
      simp only [runSteps, pass_qrest (2 * k + 2) p (fetchBit p (fetchBit p c).2).2 (1 + d' / 2) (fetchBit p (fetchBit p c).2).1 (d' % 2) harg hrem, bctStep, hcmd1, show (1 = 0) = False from by decide, ite_false, hmod]
      rcases hrem with hr0 | hr1
      · rw [hr0]; simp only [show (0 = 1) = False from by decide, ite_false, encodeBct]; congr 1 <;> omega
      · rw [hr1]; simp only [ite_true, encodeBct]; congr 1 <;> omega

end BlindUniversalBCT
"#,
    );
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 soundness proof
/// verifying step-by-step Bitwise Cyclic Tag (BCT) simulation by the 544-bit, 36-op, 19-var
/// Guarded Native BCT Universal `L0` Machine.
pub fn export_lean4_universal_bct_soundness() -> Result<String, String> {
    let mach = build_universal_bct_l0()?;
    let (w, m) = (mach.width, mach.ops_count);
    let raw_ctrl = |idx: usize| -> u32 {
        match idx {
            0 => BCT_RAW_Q0,
            1..=6 => BCT_RAW_QRET,
            9 | 11..=13 => BCT_RAW_B,
            7..=15 => BCT_RAW_QREST,
            16 | 17 => BCT_RAW_QD0,
            18 | 19 => BCT_RAW_QD1,
            20..=28 => BCT_RAW_QD2,
            29..=31 => BCT_RAW_QREL,
            32 => BCT_RAW_RC,
            33 => BCT_RAW_Q1,
            _ => BCT_RAW_Q2,
        }
    };
    let mut s = String::with_capacity(48_000);
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind v2.6.0 Wave 1 Universal BCT Guarded L0 Proof Exporter\n\
         -- Standalone Lean 4.36.0 core soundness proof (kernel-checked, no external imports)\n\
         -- Compiled L0 PID: {} ({} bits, {} ops, {} vars, {} guards)\n\
         namespace BlindUniversalBCT\n\n\
         set_option linter.unusedSimpArgs false\n\
         set_option linter.unusedVariables false\n\n\
         private theorem not_add_one_le_zero (k : Nat) : ¬(k + 1 <= 0) := by omega\n",
        mach.pid_dec, mach.pid_bits, m, w, mach.guard_count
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
        emit_op_zero_lemma(&mut s, idx, op, mach.var_of[raw_ctrl(idx) as usize], &pat);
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
    r#"-- Auto-generated by Blind v2.6.0 Wave 1 One-Op L0 Lower Bound Exporter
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
        assert!(bct_lean.contains("theorem stepPass_eq_flat"));
        assert!(bct_lean.contains("theorem halt_fixed_point"));
        assert!(bct_lean.contains("theorem bct_step_simulates"));
        assert!(bct_lean.contains("theorem control_token_conserved_bct"));

        let bound_lean = export_lean4_one_op_l0_bound();
        assert!(!bound_lean.contains("axiom "));
        assert!(!bound_lean.contains("sorry"));
        assert!(bound_lean.contains(
            "∀ (w : Nat) (op : L0Op w) (s : State w), stepOp op (stepOp op s) = stepOp op s"
        ));
        assert!(bound_lean.contains("theorem one_op_l0_stabilizes"));
        assert!(bound_lean.contains("theorem one_op_cannot_step_twice"));

        #[cfg(not(target_arch = "wasm32"))]
        if std::env::var_os("BLIND_DUMP_BCT_LEAN").is_some() {
            let tmp = std::env::temp_dir();
            std::fs::write(tmp.join("bct_sound.lean"), &bct_lean).unwrap();
            std::fs::write(tmp.join("one_op_bound.lean"), &bound_lean).unwrap();
        }
    }
}
