//! Wave 74: Standalone Zero-`axiom`, Zero-`sorry`, Zero-Mathlib Lean 4.36.0 Soundness Proof
//! Exporter for Fused-`JzDecInc` Zero-Shadow Guardless `L0` Programs (including the 25-state,
//! 52-op, 38-var Universal Cyclic Tag System `PID_universal_cts(L0)`).
//!
//! Because zero-shadow forward jumps fire `1 <= k <= S` fused instructions in a single TIPL
//! `stepPass` (accelerated multi-step simulation), the exported proof factors `stepPass` into
//! state blocks `stepBlock` + suffix recursion `stepFrom` and proves:
//! 1. All 9 macro-ISA gadget lemmas (`inc_sound`, `jzdec_nz_sound`, `jzdec_z_sound`,
//!    `jzdec_inc_nz_sound`, `jzdec_inc_z_sound`, `jzdec_inc_zinc_nz_sound`,
//!    `jzdec_inc_zinc_z_sound`, `shadow_commit_sound`, `inactive_op_noop`).
//! 2. `control_token_conserved` (active control token sum == 1, shadow token sum == 0).
//! 3. `halt_fixed_point` (`stepPass (encodeHalt ...) = encodeHalt ...`).
//! 4. `stepPass_simulates_fused_bounded` (`∃ k, 1 ≤ k ∧ k ≤ S ∧ stepPass (encodeState m) = encodeState (runFused k m)`)
//!    and `runSteps_simulates_fused`.

use crate::l0::universal_cts::{compile_fused_l0, universal_cts_program, FusedL0Instr};
use blind_ir::CompactOp;
use core::fmt::Write;

fn fmt_lean_op_body(op: &CompactOp) -> String {
    let tgts = op.target_slice();
    let add_terms = |v: u32, amt: &str| -> String {
        match tgts.iter().filter(|&&t| t == v).count() {
            0 => format!("st.x{v}"),
            1 => format!("st.x{v} + {amt}"),
            k => format!("st.x{v} + {k} * {amt}"),
        }
    };
    if op.nsrc == 1 {
        let s = op.sources[0];
        let (mut ups, mut seen) = (vec![format!("x{s} := 0")], vec![s]);
        for &t in tgts {
            if !seen.contains(&t) {
                seen.push(t);
                ups.push(format!("x{t} := {}", add_terms(t, &format!("st.x{s}"))));
            }
        }
        format!("{{ st with {} }}", ups.join(", "))
    } else {
        let (a, b) = (op.sources[0], op.sources[1]);
        let mut le_ups = vec![format!("x{a} := 0"), format!("x{b} := st.x{b} - st.x{a}")];
        let mut gt_ups = vec![format!("x{a} := st.x{a} - st.x{b}"), format!("x{b} := 0")];
        let mut seen = vec![a, b];
        for &t in tgts {
            if !seen.contains(&t) {
                seen.push(t);
                le_ups.push(format!("x{t} := {}", add_terms(t, &format!("st.x{a}"))));
                gt_ups.push(format!("x{t} := {}", add_terms(t, &format!("st.x{b}"))));
            }
        }
        format!(
            "if st.x{a} <= st.x{b} then\n    {{ st with {} }}\n  else\n    {{ st with {} }}",
            le_ups.join(", "),
            gt_ups.join(", ")
        )
    }
}

fn emit_gadget_section(s: &mut String) {
    let _ = writeln!(
        s,
        "set_option linter.unusedSimpArgs false\n\
         set_option linter.unusedVariables false\n\n\
         private theorem not_add_one_le_zero (k : Nat) : ¬(k + 1 <= 0) := by omega\n\
         private theorem not_succ_succ_le_one (k : Nat) : ¬(k + 1 + 1 <= 1) := by omega\n\
         private theorem one_le_succ_succ (k : Nat) : 1 <= k + 1 + 1 := by omega\n\n\
         structure GadgetState where\n\
         \x20 r : Nat\n\
         \x20 t : Nat\n\
         \x20 zt : Nat\n\
         \x20 q : Nat\n\
         \x20 sh : Nat\n\
         \x20 tnz : Nat\n\
         \x20 z : Nat\n\
         \x20 deriving DecidableEq, Repr\n\n\
         def incOp (st : GadgetState) : GadgetState :=\n\
         \x20 {{ st with r := st.r + st.q, q := 0, tnz := st.tnz + st.q }}\n\n\
         def jzdecOp1 (st : GadgetState) : GadgetState :=\n\
         \x20 if st.r <= st.q then\n\
         \x20   {{ st with r := 0, q := st.q - st.r, tnz := st.tnz + st.r }}\n\
         \x20 else\n\
         \x20   {{ st with r := st.r - st.q, q := 0, tnz := st.tnz + st.q }}\n\n\
         def jzdecOp2 (st : GadgetState) : GadgetState :=\n\
         \x20 {{ st with q := 0, z := st.z + st.q }}\n\n\
         def jzdecGadget (st : GadgetState) : GadgetState :=\n\
         \x20 jzdecOp2 (jzdecOp1 st)\n\n\
         def jzdecIncOp1 (st : GadgetState) : GadgetState :=\n\
         \x20 if st.r <= st.q then\n\
         \x20   {{ st with r := 0, q := st.q - st.r, t := st.t + st.r, tnz := st.tnz + st.r }}\n\
         \x20 else\n\
         \x20   {{ st with r := st.r - st.q, q := 0, t := st.t + st.q, tnz := st.tnz + st.q }}\n\n\
         def jzdecIncGadget (st : GadgetState) : GadgetState :=\n\
         \x20 jzdecOp2 (jzdecIncOp1 st)\n\n\
         def jzdecIncZIncOp2 (st : GadgetState) : GadgetState :=\n\
         \x20 {{ st with q := 0, zt := st.zt + st.q, z := st.z + st.q }}\n\n\
         def jzdecIncZIncGadget (st : GadgetState) : GadgetState :=\n\
         \x20 jzdecIncZIncOp2 (jzdecIncOp1 st)\n\n\
         def shadowCommitOp (st : GadgetState) : GadgetState :=\n\
         \x20 {{ st with sh := 0, q := st.q + st.sh }}\n\n\
         theorem inc_sound (r0 t0 zt0 : Nat) :\n\
         \x20   incOp {{ r := r0, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := r0 + 1, t := t0, zt := zt0, q := 0, sh := 0, tnz := 1, z := 0 }} := rfl\n\n\
         theorem jzdec_z_sound (t0 zt0 : Nat) :\n\
         \x20   jzdecGadget {{ r := 0, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := 0, t := t0, zt := zt0, q := 0, sh := 0, tnz := 0, z := 1 }} := rfl\n\n\
         theorem jzdec_nz_sound (k t0 zt0 : Nat) :\n\
         \x20   jzdecGadget {{ r := k + 1, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := k, t := t0, zt := zt0, q := 0, sh := 0, tnz := 1, z := 0 }} := by\n\
         \x20 cases k with\n\
         \x20 | zero => rfl\n\
         \x20 | succ k' =>\n\
         \x20   simp only [jzdecGadget, jzdecOp2, jzdecOp1, not_succ_succ_le_one, ite_false,\n\
         \x20     Nat.add_sub_cancel, Nat.zero_add, Nat.add_zero]\n\n\
         theorem jzdec_inc_z_sound (t0 zt0 : Nat) :\n\
         \x20   jzdecIncGadget {{ r := 0, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := 0, t := t0, zt := zt0, q := 0, sh := 0, tnz := 0, z := 1 }} := by\n\
         \x20 simp only [jzdecIncGadget, jzdecOp2, jzdecIncOp1, Nat.zero_le, ite_true,\n\
         \x20   Nat.sub_zero, Nat.add_zero, Nat.zero_add]\n\n\
         theorem jzdec_inc_nz_sound (k t0 zt0 : Nat) :\n\
         \x20   jzdecIncGadget {{ r := k + 1, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := k, t := t0 + 1, zt := zt0, q := 0, sh := 0, tnz := 1, z := 0 }} := by\n\
         \x20 cases k with\n\
         \x20 | zero =>\n\
         \x20   simp only [jzdecIncGadget, jzdecOp2, jzdecIncOp1, Nat.le_refl, ite_true,\n\
         \x20     Nat.sub_self, Nat.zero_add, Nat.add_zero]\n\
         \x20 | succ k' =>\n\
         \x20   simp only [jzdecIncGadget, jzdecOp2, jzdecIncOp1, not_succ_succ_le_one, ite_false,\n\
         \x20     Nat.add_sub_cancel, Nat.zero_add, Nat.add_zero]\n\n\
         theorem jzdec_inc_zinc_z_sound (t0 zt0 : Nat) :\n\
         \x20   jzdecIncZIncGadget {{ r := 0, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := 0, t := t0, zt := zt0 + 1, q := 0, sh := 0, tnz := 0, z := 1 }} := by\n\
         \x20 simp only [jzdecIncZIncGadget, jzdecIncZIncOp2, jzdecIncOp1, Nat.zero_le, ite_true,\n\
         \x20   Nat.sub_zero, Nat.add_zero, Nat.zero_add]\n\n\
         theorem jzdec_inc_zinc_nz_sound (k t0 zt0 : Nat) :\n\
         \x20   jzdecIncZIncGadget {{ r := k + 1, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := k, t := t0 + 1, zt := zt0, q := 0, sh := 0, tnz := 1, z := 0 }} := by\n\
         \x20 cases k with\n\
         \x20 | zero =>\n\
         \x20   simp only [jzdecIncZIncGadget, jzdecIncZIncOp2, jzdecIncOp1, Nat.le_refl, ite_true,\n\
         \x20     Nat.sub_self, Nat.zero_add, Nat.add_zero]\n\
         \x20 | succ k' =>\n\
         \x20   simp only [jzdecIncZIncGadget, jzdecIncZIncOp2, jzdecIncOp1, not_succ_succ_le_one,\n\
         \x20     ite_false, Nat.add_sub_cancel, Nat.zero_add, Nat.add_zero]\n\n\
         theorem shadow_commit_sound (r0 t0 zt0 : Nat) :\n\
         \x20   shadowCommitOp {{ r := r0, t := t0, zt := zt0, q := 0, sh := 1, tnz := 0, z := 0 }} =\n\
         \x20     {{ r := r0, t := t0, zt := zt0, q := 1, sh := 0, tnz := 0, z := 0 }} := rfl\n\n\
         theorem inactive_op_noop (r0 t0 zt0 tnz0 z0 : Nat) :\n\
         \x20   let st : GadgetState := {{ r := r0, t := t0, zt := zt0, q := 0, sh := 0, tnz := tnz0, z := z0 }}\n\
         \x20   incOp st = st ∧ jzdecGadget st = st ∧ jzdecIncGadget st = st ∧\n\
         \x20     jzdecIncZIncGadget st = st ∧ shadowCommitOp st = st := by\n\
         \x20 refine ⟨?_, ?_, ?_, ?_, ?_⟩\n\
         \x20 · simp only [incOp, Nat.add_zero]\n\
         \x20 · cases r0 with\n\
         \x20   | zero => simp only [jzdecGadget, jzdecOp2, jzdecOp1, Nat.le_refl, ite_true, Nat.sub_zero, Nat.add_zero]\n\
         \x20   | succ _ => simp only [jzdecGadget, jzdecOp2, jzdecOp1, not_add_one_le_zero, ite_false, Nat.sub_zero, Nat.add_zero]\n\
         \x20 · cases r0 with\n\
         \x20   | zero => simp only [jzdecIncGadget, jzdecOp2, jzdecIncOp1, Nat.le_refl, ite_true, Nat.sub_zero, Nat.add_zero]\n\
         \x20   | succ _ => simp only [jzdecIncGadget, jzdecOp2, jzdecIncOp1, not_add_one_le_zero, ite_false, Nat.sub_zero, Nat.add_zero]\n\
         \x20 · cases r0 with\n\
         \x20   | zero => simp only [jzdecIncZIncGadget, jzdecIncZIncOp2, jzdecIncOp1, Nat.le_refl, ite_true, Nat.sub_zero, Nat.add_zero]\n\
         \x20   | succ _ => simp only [jzdecIncZIncGadget, jzdecIncZIncOp2, jzdecIncOp1, not_add_one_le_zero, ite_false, Nat.sub_zero, Nat.add_zero]\n\
         \x20 · simp only [shadowCommitOp, Nat.add_zero]\n"
    );
}

fn emit_step_op_zero(
    s: &mut String,
    idx: usize,
    op: &CompactOp,
    cv: usize,
    state_mk_pat: &str,
) {
    let _ = writeln!(
        s,
        "theorem stepOp{idx}_zero (st : State) (h : st.x{cv} = 0) : stepOp{idx} st = st := by"
    );
    if op.nsrc == 1 {
        let _ = writeln!(
            s,
            "  cases st with\n  | mk {state_mk_pat} =>\n    dsimp only [stepOp{idx}] at *\n    subst h\n    simp only [Nat.add_zero, Nat.mul_zero]\n"
        );
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        if a == cv {
            let _ = writeln!(
                s,
                "  cases st with\n  | mk {state_mk_pat} =>\n    dsimp only [stepOp{idx}] at *\n    subst h\n    simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.add_zero, Nat.mul_zero]\n"
            );
        } else {
            debug_assert_eq!(b, cv);
            let _ = writeln!(
                s,
                "  cases st with\n  | mk {state_mk_pat} =>\n    dsimp only [stepOp{idx}] at *\n    subst h\n    cases x{a} with\n    | zero => simp only [Nat.le_refl, ite_true, Nat.sub_zero, Nat.add_zero, Nat.mul_zero]\n    | succ _ => simp only [not_add_one_le_zero, ite_false, Nat.sub_zero, Nat.add_zero, Nat.mul_zero]\n"
            );
        }
    }
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 proof module
/// (`namespace BlindUniversalCTS ... end BlindUniversalCTS`) certifying fused zero-shadow
/// compilation soundness for `(num_regs, program)`.
pub fn export_lean4_fused_soundness(
    num_regs: usize,
    program: &[FusedL0Instr],
) -> Result<String, String> {
    let compiled = compile_fused_l0(num_regs, program)?;
    let (n_states, w, m) = (program.len(), compiled.width, compiled.ops.len());
    let halt_state = program
        .iter()
        .position(|instr| matches!(instr, FusedL0Instr::Halt))
        .ok_or_else(|| "fused program must contain a Halt state".to_string())?;

    // Map each state `i` to its contiguous block of op indices and each op to its controlling var.
    let mut state_block_ops: Vec<Vec<usize>> = vec![Vec::new(); n_states];
    let mut op_ctrl_var: Vec<usize> = Vec::with_capacity(m);
    let mut op_is_shadow: Vec<bool> = Vec::with_capacity(m);
    let mut cursor = 0usize;
    for (i, &instr) in program.iter().enumerate() {
        let qi = compiled.state_vars[i];
        match instr {
            FusedL0Instr::Inc { .. } => {
                state_block_ops[i].push(cursor);
                op_ctrl_var.push(qi);
                op_is_shadow.push(false);
                cursor += 1;
            }
            FusedL0Instr::JzDec { .. }
            | FusedL0Instr::JzDecInc { .. }
            | FusedL0Instr::JzDecIncZInc { .. } => {
                state_block_ops[i].extend([cursor, cursor + 1]);
                op_ctrl_var.extend([qi, qi]);
                op_is_shadow.extend([false, false]);
                cursor += 2;
            }
            FusedL0Instr::Halt => {}
        }
        if let Some(sh_v) = compiled.shadow_vars[i] {
            state_block_ops[i].push(cursor);
            op_ctrl_var.push(sh_v);
            op_is_shadow.push(true);
            cursor += 1;
        }
    }
    if cursor != m {
        return Err(format!(
            "internal op count mismatch: expected {m}, indexed {cursor}"
        ));
    }

    let mut s = String::with_capacity(32_768);
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind Wave 74 Universal CTS Fused Guardless L0 Proof Exporter\n\
         -- Standalone Lean 4.36.0 core soundness proof (kernel-checked, no external imports)\n\
         -- Compiled L0 PID: {} ({} bits, {} ops, {} vars, 0 guards)\n\
         namespace BlindUniversalCTS\n",
        compiled.pid_dec, compiled.pid_bits, m, w
    );
    emit_gadget_section(&mut s);

    // Concrete compiled TIPL State & stepOp0..stepOp{m-1}
    let _ = writeln!(s, "structure State where");
    for v in 0..w {
        let _ = writeln!(s, "  x{v} : Nat");
    }
    let _ = writeln!(s, "  deriving DecidableEq, Repr\n");
    for (idx, op) in compiled.ops.iter().enumerate() {
        let _ = writeln!(
            s,
            "def stepOp{idx} (st : State) : State :=\n  {}\n",
            fmt_lean_op_body(op)
        );
    }

    let state_mk_pat = (0..w).map(|v| format!("x{v}")).collect::<Vec<_>>().join(" ");
    for (idx, op) in compiled.ops.iter().enumerate() {
        emit_step_op_zero(&mut s, idx, op, op_ctrl_var[idx], &state_mk_pat);
    }

    // Factor stepPass into per-state blocks `stepBlock` and suffix recursion `stepFrom`.
    let _ = writeln!(s, "def stepBlock : Nat -> State -> State");
    for (i, ops_i) in state_block_ops.iter().enumerate() {
        let expr = ops_i
            .iter()
            .fold("st".to_string(), |acc, &op_idx| format!("stepOp{op_idx} ({acc})"));
        let _ = writeln!(s, "  | {i}, st => {expr}");
    }
    let _ = writeln!(s, "  | _, st => st\n");

    let last_idx = n_states - 1;
    let flat_expr = (0..m).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    let _ = writeln!(
        s,
        "def stepFrom : Nat -> State -> State\n\
         \x20 | 0, st => st\n\
         \x20 | rem + 1, st => stepFrom rem (stepBlock ({last_idx} - rem) st)\n\n\
         def stepPass (st : State) : State := stepFrom {n_states} st\n\n\
         def stepPassFlat (st : State) : State := {flat_expr}\n\n\
         theorem stepPass_eq_flat (st : State) : stepPass st = stepPassFlat st := rfl\n\n\
         def runSteps : Nat -> State -> State\n\
         \x20 | 0, st => st\n\
         \x20 | n + 1, st => runSteps n (stepPass st)\n"
    );

    // Abstract fused machine state & step semantics
    let _ = writeln!(s, "structure FusedState where\n  pc : Nat");
    for r in 0..num_regs {
        let _ = writeln!(s, "  r{r} : Nat");
    }
    let _ = writeln!(
        s,
        "  deriving DecidableEq, Repr\n\ndef fusedStep (m : FusedState) : FusedState :=\n  match m.pc with"
    );
    for (i, &instr) in program.iter().enumerate() {
        match instr {
            FusedL0Instr::Inc { reg, next } => {
                let _ = writeln!(
                    s,
                    "  | {i} => {{ m with pc := {next}, r{reg} := m.r{reg} + 1 }}"
                );
            }
            FusedL0Instr::JzDec {
                reg,
                next_nz,
                next_z,
            } => {
                let _ = writeln!(
                    s,
                    "  | {i} => match m.r{reg} with\n    | 0 => {{ m with pc := {next_z} }}\n    | k + 1 => {{ m with pc := {next_nz}, r{reg} := k }}"
                );
            }
            FusedL0Instr::JzDecInc {
                reg,
                inc_reg,
                next_nz,
                next_z,
            } => {
                let _ = writeln!(
                    s,
                    "  | {i} => match m.r{reg} with\n    | 0 => {{ m with pc := {next_z} }}\n    | k + 1 => {{ m with pc := {next_nz}, r{reg} := k, r{inc_reg} := m.r{inc_reg} + 1 }}"
                );
            }
            FusedL0Instr::JzDecIncZInc {
                reg,
                inc_reg,
                next_nz,
                z_inc_reg,
                next_z,
            } => {
                let _ = writeln!(
                    s,
                    "  | {i} => match m.r{reg} with\n    | 0 => {{ m with pc := {next_z}, r{z_inc_reg} := m.r{z_inc_reg} + 1 }}\n    | k + 1 => {{ m with pc := {next_nz}, r{reg} := k, r{inc_reg} := m.r{inc_reg} + 1 }}"
                );
            }
            FusedL0Instr::Halt => {
                let _ = writeln!(s, "  | {i} => m");
            }
        }
    }
    let _ = writeln!(
        s,
        "  | _ => m\n\n\
         def runFused : Nat -> FusedState -> FusedState\n\
         \x20 | 0, m => m\n\
         \x20 | n + 1, m => runFused n (fusedStep m)\n\n\
         theorem runFused_add (a b : Nat) (m : FusedState) :\n\
         \x20   runFused b (runFused a m) = runFused (a + b) m := by\n\
         \x20 induction a generalizing m with\n\
         \x20 | zero => simp [runFused]\n\
         \x20 | succ n ih =>\n\
         \x20   simp only [runFused, Nat.succ_add]\n\
         \x20   exact ih (fusedStep m)\n"
    );

    // State encoding using kernel-reducible `pcBit`
    let mut var_expr: Vec<String> = vec!["0".to_string(); w];
    for (r, &v) in compiled.reg_vars.iter().enumerate() {
        var_expr[v] = format!("m.r{r}");
    }
    for (st_i, &v) in compiled.state_vars.iter().enumerate() {
        var_expr[v] = format!("pcBit m.pc {st_i}");
    }
    let enc_fields: Vec<String> = (0..w).map(|v| format!("x{v} := {}", var_expr[v])).collect();
    let ctrl_sum_expr = compiled
        .state_vars
        .iter()
        .map(|&v| format!("st.x{v}"))
        .collect::<Vec<_>>()
        .join(" + ");
    let shadow_terms: Vec<String> = compiled
        .shadow_vars
        .iter()
        .flatten()
        .map(|&v| format!("st.x{v}"))
        .collect();
    let shadow_sum_expr = if shadow_terms.is_empty() {
        "0".to_string()
    } else {
        shadow_terms.join(" + ")
    };
    let reg_params = (0..num_regs)
        .map(|r| format!("r{r}"))
        .collect::<Vec<_>>()
        .join(" ");
    let reg_typed = (0..num_regs)
        .map(|r| format!("(r{r} : Nat)"))
        .collect::<Vec<_>>()
        .join(" ");

    let _ = writeln!(
        s,
        "def pcBit (pc k : Nat) : Nat := if pc == k then 1 else 0\n\n\
         private theorem pcBit_ne {{a b : Nat}} (h : a ≠ b) : pcBit a b = 0 := by\n\
         \x20 unfold pcBit\n\
         \x20 have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr h\n\
         \x20 rw [hbeq]\n\
         \x20 rfl\n\n\
         def encodeState (m : FusedState) : State :=\n  {{ {} }}\n\n\
         def encodeHalt {reg_typed} : State :=\n  encodeState ⟨{halt_state}, {}⟩\n\n\
         def controlTokenSum (st : State) : Nat := {ctrl_sum_expr}\n\n\
         def shadowTokenSum (st : State) : Nat := {shadow_sum_expr}\n\n\
         def validControl (st : State) : Prop :=\n\
         \x20 controlTokenSum st = 1 ∧ shadowTokenSum st = 0\n",
        enc_fields.join(", "),
        (0..num_regs)
            .map(|r| format!("r{r}"))
            .collect::<Vec<_>>()
            .join(", ")
    );

    // `encodeState_validControl` & `fusedStep_pc_lt` & `runFused_pc_lt`
    let _ = writeln!(
        s,
        "theorem encodeState_validControl (m : FusedState) (hpc : m.pc < {n_states}) :\n\
         \x20   validControl (encodeState m) := by\n\
         \x20 cases m with\n\
         \x20 | mk pc {reg_params} =>\n\
         \x20   simp only [] at hpc\n\
         \x20   match pc, hpc with"
    );
    for st_i in 0..n_states {
        let _ = writeln!(
            s,
            "    | {st_i}, _ => exact ⟨rfl, rfl⟩"
        );
    }
    let _ = writeln!(
        s,
        "    | _ + {n_states}, hpc => omega\n\n\
         theorem fusedStep_pc_lt (m : FusedState) (hpc : m.pc < {n_states}) :\n\
         \x20   (fusedStep m).pc < {n_states} := by\n\
         \x20 cases m with\n\
         \x20 | mk pc {reg_params} =>\n\
         \x20   simp only [] at hpc\n\
         \x20   match pc, hpc with"
    );
    for (st_i, &instr) in program.iter().enumerate() {
        match instr {
            FusedL0Instr::Inc { .. } | FusedL0Instr::Halt => {
                let _ = writeln!(s, "    | {st_i}, _ => simp [fusedStep]");
            }
            FusedL0Instr::JzDec { reg, .. }
            | FusedL0Instr::JzDecInc { reg, .. }
            | FusedL0Instr::JzDecIncZInc { reg, .. } => {
                let _ = writeln!(s, "    | {st_i}, _ => cases r{reg} <;> simp [fusedStep]");
            }
        }
    }
    let _ = writeln!(
        s,
        "    | _ + {n_states}, hpc => omega\n\n\
         theorem runFused_pc_lt (k : Nat) (m : FusedState) (hpc : m.pc < {n_states}) :\n\
         \x20   (runFused k m).pc < {n_states} := by\n\
         \x20 induction k generalizing m with\n\
         \x20 | zero => exact hpc\n\
         \x20 | succ n ih => exact ih (fusedStep m) (fusedStep_pc_lt m hpc)\n"
    );

    // `stepBlock_inactive` for all states in one fast lemma!
    let _ = writeln!(
        s,
        "theorem stepBlock_inactive (i : Nat) (m : FusedState) (hne : m.pc ≠ i) :\n\
         \x20   stepBlock i (encodeState m) = encodeState m := by\n\
         \x20 match i with"
    );
    for (i, ops_i) in state_block_ops.iter().enumerate() {
        if ops_i.is_empty() {
            let _ = writeln!(s, "  | {i} => rfl");
        } else {
            let _ = writeln!(s, "  | {i} =>\n    simp only [stepBlock]");
            for &op_idx in ops_i {
                if op_is_shadow[op_idx] {
                    let _ = writeln!(s, "    rw [stepOp{op_idx}_zero _ rfl]");
                } else {
                    let _ = writeln!(
                        s,
                        "    rw [stepOp{op_idx}_zero _ (pcBit_ne hne)]"
                    );
                }
            }
        }
    }
    let _ = writeln!(s, "  | _ + {n_states} => rfl\n");

    // `stepBlock_active` for all states (each block unfolds ONLY 1..3 ops, ZERO `omega`!)
    let _ = writeln!(
        s,
        "theorem stepBlock_active (i : Nat) (m : FusedState) (hpc : m.pc = i) :\n\
         \x20   stepBlock i (encodeState m) = encodeState (fusedStep m) := by\n\
         \x20 cases m with\n\
         \x20 | mk pc {reg_params} =>\n\
         \x20   simp only [] at hpc\n\
         \x20   subst hpc\n\
         \x20   match pc with"
    );
    for (i, &instr) in program.iter().enumerate() {
        let ops_i = &state_block_ops[i];
        let step_names = ops_i
            .iter()
            .map(|&idx| format!("stepOp{idx}"))
            .collect::<Vec<_>>()
            .join(", ");
        match instr {
            FusedL0Instr::Halt => {
                let _ = writeln!(s, "    | {i} => rfl");
            }
            FusedL0Instr::Inc { .. } => {
                let _ = writeln!(
                    s,
                    "    | {i} =>\n\
                     \x20     simp only [stepBlock, encodeState, fusedStep]\n\
                     \x20     simp only [pcBit, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false]\n\
                     \x20     simp only [{step_names}, Nat.zero_add, Nat.add_zero]"
                );
            }
            FusedL0Instr::JzDec { reg, .. }
            | FusedL0Instr::JzDecInc { reg, .. }
            | FusedL0Instr::JzDecIncZInc { reg, .. } => {
                let delta_idx = ops_i[0];
                let reg_is_first =
                    compiled.ops[delta_idx].sources[0] == compiled.reg_vars[reg] as u32;
                let zero_cmp = if reg_is_first {
                    "Nat.zero_le, ite_true"
                } else {
                    "not_add_one_le_zero, ite_false"
                };
                let gt_cmp = if reg_is_first {
                    "not_succ_succ_le_one, ite_false"
                } else {
                    "one_le_succ_succ, ite_true"
                };
                let _ = writeln!(
                    s,
                    "    | {i} =>\n\
                     \x20     cases r{reg} with\n\
                     \x20     | zero =>\n\
                     \x20       simp only [stepBlock, encodeState, fusedStep]\n\
                     \x20       simp only [pcBit, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false]\n\
                     \x20       simp only [{step_names}, {zero_cmp}, Nat.sub_zero, Nat.add_zero, Nat.zero_add]\n\
                     \x20     | succ k =>\n\
                     \x20       cases k with\n\
                     \x20       | zero =>\n\
                     \x20         simp only [stepBlock, encodeState, fusedStep]\n\
                     \x20         simp only [pcBit, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false]\n\
                     \x20         simp only [{step_names}, Nat.le_refl, ite_true, Nat.sub_self, Nat.sub_zero, Nat.add_zero, Nat.zero_add]\n\
                     \x20       | succ k' =>\n\
                     \x20         simp only [stepBlock, encodeState, fusedStep]\n\
                     \x20         simp only [pcBit, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false]\n\
                     \x20         simp only [{step_names}, {gt_cmp}, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero, Nat.zero_add]"
                );
            }
        }
    }
    let _ = writeln!(s, "    | _ + {n_states} => rfl\n");

    // Suffix simulation theorems + main theorems (`stepPass_simulates_fused_bounded`,
    // `runSteps_simulates_fused`, `control_token_conserved`, `halt_fixed_point`).
    let _ = writeln!(
        s,
        "theorem stepFrom_lt (rem : Nat) (hrem : rem <= {n_states}) (m : FusedState)\n\
         \x20   (hlt : m.pc < {n_states} - rem) :\n\
         \x20   stepFrom rem (encodeState m) = encodeState m := by\n\
         \x20 induction rem with\n\
         \x20 | zero => rfl\n\
         \x20 | succ r ih =>\n\
         \x20   simp only [stepFrom]\n\
         \x20   have hne : m.pc ≠ {last_idx} - r := by omega\n\
         \x20   rw [stepBlock_inactive ({last_idx} - r) m hne]\n\
         \x20   exact ih (by omega) (by omega)\n\n\
         theorem stepFrom_simulates_bounded (rem : Nat) (hrem : rem <= {n_states}) (m : FusedState)\n\
         \x20   (hlo : {n_states} - rem <= m.pc) (hhi : m.pc < {n_states}) :\n\
         \x20   ∃ k, 1 <= k ∧ k <= rem ∧ stepFrom rem (encodeState m) = encodeState (runFused k m) := by\n\
         \x20 induction rem generalizing m with\n\
         \x20 | zero => omega\n\
         \x20 | succ r ih =>\n\
         \x20   simp only [stepFrom]\n\
         \x20   by_cases heq : m.pc = {last_idx} - r\n\
         \x20   · rw [stepBlock_active ({last_idx} - r) m heq]\n\
         \x20     have hnext_hi : (fusedStep m).pc < {n_states} := fusedStep_pc_lt m hhi\n\
         \x20     by_cases hback : (fusedStep m).pc < {n_states} - r\n\
         \x20     · refine ⟨1, Nat.le_refl 1, by omega, ?_⟩\n\
         \x20       simpa [runFused] using stepFrom_lt r (by omega) (fusedStep m) hback\n\
         \x20     · have hfwd : {n_states} - r <= (fusedStep m).pc := by omega\n\
         \x20       obtain ⟨k', hk1, hkr, hk_eq⟩ := ih (by omega) (fusedStep m) hfwd hnext_hi\n\
         \x20       exact ⟨k' + 1, by omega, by omega, by simpa [runFused] using hk_eq⟩\n\
         \x20   · rw [stepBlock_inactive ({last_idx} - r) m heq]\n\
         \x20     have hgt : {n_states} - r <= m.pc := by omega\n\
         \x20     obtain ⟨k, hk1, hkr, hk_eq⟩ := ih (by omega) m hgt hhi\n\
         \x20     exact ⟨k, hk1, by omega, hk_eq⟩\n\n\
         theorem stepPass_simulates_fused_bounded (m : FusedState) (hpc : m.pc < {n_states}) :\n\
         \x20   ∃ k, 1 <= k ∧ k <= {n_states} ∧ stepPass (encodeState m) = encodeState (runFused k m) :=\n\
         \x20 stepFrom_simulates_bounded {n_states} (Nat.le_refl {n_states}) m (Nat.zero_le _) hpc\n\n\
         theorem runSteps_simulates_fused (t : Nat) (m : FusedState) (hpc : m.pc < {n_states}) :\n\
         \x20   ∃ k, runSteps t (encodeState m) = encodeState (runFused k m) := by\n\
         \x20 induction t generalizing m with\n\
         \x20 | zero => exact ⟨0, rfl⟩\n\
         \x20 | succ n ih =>\n\
         \x20   simp only [runSteps]\n\
         \x20   obtain ⟨k1, _, _, hk1⟩ := stepPass_simulates_fused_bounded m hpc\n\
         \x20   rw [hk1]\n\
         \x20   obtain ⟨k2, hk2⟩ := ih (runFused k1 m) (runFused_pc_lt k1 m hpc)\n\
         \x20   exact ⟨k1 + k2, by rw [hk2, runFused_add]⟩\n\n\
         theorem control_token_conserved (m : FusedState) (hpc : m.pc < {n_states}) :\n\
         \x20   validControl (encodeState m) ∧ validControl (stepPass (encodeState m)) := by\n\
         \x20 constructor\n\
         \x20 · exact encodeState_validControl m hpc\n\
         \x20 · obtain ⟨k, _, _, hk⟩ := stepPass_simulates_fused_bounded m hpc\n\
         \x20   rw [hk]\n\
         \x20   exact encodeState_validControl (runFused k m) (runFused_pc_lt k m hpc)\n\n\
         theorem runFused_halt (k : Nat) (m : FusedState) (hh : m.pc = {halt_state}) :\n\
         \x20   runFused k m = m := by\n\
         \x20 induction k with\n\
         \x20 | zero => rfl\n\
         \x20 | succ n ih =>\n\
         \x20   simp only [runFused]\n\
         \x20   have hstep : fusedStep m = m := by\n\
         \x20     cases m; simp only [] at hh; subst hh; rfl\n\
         \x20   rw [hstep, ih]\n\n\
         theorem halt_fixed_point {reg_typed} :\n\
         \x20   stepPass (encodeHalt {reg_params}) = encodeHalt {reg_params} := by\n\
         \x20 unfold encodeHalt\n\
         \x20 obtain ⟨k, _, _, hk⟩ := stepPass_simulates_fused_bounded ⟨{halt_state}, {}⟩ (by simp)\n\
         \x20 rw [hk, runFused_halt k _ rfl]\n\n\
         end BlindUniversalCTS",
        (0..num_regs)
            .map(|r| format!("r{r}"))
            .collect::<Vec<_>>()
            .join(", ")
    );

    Ok(s)
}

/// Export the standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 soundness proof for
/// the 25-state, 52-op, 38-var Universal Cyclic Tag System (`785`-bit guardless `L0` record).
pub fn export_lean4_universal_cts_soundness() -> Result<String, String> {
    let (num_regs, program) = universal_cts_program();
    export_lean4_fused_soundness(num_regs, &program)
}
