//! Zero-axiom, zero-sorry, zero-Mathlib Lean 4.37.0 stuttering equivalence certifier
//! (`stepL1 s = project (iterL0 (callIters s + 1) (lift s))`) by induction on `k`.

use blind_ir::RegionIr;
use core::fmt::Write;

use super::lean4::{
    emit_body_pres_lemmas, emit_call_def, emit_op, emit_struct, mk_tup, CLOSE_BRANCHES,
};
use super::{split_single_call, L1Reduction};

pub(super) fn emit_lean4_stuttering(region: &RegionIr, red: &L1Reduction) -> Option<String> {
    let (w, fw) = (region.width, red.flat_width);
    let (one_v, act_v) = (red.phase_one_var?, red.phase_active_var?);
    let sp = split_single_call(region)?;
    let (n_body, n_post) = (sp.body_ops.len(), sp.post_ops.len());
    if !sp.pre_ops.is_empty() || fw != w + 2 || red.flat_ops.len() != 2 + n_body + n_post {
        return None;
    }
    let (t, g_opt, c_opt) = (
        sp.timer as usize,
        sp.guard.map(|g| g as usize),
        sp.counter.map(|c| c as usize),
    );

    let mut out = String::with_capacity(8192);
    let _ = writeln!(
        out,
        "-- Blind Wave 69: StutteringFlatten (zero-axiom Lean 4.37.0)\n"
    );
    emit_struct(&mut out, "State", "v", w);
    emit_struct(&mut out, "FlatState", "f", fw);

    let mut role: Vec<Option<usize>> = vec![None; fw];
    for (ov, &fv) in red.orig_to_flat.iter().enumerate() {
        if fv >= fw || fv == one_v || fv == act_v || role[fv].is_some() {
            return None;
        }
        role[fv] = Some(ov);
    }
    let lwp_fs: Vec<String> = (0..fw)
        .map(|fv| {
            if fv == one_v {
                "o".into()
            } else if fv == act_v {
                "a".into()
            } else {
                format!("s.v{}", role[fv].unwrap())
            }
        })
        .collect();
    let proj_fs: Vec<String> = red
        .orig_to_flat
        .iter()
        .map(|&fv| format!("f.f{fv}"))
        .collect();
    let wtc_fs: Vec<String> = (0..w)
        .map(|v| {
            if v == t {
                "tv".into()
            } else if c_opt == Some(v) {
                "cv".into()
            } else {
                format!("s.v{v}")
            }
        })
        .collect();
    let _ = writeln!(
        out,
        "def liftWithPhase (s : State) (o a : Nat) : FlatState := {}\n\
         def lift (s : State) : FlatState := liftWithPhase s 1 0\n\
         def project (f : FlatState) : State := {}\n\
         theorem project_lift (s : State) : project (lift s) = s := by cases s; rfl\n\
         def withTC (s : State) (tv cv : Nat) : State := {}\n\
         theorem withTC_withTC (s : State) (t1 c1 t2 c2 : Nat) :\n\
         \x20 withTC (withTC s t1 c1) t2 c2 = withTC s t2 c2 := by cases s; rfl\n",
        mk_tup(&lwp_fs),
        mk_tup(&proj_fs),
        mk_tup(&wtc_fs)
    );

    for (i, op) in sp.body_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalBodyOp{i}"), "State", "v", w, op);
    }
    emit_call_def(&mut out, "", w, t, g_opt, c_opt, n_body, "evalBodyOp");
    for (i, op) in sp.post_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalPostOp{i}"), "State", "v", w, op);
    }
    let post_e = (0..n_post).fold("s".to_string(), |a, i| format!("evalPostOp{i} ({a})"));
    let _ = writeln!(
        out,
        "def stepPost (s : State) : State :=\n  {post_e}\n\n\
         def stepL1 (s : State) : State :=\n  stepPost (evalCall s)\n"
    );

    for (i, op) in red.flat_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalL0Op{i}"), "FlatState", "f", fw, op);
    }
    let l0_e = (0..red.flat_ops.len()).fold("f".to_string(), |a, i| format!("evalL0Op{i} ({a})"));
    let ci_body = if g_opt.is_some() {
        format!("(iterBody s.v{t} 0 s).2")
    } else {
        format!("s.v{t}")
    };
    let _ = writeln!(
        out,
        "def stepL0 (f : FlatState) : FlatState :=\n  {l0_e}\n\n\
         def iterL0 : Nat → FlatState → FlatState\n\
         \x20 | 0, f => f\n\
         \x20 | m + 1, f => iterL0 m (stepL0 f)\n\n\
         def callIters (s : State) : Nat := {ci_body}\n"
    );

    let mut tc_vars = vec![t];
    tc_vars.extend(c_opt);
    emit_body_pres_lemmas(&mut out, &tc_vars, n_body);
    for i in 0..n_body {
        let _ = writeln!(
            out,
            "theorem bodyOp{i}_withTC (s : State) (tv cv : Nat) :\n\
             \x20 evalBodyOp{i} (withTC s tv cv) = withTC (evalBodyOp{i} s) tv cv := by\n\
             \x20 cases s; simp only [evalBodyOp{i}, withTC] <;> {CLOSE_BRANCHES}\n"
        );
    }
    let _ = writeln!(
        out,
        "theorem stepBody_withTC (s : State) (tv cv : Nat) :\n\
         \x20 stepBody (withTC s tv cv) = withTC (stepBody s) tv cv := by\n\
         \x20 unfold stepBody"
    );
    for i in 0..n_body {
        let _ = writeln!(out, "  rw [bodyOp{i}_withTC]");
    }
    let _ = writeln!(out);

    let c_expr = c_opt.map_or_else(|| "0".into(), |c| format!("s.v{c}"));
    let c_inc = c_opt.map_or_else(|| "0".into(), |c| format!("s.v{c} + 1"));
    let exit_c = match g_opt {
        Some(g) => format!("(h : s.v{t} = 0 ∨ s.v{g} = 0)"),
        None => format!("(h : s.v{t} = 0)"),
    };
    let tick_c = match g_opt {
        Some(g) => format!("(ht : s.v{t} = n + 1) (hg : s.v{g} > 0)"),
        None => format!("(ht : s.v{t} = n + 1)"),
    };
    let _ = writeln!(
        out,
        "theorem jzdec_exit (s : State) {exit_c} : evalL0Op0 (liftWithPhase s 1 0) = liftWithPhase s 1 0 := by\n\
         \x20 cases s; simp only [evalL0Op0, liftWithPhase] at * <;> {CLOSE_BRANCHES}\n\
         theorem jzdec_tick (n : Nat) (s : State) {tick_c} :\n\
         \x20 evalL0Op0 (liftWithPhase s 1 0) = liftWithPhase (withTC s n ({c_inc})) 0 1 := by\n\
         \x20 cases s; simp only [evalL0Op0, liftWithPhase, withTC] at * <;> {CLOSE_BRANCHES}\n"
    );
    for i in 0..n_body {
        let li = 1 + i;
        let _ = writeln!(
            out,
            "theorem bactive{i}_skip (s : State) : evalL0Op{li} (liftWithPhase s 1 0) = liftWithPhase s 1 0 := by\n\
             \x20 cases s; simp [evalL0Op{li}, liftWithPhase]\n\
             theorem bactive{i}_run (s : State) : evalL0Op{li} (liftWithPhase s 0 1) = liftWithPhase (evalBodyOp{i} s) 0 1 := by\n\
             \x20 cases s; simp only [evalL0Op{li}, evalBodyOp{i}, liftWithPhase] <;> {CLOSE_BRANCHES}\n"
        );
    }
    for j in 0..n_post {
        let li = 1 + n_body + j;
        let _ = writeln!(
            out,
            "theorem pone{j}_run (s : State) : evalL0Op{li} (liftWithPhase s 1 0) = liftWithPhase (evalPostOp{j} s) 1 0 := by\n\
             \x20 cases s; simp only [evalL0Op{li}, evalPostOp{j}, liftWithPhase] <;> {CLOSE_BRANCHES}\n\
             theorem pone{j}_skip (s : State) : evalL0Op{li} (liftWithPhase s 0 1) = liftWithPhase s 0 1 := by\n\
             \x20 cases s; simp [evalL0Op{li}, liftWithPhase]\n"
        );
    }
    let ret_i = 1 + n_body + n_post;
    let _ = writeln!(
        out,
        "theorem ret_skip (s : State) : evalL0Op{ret_i} (liftWithPhase s 1 0) = liftWithPhase s 1 0 := by\n\
         \x20 cases s; simp [evalL0Op{ret_i}, liftWithPhase]\n\
         theorem ret_run (s : State) : evalL0Op{ret_i} (liftWithPhase s 0 1) = liftWithPhase s 1 0 := by\n\
         \x20 cases s; simp [evalL0Op{ret_i}, liftWithPhase]\n\
         theorem stepL0_exit (s : State) {exit_c} : stepL0 (lift s) = lift (stepPost s) := by\n\
         \x20 unfold stepL0 lift stepPost; rw [jzdec_exit s h]"
    );
    for i in 0..n_body {
        let _ = writeln!(out, "  rw [bactive{i}_skip]");
    }
    for j in 0..n_post {
        let _ = writeln!(out, "  rw [pone{j}_run]");
    }
    let tick_a = if g_opt.is_some() { "ht hg" } else { "ht" };
    let _ = writeln!(
        out,
        "  rw [ret_skip]\n\n\
         theorem stepL0_tick (n : Nat) (s : State) {tick_c} :\n\
         \x20 stepL0 (lift s) = lift (withTC (stepBody s) n ({c_inc})) := by\n\
         \x20 unfold stepL0 lift; rw [jzdec_tick n s {tick_a}]"
    );
    for i in 0..n_body {
        let _ = writeln!(out, "  rw [bactive{i}_run]");
    }
    for j in 0..n_post {
        let _ = writeln!(out, "  rw [pone{j}_skip]");
    }
    let _ = writeln!(
        out,
        "  rw [ret_run]\n\
         \x20 change liftWithPhase (stepBody (withTC s n ({c_inc}))) 1 0 = _\n\
         \x20 rw [stepBody_withTC]\n"
    );

    if let Some(g) = g_opt {
        for &pv in &tc_vars {
            let _ = writeln!(
                out,
                "theorem iterBody_pres_v{pv} (n d : Nat) (s : State) : (iterBody n d s).1.v{pv} = s.v{pv} := by\n\
                 \x20 induction n generalizing d s with\n\
                 \x20 | zero => rfl\n\
                 \x20 | succ n ih =>\n\
                 \x20   simp only [iterBody]; split\n\
                 \x20   · rw [ih, stepBody_pres_v{pv}]\n\
                 \x20   · rfl\n"
            );
        }
        let rw_hpc = c_opt.map_or_else(String::new, |c| {
            format!("; rw [iterBody_pres_v{c} s.v{t} 0 s]")
        });
        let _ = writeln!(
            out,
            "theorem iterBody_shift (n d : Nat) (s : State) :\n\
             \x20 iterBody n (d + 1) s = ((iterBody n d s).1, (iterBody n d s).2 + 1) := by\n\
             \x20 induction n generalizing d s with\n\
             \x20 | zero => rfl\n\
             \x20 | succ n ih =>\n\
             \x20   simp only [iterBody]; split\n\
             \x20   · exact ih (d + 1) (stepBody s)\n\
             \x20   · rfl\n\n\
             theorem iterBody_withTC (n d : Nat) (s : State) (tv cv : Nat) :\n\
             \x20 iterBody n d (withTC s tv cv) = (withTC (iterBody n d s).1 tv cv, (iterBody n d s).2) := by\n\
             \x20 induction n generalizing d s with\n\
             \x20 | zero => rfl\n\
             \x20 | succ n ih =>\n\
             \x20   simp only [iterBody]\n\
             \x20   have hge : (withTC s tv cv).v{g} = s.v{g} := rfl\n\
             \x20   rw [hge]; split\n\
             \x20   · rw [stepBody_withTC]; exact ih (d + 1) (stepBody s)\n\
             \x20   · rfl\n\n\
             theorem iterL0_sim (n : Nat) (s : State) (ht : s.v{t} = n) :\n\
             \x20 iterL0 ((iterBody n 0 s).2 + 1) (lift s) =\n\
             \x20   lift (stepPost (withTC (iterBody n 0 s).1 (n - (iterBody n 0 s).2) ({c_expr} + (iterBody n 0 s).2))) := by\n\
             \x20 induction n generalizing s with\n\
             \x20 | zero =>\n\
             \x20   simp only [iterBody, iterL0]; rw [stepL0_exit s (Or.inl ht)]\n\
             \x20   have hw : withTC s 0 ({c_expr} + 0) = s := by cases s; simp only [withTC] at * <;> grind\n\
             \x20   rw [hw]\n\
             \x20 | succ n ih =>\n\
             \x20   by_cases hg : s.v{g} > 0\n\
             \x20   · simp only [iterBody, hg, ite_true, iterBody_shift]\n\
             \x20     change iterL0 ((iterBody n 0 (stepBody s)).2 + 1) (stepL0 (lift s)) = _\n\
             \x20     rw [stepL0_tick n s ht hg]\n\
             \x20     let s1 := withTC (stepBody s) n ({c_inc})\n\
             \x20     have hbi := iterBody_withTC n 0 (stepBody s) n ({c_inc})\n\
             \x20     have hih := ih s1 rfl\n\
             \x20     rw [hbi] at hih; simp only at hih; rw [hih, withTC_withTC]\n\
             \x20     congr 2; simp only [withTC, s1] <;> grind\n\
             \x20   · have hg0 : s.v{g} = 0 := by omega\n\
             \x20     simp only [iterBody, hg, ite_false, iterL0]; rw [stepL0_exit s (Or.inr hg0)]\n\
             \x20     have hw : withTC s (n + 1 - 0) ({c_expr} + 0) = s := by cases s; simp only [withTC] at * <;> grind\n\
             \x20     rw [hw]\n\n\
             theorem l1_reduce_stuttering_lift (s : State) :\n\
             \x20 iterL0 (callIters s + 1) (lift s) = lift (stepL1 s) := by\n\
             \x20 unfold callIters; rw [iterL0_sim s.v{t} s rfl]; congr 1; unfold stepL1 evalCall\n\
             \x20 by_cases htg : s.v{t} > 0 ∧ s.v{g} > 0\n\
             \x20 · simp only [htg, and_self, ite_true]; congr 1\n\
             \x20   dsimp only [withTC]; rw [iterBody_pres_v{t} s.v{t} 0 s]{rw_hpc}\n\
             \x20 · simp only [htg, ite_false]\n\
             \x20   have h0 : iterBody s.v{t} 0 s = (s, 0) := by\n\
             \x20     rcases Nat.eq_zero_or_pos s.v{t} with ht0 | htp\n\
             \x20     · rw [ht0]; rfl\n\
             \x20     · have hg0 : ¬ (s.v{g} > 0) := fun hg => htg ⟨htp, hg⟩\n\
             \x20       obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htp)\n\
             \x20       rw [hk]; simp [iterBody, hg0]\n\
             \x20   have hw : withTC s (s.v{t} - 0) ({c_expr} + 0) = s := by cases s; simp only [withTC] <;> grind\n\
             \x20   rw [h0]; dsimp only; rw [hw]\n\n\
             theorem l1_reduce_stuttering_equiv (s : State) :\n\
             \x20 stepL1 s = project (iterL0 (callIters s + 1) (lift s)) := by\n\
             \x20 rw [l1_reduce_stuttering_lift, project_lift]"
        );
    } else {
        for &pv in &tc_vars {
            let _ = writeln!(
                out,
                "theorem iterBody_pres_v{pv} (n : Nat) (s : State) : (iterBody n s).v{pv} = s.v{pv} := by\n\
                 \x20 induction n generalizing s with\n\
                 \x20 | zero => rfl\n\
                 \x20 | succ n ih => simp only [iterBody]; rw [ih, stepBody_pres_v{pv}]\n"
            );
        }
        let hpc = c_opt.map_or_else(String::new, |c| {
            format!("have hpc := iterBody_pres_v{c} s.v{t} s")
        });
        let succ_close = if c_opt.is_some() {
            "congr 2; simp only [iterBody, withTC, s1]; congr 1 <;> omega"
        } else {
            "congr 2"
        };
        let _ = writeln!(
            out,
            "theorem iterBody_withTC (n : Nat) (s : State) (tv cv : Nat) :\n\
             \x20 iterBody n (withTC s tv cv) = withTC (iterBody n s) tv cv := by\n\
             \x20 induction n generalizing s with\n\
             \x20 | zero => rfl\n\
             \x20 | succ n ih => simp only [iterBody]; rw [stepBody_withTC, ih]\n\n\
             theorem iterL0_sim (n : Nat) (s : State) (ht : s.v{t} = n) :\n\
             \x20 iterL0 (n + 1) (lift s) = lift (stepPost (withTC (iterBody n s) 0 ({c_expr} + n))) := by\n\
             \x20 induction n generalizing s with\n\
             \x20 | zero =>\n\
             \x20   simp only [iterBody, iterL0]; rw [stepL0_exit s ht]\n\
             \x20   have hw : withTC s 0 ({c_expr} + 0) = s := by cases s; simp only [withTC] at *; congr 1 <;> omega\n\
             \x20   rw [hw]\n\
             \x20 | succ n ih =>\n\
             \x20   change iterL0 (n + 1) (stepL0 (lift s)) = _\n\
             \x20   rw [stepL0_tick n s ht]\n\
             \x20   let s1 := withTC (stepBody s) n ({c_inc})\n\
             \x20   have hih := ih s1 rfl\n\
             \x20   rw [iterBody_withTC, withTC_withTC] at hih; rw [hih]\n\
             \x20   {succ_close}\n\n\
             theorem l1_reduce_stuttering_lift (s : State) :\n\
             \x20 iterL0 (callIters s + 1) (lift s) = lift (stepL1 s) := by\n\
             \x20 unfold callIters; rw [iterL0_sim s.v{t} s rfl]; congr 1; unfold stepL1 evalCall\n\
             \x20 by_cases ht : s.v{t} > 0\n\
             \x20 · simp only [ht, ite_true]; congr 1\n\
             \x20   have hpt := iterBody_pres_v{t} s.v{t} s\n\
             \x20   {hpc}\n\
             \x20   dsimp only [withTC]; congr 1 <;> omega\n\
             \x20 · have ht0 : s.v{t} = 0 := by omega\n\
             \x20   simp only [ht, ite_false]; simp only [ht0, iterBody]; congr 1\n\
             \x20   cases s; simp only [withTC] at * <;> grind\n\n\
             theorem l1_reduce_stuttering_equiv (s : State) :\n\
             \x20 stepL1 s = project (iterL0 (callIters s + 1) (lift s)) := by\n\
             \x20 rw [l1_reduce_stuttering_lift, project_lift]"
        );
    }
    let _ = writeln!(
        out,
        "\ntheorem iterL0_add (a b : Nat) (f : FlatState) :\n\
         \x20 iterL0 (a + b) f = iterL0 b (iterL0 a f) := by\n\
         \x20 induction a generalizing f with\n\
         \x20 | zero => rw [Nat.zero_add]; rfl\n\
         \x20 | succ m ih => rw [Nat.succ_add]; exact ih (stepL0 f)\n\n\
         def runRegion : Nat → State → State\n\
         \x20 | 0, s => s\n\
         \x20 | t + 1, s => runRegion t (stepL1 s)\n\n\
         def totalL0Steps : Nat → State → Nat\n\
         \x20 | 0, _ => 0\n\
         \x20 | t + 1, s => (callIters s + 1) + totalL0Steps t (stepL1 s)\n\n\
         theorem iterL0_runRegion (t : Nat) (s : State) :\n\
         \x20 iterL0 (totalL0Steps t s) (lift s) = lift (runRegion t s) := by\n\
         \x20 induction t generalizing s with\n\
         \x20 | zero => rfl\n\
         \x20 | succ m ih =>\n\
         \x20   unfold totalL0Steps runRegion\n\
         \x20   rw [iterL0_add, l1_reduce_stuttering_lift]\n\
         \x20   exact ih (stepL1 s)"
    );
    Some(out)
}
