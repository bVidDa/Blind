//! Lean 4.37.0 simulation bridge (`namespace BlindFractran`) composing exact
//! unreduced FRACTRAN prime-exponent semantics directly with `BlindIts`.
//!
//! Zero floats, zero Mathlib, zero `sorry`, zero extra axioms, 0 warnings.

use core::fmt::Write;

use blind_its::{export_multiloc_lean4, MultiLocCert, MultiLocMode, MultiLocSpec};

use super::{FractranLowering, FractranProgram, PhaseLayout};

fn lean_int(v: i64) -> String {
    if v >= 0 {
        format!("({v} : Int)")
    } else {
        format!("(-{} : Int)", v.unsigned_abs())
    }
}

fn state_args(st: &str, n: usize) -> String {
    (0..n)
        .map(|i| format!("{st}.x{i}"))
        .collect::<Vec<_>>()
        .join(" ")
}

fn emit_pick_disj(s: &mut String, indent: &str, idx: usize, total: usize) {
    for _ in 0..idx {
        let _ = writeln!(s, "{indent}apply Or.inr");
    }
    if idx + 1 < total {
        let _ = writeln!(s, "{indent}apply Or.inl");
    }
}

fn emit_rule_proof(s: &mut String, pad: &str, rj: usize, total: usize, n: usize, simps: &str) {
    let _ = writeln!(s, "{pad}unfold BlindIts.Step");
    emit_pick_disj(s, pad, rj, total);
    let mut parts = vec!["rfl", "?_", "rfl"];
    parts.extend(std::iter::repeat_n("?_", n));
    let _ = writeln!(s, "{pad}refine ⟨{}⟩", parts.join(", "));
    let _ = writeln!(
        s,
        "{pad}all_goals (try simp [BlindIts.Guard_{rj}{simps}] at *)"
    );
    let _ = writeln!(s, "{pad}all_goals (repeat' apply And.intro)");
    let _ = writeln!(s, "{pad}all_goals (first | trivial | omega)");
}

fn emit_skipped_frac_proof(
    s: &mut String,
    pad: &str,
    ph: usize,
    layout: &PhaseLayout,
    fi: usize,
    den_tbl: &[Vec<i64>],
    sp: &[usize],
) {
    let needs_zero_sp = sp
        .iter()
        .enumerate()
        .any(|(si, &v)| den_tbl[fi][v] > 0 && !(ph > 0 && si == ph - 1));
    let target_fi = if needs_zero_sp {
        fi
    } else {
        layout.nodes.last().map_or(fi, |nd| nd.frac_idx)
    };
    if sp.is_empty() {
        let _ = writeln!(
            s,
            "{pad}(try simp [FracEnabled_{target_fi}] at *); all_goals omega"
        );
    } else {
        let _ = writeln!(
            s,
            "{pad}(try simp [PhaseEq_{ph}, FracEnabled_{target_fi}] at *); all_goals omega"
        );
    }
}

fn emit_phase_split_header(s: &mut String, num_phases: usize) {
    if num_phases == 1 {
        let _ = writeln!(s, "  have hph0 : PhaseEq_0 s := hp");
    } else {
        let ph_pat = (0..num_phases)
            .map(|ph| format!("hph{ph}"))
            .collect::<Vec<_>>()
            .join(" | ");
        let _ = writeln!(s, "  unfold PhaseInv at hp; rcases hp with {ph_pat}");
    }
}

fn emit_frac_rcases(s: &mut String, pad: &str, m: usize) {
    if m == 1 {
        let _ = writeln!(s, "{pad}have hf0 := hs");
    } else {
        let f_pat = (0..m)
            .map(|fi| format!("hf{fi}"))
            .collect::<Vec<_>>()
            .join(" | ");
        let _ = writeln!(s, "{pad}rcases hs with {f_pat}");
    }
}

/// Emit a complete standalone Lean 4.37.0 proof composing `BlindIts` with an
/// exact FRACTRAN prime-exponent simulation bridge (`namespace BlindFractran`).
pub fn export_fractran_lean4(
    prog: &FractranProgram,
    spec: &MultiLocSpec,
    lowering: &FractranLowering,
    cert: &MultiLocCert,
) -> Option<String> {
    let mut s = export_multiloc_lean4(spec, cert)?;
    let n = lowering.primes.len();
    let m = prog.fractions.len();
    let total_rules = spec.its.rules.len();
    let sp = &lowering.state_prime_indices;
    let num_phases = lowering.phases.len();

    let (mut num_tbl, mut den_tbl) = (vec![vec![0i64; n]; m], vec![vec![0i64; n]; m]);
    for (fi, f) in prog.fractions.iter().enumerate() {
        for &(p, e) in &f.num_exps {
            if let Ok(vi) = lowering.primes.binary_search(&p) {
                num_tbl[fi][vi] = i64::from(e);
            }
        }
        for &(p, e) in &f.den_exps {
            if let Ok(vi) = lowering.primes.binary_search(&p) {
                den_tbl[fi][vi] = i64::from(e);
            }
        }
    }

    let _ = writeln!(
        s,
        "\n-- FRACTRAN Prime-Exponent Semantics & Simulation Bridge\n\
         namespace BlindFractran\n\n\
         structure FState where"
    );
    for i in 0..n {
        let _ = writeln!(s, "  x{i} : Int");
    }
    let (s_args, sp_args) = (state_args("s", n), state_args("s'", n));
    let _ = writeln!(
        s,
        "\ndef FInit (s : FState) : Prop := BlindIts.Init {s_args}\n"
    );

    for fi in 0..m {
        let guards: Vec<String> = den_tbl[fi]
            .iter()
            .enumerate()
            .filter(|&(_, &d)| d > 0)
            .map(|(vi, &d)| format!("{} ≤ s.x{vi}", lean_int(d)))
            .collect();
        let g_body = if guards.is_empty() {
            "True".to_owned()
        } else {
            guards.join(" ∧ ")
        };
        let updates: Vec<String> = (0..n)
            .map(|vi| {
                let d = num_tbl[fi][vi] - den_tbl[fi][vi];
                if d == 0 {
                    format!("s'.x{vi} = s.x{vi}")
                } else {
                    format!("s'.x{vi} = s.x{vi} + {}", lean_int(d))
                }
            })
            .collect();
        let _ = writeln!(s, "abbrev FracEnabled_{fi} (s : FState) : Prop := {g_body}");
        let _ = writeln!(
            s,
            "def FracApply_{fi} (s s' : FState) : Prop := {}",
            updates.join(" ∧ ")
        );
    }

    let step_body = if m == 0 {
        "False".to_owned()
    } else {
        (0..m)
            .map(|fi| {
                let mut cl: Vec<String> = (0..fi).map(|j| format!("¬ FracEnabled_{j} s")).collect();
                cl.push(format!("FracEnabled_{fi} s"));
                cl.push(format!("FracApply_{fi} s s'"));
                format!("({})", cl.join(" ∧ "))
            })
            .collect::<Vec<_>>()
            .join(" ∨ ")
    };
    let halts_body = if m == 0 {
        "True".to_owned()
    } else {
        (0..m)
            .map(|fi| format!("(¬ FracEnabled_{fi} s)"))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    };
    let _ = writeln!(
        s,
        "\ndef FractranStep (s s' : FState) : Prop := {step_body}\n\
         def FractranHalts (s : FState) : Prop := {halts_body}\n\n\
         inductive FReachable : FState → Prop where\n\
         | init {{s : FState}} : FInit s → FReachable s\n\
         | step {{s s' : FState}} : FReachable s → FractranStep s s' → FReachable s'\n"
    );

    for ph in 0..num_phases {
        if sp.is_empty() {
            let _ = writeln!(s, "def PhaseEq_{ph} (_s : FState) : Prop := True");
        } else {
            let eqs: Vec<String> = sp
                .iter()
                .enumerate()
                .map(|(si, &v)| {
                    let val = if ph > 0 && si == ph - 1 { 1 } else { 0 };
                    format!("s.x{v} = ({val} : Int)")
                })
                .collect();
            let _ = writeln!(
                s,
                "def PhaseEq_{ph} (s : FState) : Prop := {}",
                eqs.join(" ∧ ")
            );
        }
    }
    let phase_disj = (0..num_phases)
        .map(|ph| format!("PhaseEq_{ph} s"))
        .collect::<Vec<_>>()
        .join(" ∨ ");
    let mut pe_expr = format!("{}", lowering.phases[0].entry_loc);
    for (si, &v) in sp.iter().enumerate().rev() {
        pe_expr = format!(
            "if s.x{v} = (1 : Int) then {} else ({pe_expr})",
            lowering.phases[si + 1].entry_loc
        );
    }
    let _ = writeln!(
        s,
        "def PhaseInv (s : FState) : Prop := {phase_disj}\n\
         def phaseEntry (s : FState) : Nat := {pe_expr}\n"
    );

    for (ph, layout) in lowering.phases.iter().enumerate() {
        if sp.is_empty() {
            let _ = writeln!(
                s,
                "theorem phase_entry_{ph} (s : FState) (_h : PhaseEq_{ph} s) : phaseEntry s = {} := rfl",
                layout.entry_loc
            );
        } else {
            let _ = writeln!(
                s,
                "theorem phase_entry_{ph} (s : FState) (h : PhaseEq_{ph} s) : phaseEntry s = {} := by\n  simp only [PhaseEq_{ph}] at h; simp [phaseEntry, h]",
                layout.entry_loc
            );
        }
    }

    let init_ph = lowering.init_phase;
    if sp.is_empty() {
        let _ = writeln!(
            s,
            "\ntheorem phase_inv_init (s : FState) (_h : FInit s) : PhaseInv s := trivial\n\
             theorem phase_inv_step (s s' : FState) (_hp : PhaseInv s) (_hs : FractranStep s s') : PhaseInv s' := trivial\n"
        );
    } else {
        let _ = writeln!(
            s,
            "\ntheorem phase_inv_init (s : FState) (h : FInit s) : PhaseInv s := by\n  unfold PhaseInv"
        );
        emit_pick_disj(&mut s, "  ", init_ph, num_phases);
        let _ = writeln!(
            s,
            "  simp [FInit, BlindIts.Init, PhaseEq_{init_ph}] at *; all_goals (repeat' apply And.intro); all_goals omega\n"
        );
        let _ = writeln!(
            s,
            "theorem phase_inv_step (s s' : FState) (hp : PhaseInv s) (hs : FractranStep s s') : PhaseInv s' := by"
        );
        if m == 0 {
            let _ = writeln!(s, "  exact False.elim hs\n");
        } else {
            emit_phase_split_header(&mut s, num_phases);
            let _ = writeln!(s, "  unfold PhaseInv; unfold FractranStep at hs");
            for (ph, layout) in lowering.phases.iter().enumerate() {
                let _ = writeln!(s, "  ·");
                emit_frac_rcases(&mut s, "    ", m);
                for fi in 0..m {
                    let b = if m == 1 { "    " } else { "    · " };
                    if let Some(nd) = layout.nodes.iter().find(|nd| nd.frac_idx == fi) {
                        let tph = nd.fire_target_phase;
                        let p2 = if m == 1 { "    " } else { "      " };
                        if m > 1 {
                            let _ = writeln!(s, "    ·");
                        }
                        emit_pick_disj(&mut s, p2, tph, num_phases);
                        let _ = writeln!(
                            s,
                            "{p2}simp [PhaseEq_{ph}, PhaseEq_{tph}, FracApply_{fi}] at *; all_goals (repeat' apply And.intro); all_goals omega"
                        );
                    } else {
                        emit_skipped_frac_proof(&mut s, b, ph, layout, fi, &den_tbl, sp);
                    }
                }
            }
            let _ = writeln!(s);
        }
    }

    // Per-node `fire_{ph}_{pos}` and `fall_{ph}_{pos}` helper lemmas (O(m) proof size).
    for (ph, layout) in lowering.phases.iter().enumerate() {
        for (pos, nd) in layout.nodes.iter().enumerate() {
            let fi = nd.frac_idx;
            let target_entry = lowering.phases[nd.fire_target_phase].entry_loc;
            let has_den = den_tbl[fi].iter().any(|&d| d > 0);
            let fire_simps = if has_den {
                format!(", FracEnabled_{fi}, FracApply_{fi}")
            } else {
                format!(", FracApply_{fi}")
            };
            let _ = writeln!(
                s,
                "theorem fire_{ph}_{pos} (s s' : FState) (he : FracEnabled_{fi} s) (ha : FracApply_{fi} s s') : BlindIts.Step {} {s_args} {target_entry} {sp_args} := by",
                nd.loc
            );
            emit_rule_proof(&mut s, "  ", nd.fire_rule_idx, total_rules, n, &fire_simps);

            if !nd.fall_rules.is_empty() {
                let next_loc = if pos + 1 < layout.nodes.len() {
                    layout.nodes[pos + 1].loc
                } else {
                    lowering.halt_loc
                };
                let fall_simps = if sp.is_empty() {
                    format!(", FracEnabled_{fi}")
                } else {
                    format!(", PhaseEq_{ph}, FracEnabled_{fi}")
                };
                let _ = writeln!(
                    s,
                    "theorem fall_{ph}_{pos} (s : FState) (hph : PhaseEq_{ph} s) (hneg : ¬ FracEnabled_{fi} s) : BlindIts.Step {} {s_args} {next_loc} {s_args} := by",
                    nd.loc
                );
                if nd.fall_rules.len() == 1 {
                    emit_rule_proof(
                        &mut s,
                        "  ",
                        nd.fall_rules[0].2,
                        total_rules,
                        n,
                        &fall_simps,
                    );
                } else {
                    for (idx, &(v, den_v, rj)) in nd.fall_rules.iter().enumerate() {
                        let pad = "  ".repeat(idx + 1);
                        if idx + 1 < nd.fall_rules.len() {
                            let _ = writeln!(
                                s,
                                "{pad}by_cases hfall_{idx} : s.x{v} ≤ {}\n{pad}·",
                                lean_int(den_v - 1)
                            );
                            emit_rule_proof(
                                &mut s,
                                &format!("{pad}  "),
                                rj,
                                total_rules,
                                n,
                                &fall_simps,
                            );
                            let _ = writeln!(s, "{pad}·");
                        } else {
                            emit_rule_proof(&mut s, &pad, rj, total_rules, n, &fall_simps);
                        }
                    }
                }
            }
        }
    }
    let _ = writeln!(s);

    match &spec.mode {
        MultiLocMode::Safety(_) => {
            emit_lean_safety_bridge(&mut s, lowering, m, &den_tbl, &s_args, &sp_args);
        }
        MultiLocMode::Termination => {
            emit_lean_term_bridge(&mut s, lowering, n, m, &den_tbl, &s_args, &sp_args);
        }
    }

    let _ = writeln!(s, "\nend BlindFractran");
    Some(s)
}

fn emit_lean_safety_bridge(
    s: &mut String,
    lowering: &FractranLowering,
    m: usize,
    den_tbl: &[Vec<i64>],
    s_args: &str,
    sp_args: &str,
) {
    let sp = &lowering.state_prime_indices;
    let num_phases = lowering.phases.len();
    let _ = writeln!(
        s,
        "theorem step_to_reach (s s' : FState) (hp : PhaseInv s)\n\
         \x20   (hr : BlindIts.Reachable (phaseEntry s) {s_args}) (hs : FractranStep s s') :\n\
         \x20   BlindIts.Reachable (phaseEntry s') {sp_args} := by\n\
         \x20 unfold FractranStep at hs"
    );
    if m == 0 {
        let _ = writeln!(s, "  exact False.elim hs\n");
    } else {
        emit_phase_split_header(s, num_phases);
        for (ph, layout) in lowering.phases.iter().enumerate() {
            let p1 = if num_phases == 1 { "  " } else { "    " };
            if num_phases > 1 {
                let _ = writeln!(s, "  ·");
            }
            let _ = writeln!(s, "{p1}rw [phase_entry_{ph} s hph{ph}] at hr");
            emit_frac_rcases(s, p1, m);
            for fi in 0..m {
                let p2 = if m == 1 {
                    p1.to_owned()
                } else {
                    format!("{p1}  ")
                };
                if m > 1 {
                    let _ = writeln!(s, "{p1}·");
                }
                if let Some((pos, nd)) = layout
                    .nodes
                    .iter()
                    .enumerate()
                    .find(|(_, x)| x.frac_idx == fi)
                {
                    let tph = nd.fire_target_phase;
                    let mut names: Vec<String> = (0..fi).map(|j| format!("hne{j}")).collect();
                    names.extend(["he".to_owned(), "ha".to_owned()]);
                    let _ = writeln!(s, "{p2}rcases hf{fi} with ⟨{}⟩", names.join(", "));
                    for (step_idx, prev_nd) in layout.nodes.iter().enumerate().take(pos) {
                        let _ = writeln!(
                            s,
                            "{p2}have hr := BlindIts.Reachable.step hr (fall_{ph}_{step_idx} s hph{ph} hne{})",
                            prev_nd.frac_idx
                        );
                    }
                    if sp.is_empty() {
                        let _ = writeln!(s, "{p2}have hph' : PhaseEq_{tph} s' := trivial");
                    } else {
                        let _ = writeln!(
                            s,
                            "{p2}have hph' : PhaseEq_{tph} s' := by simp [PhaseEq_{ph}, PhaseEq_{tph}, FracApply_{fi}] at hph{ph} ha ⊢; (repeat' apply And.intro); all_goals omega"
                        );
                    }
                    let _ = writeln!(
                        s,
                        "{p2}rw [phase_entry_{tph} s' hph']\n\
                         {p2}exact BlindIts.Reachable.step hr (fire_{ph}_{pos} s s' he ha)"
                    );
                } else {
                    emit_skipped_frac_proof(s, &p2, ph, layout, fi, den_tbl, sp);
                }
            }
        }
        let _ = writeln!(s);
    }

    let init_ph = lowering.init_phase;
    let hph0_line = if sp.is_empty() {
        format!("have hph0 : PhaseEq_{init_ph} s0 := trivial")
    } else {
        format!("have hph0 : PhaseEq_{init_ph} s0 := by simp [FInit, BlindIts.Init, PhaseEq_{init_ph}] at *; (repeat' apply And.intro); all_goals omega")
    };
    let _ = writeln!(
        s,
        "theorem reach_sim {{s : FState}} (hr : FReachable s) : PhaseInv s ∧ BlindIts.Reachable (phaseEntry s) {s_args} := by\n\
         \x20 induction hr with\n\
         \x20 | init h0 =>\n\
         \x20   rename_i s0; have hp := phase_inv_init s0 h0\n\
         \x20   {hph0_line}\n\
         \x20   rw [phase_entry_{init_ph} s0 hph0]; exact ⟨hp, BlindIts.Reachable.init h0⟩\n\
         \x20 | step _ hs ih => exact ⟨phase_inv_step _ _ ih.1 hs, step_to_reach _ _ ih.1 ih.2 hs⟩\n\n\
         theorem halts_to_bad (s : FState) (hp : PhaseInv s) (hr : BlindIts.Reachable (phaseEntry s) {s_args}) (hh : FractranHalts s) :\n\
         \x20   BlindIts.Reachable {} {s_args} := by",
        lowering.halt_loc
    );
    emit_phase_split_header(s, num_phases);
    for (ph, layout) in lowering.phases.iter().enumerate() {
        let p1 = if num_phases == 1 { "  " } else { "    " };
        if num_phases > 1 {
            let _ = writeln!(s, "  ·");
        }
        if layout.ends_unconditional {
            let last_fi = layout.nodes.last().map_or(0, |nd| nd.frac_idx);
            if sp.is_empty() {
                let _ = writeln!(s, "{p1}simp [FractranHalts, FracEnabled_{last_fi}] at hh");
            } else {
                let _ = writeln!(
                    s,
                    "{p1}simp [FractranHalts, PhaseEq_{ph}, FracEnabled_{last_fi}] at hph{ph} hh; omega"
                );
            }
        } else {
            let _ = writeln!(s, "{p1}rw [phase_entry_{ph} s hph{ph}] at hr");
            if m == 1 {
                let _ = writeln!(s, "{p1}have hne0 : ¬ FracEnabled_0 s := hh");
            } else if m > 1 {
                let names = (0..m)
                    .map(|fi| format!("hne{fi}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(s, "{p1}rcases hh with ⟨{names}⟩");
            }
            for (step_idx, nd) in layout.nodes.iter().enumerate() {
                let _ = writeln!(
                    s,
                    "{p1}have hr := BlindIts.Reachable.step hr (fall_{ph}_{step_idx} s hph{ph} hne{})",
                    nd.frac_idx
                );
            }
            let _ = writeln!(s, "{p1}exact hr");
        }
    }
    let _ = writeln!(
        s,
        "\ntheorem fractran_never_halts {{s : FState}} (hr : FReachable s) : ¬ FractranHalts s := by\n\
         \x20 intro hh; have h := reach_sim hr; exact BlindIts.safety (halts_to_bad s h.1 h.2 hh) ⟨rfl, trivial⟩"
    );
}

fn emit_lean_term_bridge(
    s: &mut String,
    lowering: &FractranLowering,
    n: usize,
    m: usize,
    den_tbl: &[Vec<i64>],
    s_args: &str,
    sp_args: &str,
) {
    if m == 0 {
        let _ = writeln!(
            s,
            "theorem fractran_terminates (f : Nat → FState) (_h0 : FInit (f 0))\n\
             \x20   (hstep : ∀ t : Nat, FractranStep (f t) (f (t + 1))) : False := False.elim (hstep 0)"
        );
        return;
    }

    let sp = &lowering.state_prime_indices;
    let num_phases = lowering.phases.len();
    for (ph, layout) in lowering.phases.iter().enumerate() {
        let len = layout.nodes.len().max(1);
        let mut expr = format!("{len}");
        for (pos, nd) in layout
            .nodes
            .iter()
            .enumerate()
            .take(len.saturating_sub(1))
            .rev()
        {
            expr = format!(
                "if FracEnabled_{} s then {} else ({expr})",
                nd.frac_idx,
                pos + 1
            );
        }
        let _ = writeln!(
            s,
            "def stepLen_{ph} (s : FState) : Nat := {expr}\n\
             def stepLoc_{ph} (k : Nat) : Nat := match k with"
        );
        for (pos, nd) in layout.nodes.iter().enumerate() {
            let _ = writeln!(s, "  | {pos} => {}", nd.loc);
        }
        let _ = writeln!(s, "  | _ => {}", layout.entry_loc);
        let _ = writeln!(
            s,
            "theorem step_len_bounds_{ph} (s : FState) : 0 < stepLen_{ph} s ∧ stepLen_{ph} s ≤ {len} := by\n  unfold stepLen_{ph}"
        );
        let depth = len.saturating_sub(1);
        for (pos, nd) in layout.nodes.iter().enumerate().take(depth) {
            let pad = "  ".repeat(pos + 1);
            let _ = writeln!(
                s,
                "{pad}by_cases h_{pos} : FracEnabled_{} s\n\
                 {pad}· rw [ite_eq_left h_{pos}]; omega\n\
                 {pad}· rw [ite_eq_right h_{pos}]",
                nd.frac_idx
            );
        }
        let _ = writeln!(s, "{}omega", "  ".repeat(depth + 1));
    }

    let (mut len_expr, mut loc_expr) = ("stepLen_0 s".to_owned(), "stepLoc_0 k".to_owned());
    for (si, &v) in sp.iter().enumerate().rev() {
        let ph = si + 1;
        len_expr = format!("if s.x{v} = (1 : Int) then stepLen_{ph} s else ({len_expr})");
        loc_expr = format!("if s.x{v} = (1 : Int) then stepLoc_{ph} k else ({loc_expr})");
    }
    let loc_defs = (0..num_phases)
        .map(|ph| format!("stepLoc_{ph}"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        s,
        "\ndef stepLen (s : FState) : Nat := {len_expr}\n\
         def stepLoc (s : FState) (k : Nat) : Nat := {loc_expr}\n\n\
         theorem step_len_pos (s : FState) : 0 < stepLen s := by\n  unfold stepLen"
    );
    for (si, &v) in sp.iter().enumerate() {
        let ph = si + 1;
        let pad = "  ".repeat(si + 1);
        let _ = writeln!(
            s,
            "{pad}by_cases hs_{si} : s.x{v} = (1 : Int)\n\
             {pad}· rw [ite_eq_left hs_{si}]; exact (step_len_bounds_{ph} s).1\n\
             {pad}· rw [ite_eq_right hs_{si}]"
        );
    }
    let _ = writeln!(
        s,
        "{}exact (step_len_bounds_0 s).1\n",
        "  ".repeat(sp.len() + 1)
    );
    let _ = writeln!(
        s,
        "theorem step_loc_zero (s : FState) : stepLoc s 0 = phaseEntry s := by\n  simp [stepLoc, phaseEntry, {loc_defs}]\n"
    );

    for ph in 0..num_phases {
        if sp.is_empty() {
            let _ = writeln!(s, "theorem step_len_{ph} (s : FState) (_h : PhaseEq_{ph} s) : stepLen s = stepLen_{ph} s := rfl");
            let _ = writeln!(s, "theorem step_loc_{ph} (s : FState) (k : Nat) (_h : PhaseEq_{ph} s) : stepLoc s k = stepLoc_{ph} k := rfl");
        } else {
            let _ = writeln!(s, "theorem step_len_{ph} (s : FState) (h : PhaseEq_{ph} s) : stepLen s = stepLen_{ph} s := by\n  simp only [PhaseEq_{ph}] at h; simp [stepLen, h]");
            let _ = writeln!(s, "theorem step_loc_{ph} (s : FState) (k : Nat) (h : PhaseEq_{ph} s) : stepLoc s k = stepLoc_{ph} k := by\n  simp only [PhaseEq_{ph}] at h; simp [stepLoc, h]");
        }
    }

    let _ = writeln!(
        s,
        "\ntheorem step_sim_fallthrough (s s' : FState) (k : Nat) (hp : PhaseInv s) (hs : FractranStep s s') (hk : k + 1 < stepLen s) :\n\
         \x20   BlindIts.Step (stepLoc s k) {s_args} (stepLoc s (k + 1)) {s_args} := by"
    );
    emit_phase_split_header(s, num_phases);
    for (ph, layout) in lowering.phases.iter().enumerate() {
        let p1 = if num_phases == 1 { "  " } else { "    " };
        if num_phases > 1 {
            let _ = writeln!(s, "  ·");
        }
        let _ = writeln!(
            s,
            "{p1}rw [step_len_{ph} s hph{ph}] at hk; rw [step_loc_{ph} s k hph{ph}, step_loc_{ph} s (k + 1) hph{ph}]"
        );
        if layout.nodes.len() <= 1 {
            let _ = writeln!(s, "{p1}have hle := (step_len_bounds_{ph} s).2; omega");
        } else {
            let _ = writeln!(s, "{p1}match k, hk with");
            for pos in 0..(layout.nodes.len() - 1) {
                let nd = &layout.nodes[pos];
                let _ = writeln!(
                    s,
                    "{p1}| {pos}, hk =>\n\
                     {p1}  have hneg : ¬ FracEnabled_{} s := by\n\
                     {p1}    intro he; unfold stepLen_{ph} at hk",
                    nd.frac_idx
                );
                for (prev_pos, prev_nd) in layout.nodes.iter().enumerate().take(pos) {
                    let prev_fi = prev_nd.frac_idx;
                    let pad = format!("{p1}    {}", "  ".repeat(prev_pos));
                    let _ = writeln!(
                        s,
                        "{pad}by_cases hp_{prev_pos} : FracEnabled_{prev_fi} s\n\
                         {pad}· rw [ite_eq_left hp_{prev_pos}] at hk; omega\n\
                         {pad}· rw [ite_eq_right hp_{prev_pos}] at hk"
                    );
                }
                let leaf_pad = format!("{p1}    {}", "  ".repeat(pos));
                let _ = writeln!(
                    s,
                    "{leaf_pad}rw [ite_eq_left he] at hk; omega\n\
                     {p1}  exact fall_{ph}_{pos} s hph{ph} hneg"
                );
            }
            let _ = writeln!(
                s,
                "{p1}| _ + {}, hk => have hle := (step_len_bounds_{ph} s).2; omega",
                layout.nodes.len() - 1
            );
        }
    }

    let _ = writeln!(
        s,
        "\ntheorem step_sim_fire (s s' : FState) (k : Nat) (hp : PhaseInv s) (hs : FractranStep s s') (hk : k + 1 = stepLen s) :\n\
         \x20   BlindIts.Step (stepLoc s k) {s_args} (phaseEntry s') {sp_args} := by\n\
         \x20 unfold FractranStep at hs"
    );
    emit_phase_split_header(s, num_phases);
    for (ph, layout) in lowering.phases.iter().enumerate() {
        let p1 = if num_phases == 1 { "  " } else { "    " };
        if num_phases > 1 {
            let _ = writeln!(s, "  ·");
        }
        let _ = writeln!(
            s,
            "{p1}rw [step_len_{ph} s hph{ph}] at hk; rw [step_loc_{ph} s k hph{ph}]"
        );
        emit_frac_rcases(s, p1, m);
        for fi in 0..m {
            let p2 = if m == 1 {
                p1.to_owned()
            } else {
                format!("{p1}  ")
            };
            if m > 1 {
                let _ = writeln!(s, "{p1}·");
            }
            if let Some((pos, nd)) = layout
                .nodes
                .iter()
                .enumerate()
                .find(|(_, x)| x.frac_idx == fi)
            {
                let tph = nd.fire_target_phase;
                let mut names: Vec<String> = (0..fi).map(|j| format!("hne{j}")).collect();
                names.extend(["he".to_owned(), "ha".to_owned()]);
                let _ = writeln!(s, "{p2}rcases hf{fi} with ⟨{}⟩", names.join(", "));
                let mut rws: Vec<String> = (0..pos)
                    .map(|p| format!("ite_eq_right hne{}", layout.nodes[p].frac_idx))
                    .collect();
                if pos + 1 < layout.nodes.len() {
                    rws.push("ite_eq_left he".to_owned());
                }
                if rws.is_empty() {
                    let _ = writeln!(
                        s,
                        "{p2}have hk_eq : k = {pos} := by unfold stepLen_{ph} at hk; omega"
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "{p2}have hk_eq : k = {pos} := by unfold stepLen_{ph} at hk; rw [{}] at hk; omega",
                        rws.join(", ")
                    );
                }
                let _ = writeln!(s, "{p2}subst hk_eq");
                if sp.is_empty() {
                    let _ = writeln!(s, "{p2}have hph' : PhaseEq_{tph} s' := trivial");
                } else {
                    let _ = writeln!(
                        s,
                        "{p2}have hph' : PhaseEq_{tph} s' := by simp [PhaseEq_{ph}, PhaseEq_{tph}, FracApply_{fi}] at hph{ph} ha ⊢; (repeat' apply And.intro); all_goals omega"
                    );
                }
                let _ = writeln!(
                    s,
                    "{p2}rw [phase_entry_{tph} s' hph']\n\
                     {p2}exact fire_{ph}_{pos} s s' he ha"
                );
            } else {
                emit_skipped_frac_proof(s, &p2, ph, layout, fi, den_tbl, sp);
            }
        }
    }

    let fp_args = (0..n)
        .map(|i| format!("(f p.1).x{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let init_ph = lowering.init_phase;
    let hph0_term = if sp.is_empty() {
        format!("have hph0 : PhaseEq_{init_ph} (f 0) := trivial")
    } else {
        format!("have hph0 : PhaseEq_{init_ph} (f 0) := by simp [FInit, BlindIts.Init, PhaseEq_{init_ph}] at *; (repeat' apply And.intro); all_goals omega")
    };
    let _ = writeln!(
        s,
        "\ndef locate (f : Nat → FState) : Nat → Nat × Nat\n\
         \x20 | 0 => (0, 0)\n\
         \x20 | s + 1 => let p := locate f s; if p.2 + 1 < stepLen (f p.1) then (p.1, p.2 + 1) else (p.1 + 1, 0)\n\n\
         theorem locate_lt (f : Nat → FState) (s : Nat) : (locate f s).2 < stepLen (f (locate f s).1) := by\n\
         \x20 induction s with\n\
         \x20 | zero => simpa [locate] using step_len_pos (f 0)\n\
         \x20 | succ s _ =>\n\
         \x20   simp only [locate]\n\
         \x20   split\n\
         \x20   · omega\n\
         \x20   · exact step_len_pos (f ((locate f s).1 + 1))\n\n\
         def liftTrace (f : Nat → FState) (s : Nat) : BlindIts.CfgState := let p := locate f s; ⟨stepLoc (f p.1) p.2, {fp_args}⟩\n\n\
         theorem fractran_terminates (f : Nat → FState) (h0 : FInit (f 0)) (hstep : ∀ t : Nat, FractranStep (f t) (f (t + 1))) : False := by\n\
         \x20 have hpi : ∀ t : Nat, PhaseInv (f t) := by\n\
         \x20   intro t; induction t with\n\
         \x20   | zero => exact phase_inv_init (f 0) h0\n\
         \x20   | succ t ih => exact phase_inv_step (f t) (f (t + 1)) ih (hstep t)\n\
         \x20 apply BlindIts.no_infinite_run (liftTrace f)\n\
         \x20 · simp only [liftTrace, locate, step_loc_zero]\n\
         \x20   {hph0_term}\n\
         \x20   exact phase_entry_{init_ph} (f 0) hph0\n\
         \x20 · exact h0\n\
         \x20 · intro s; have hlt := locate_lt f s; dsimp only [liftTrace]; simp only [locate]\n\
         \x20   split\n\
         \x20   · rename_i hlt'; exact step_sim_fallthrough (f (locate f s).1) (f ((locate f s).1 + 1)) (locate f s).2 (hpi (locate f s).1) (hstep (locate f s).1) hlt'\n\
         \x20   · rename_i hge; rw [step_loc_zero]; exact step_sim_fire (f (locate f s).1) (f ((locate f s).1 + 1)) (locate f s).2 (hpi (locate f s).1) (hstep (locate f s).1) (by omega)"
    );
}
