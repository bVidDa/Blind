//! Zero-axiom, zero-sorry Lean 4.36.0 exporter for `ConeRouterLock` (Axiom 17).

use super::*;

impl LeanCtx<'_> {
    /// Zero-axiom, zero-sorry Lean 4.36.0 exporter for `ConeRouterLock` (arbitrary-period
    /// cone cycles `p in 1..=8` and branched multi-cone routers).
    pub(super) fn emit_cone_router(&self, s: &mut String, cr: &ConeRouterCert) {
        let tr = cr.transient_steps as usize;
        let k = cr.core_vars.len();
        let n_cones = cr.cones.len();
        let comp = self.analyze_component(&cr.core_vars);
        let mut tracked = comp.ro_guards.clone();
        for &v in cr.core_vars.iter().chain(core::iter::once(&self.sv)) {
            if !tracked.contains(&v) {
                tracked.push(v);
            }
        }
        let id_sym: Vec<Vec<i64>> = (0..k)
            .map(|i| {
                let mut v = vec![0i64; k];
                v[i] = 1;
                v
            })
            .collect();

        let _ = writeln!(s, "def routerPrefix : Nat := {tr}\n");
        if tr > 0 {
            self.emit_prefix_pos(s, "routerPrefix");
        }

        // Emit `def routerCone{q} (st : State) : Prop` for each cone q in 0..n_cones.
        let mut cone_lens: Vec<usize> = Vec::with_capacity(n_cones);
        for (q, node) in cr.cones.iter().enumerate() {
            let mut cl = self.cone_clauses(
                "st",
                &cr.core_vars,
                &comp.ro_guards,
                node.zero_mask,
                node.pos_mask,
                &node.ineqs,
            );
            if !cr.core_vars.contains(&self.sv) {
                cl.push(format!("st.x{} > 0", self.sv));
            }
            if cl.is_empty() {
                cl.push("True".into());
            }
            cone_lens.push(cl.len());
            let _ = writeln!(
                s,
                "def routerCone{q} (st : State) : Prop :=\n  {}\n",
                cl.join(" ∧ ")
            );
        }

        // Disjunctive invariant `routerInv st := routerCone0 st ∨ ... ∨ routerCone{K-1} st`.
        let disj = (0..n_cones)
            .map(|q| format!("routerCone{q} st"))
            .collect::<Vec<_>>()
            .join(" ∨ ");
        let _ = writeln!(s, "def routerInv (st : State) : Prop :=\n  {disj}\n");

        // Helper wrapping a proof of `routerCone{idx} st` into `routerInv st`.
        let wrap_disj = |inner: String, idx: usize| -> String {
            if n_cones == 1 {
                inner
            } else {
                (0..idx).fold(
                    if idx + 1 == n_cones {
                        inner
                    } else {
                        format!("Or.inl ({inner})")
                    },
                    |a, _| format!("Or.inr ({a})"),
                )
            }
        };

        // Base case: `runSteps routerPrefix initState` satisfies `routerCone0`.
        let init_c0 = "by unfold routerCone0; decide".to_string();
        let _ = writeln!(
            s,
            "theorem router_init : routerInv (runSteps routerPrefix initState) := by\n  unfold routerInv\n  exact {}\n",
            wrap_disj(init_c0, 0)
        );

        // Per-cone step lemmas: `routerCone{q} st -> routerInv (stepPass st)`.
        for (q, node) in cr.cones.iter().enumerate() {
            if node.transitions.len() == 1 && node.transitions[0].guard_ineqs.is_empty() {
                let target = node.transitions[0].target_cone;
                let _ = writeln!(
                    s,
                    "theorem routerStep{q} (st : State) (h : routerCone{q} st) : routerInv (stepPass st) := by\n  simp only [routerCone{q}] at h\n  unfold stepPass"
                );
                let (br, _, _) = self.trace_cone_pass(
                    &comp,
                    &cr.core_vars,
                    node.zero_mask,
                    node.pos_mask,
                    &node.ineqs,
                    &id_sym,
                );
                let end_st = self.emit_linear_chain(s, &tracked, &br, "st", "");
                let prf = format!(
                    "by simp only [routerCone{target}]; {}",
                    and_omega(cone_lens[target])
                );
                let _ = writeln!(
                    s,
                    "  unfold routerInv\n  exact {}\n",
                    wrap_disj(prf, target)
                );
                let _ = end_st;
            } else {
                let mut tr_guard_props: Vec<(Vec<String>, String)> =
                    Vec::with_capacity(node.transitions.len());
                let mut atom_specs: Vec<(Vec<i64>, bool, String)> = Vec::new();
                for (j, tr) in node.transitions.iter().enumerate() {
                    let target = tr.target_cone;
                    let g_cl = self.cone_clauses("st", &cr.core_vars, &[], 0, 0, &tr.guard_ineqs);
                    for (coeffs, strict) in &tr.guard_ineqs {
                        let neg_c: Vec<i64> = coeffs.iter().map(|&c| -c).collect();
                        let already = atom_specs.iter().any(|(ac, ast, _)| {
                            (ac == coeffs && *ast == *strict) || (ac == &neg_c && *ast != *strict)
                        });
                        if !already {
                            let mut single = self.cone_clauses(
                                "st",
                                &cr.core_vars,
                                &[],
                                0,
                                0,
                                &[(coeffs.clone(), *strict)],
                            );
                            if let Some(prop) = single.pop() {
                                atom_specs.push((coeffs.clone(), *strict, prop));
                            }
                        }
                    }
                    let g_prop = if g_cl.is_empty() {
                        "True".to_string()
                    } else {
                        g_cl.join(" ∧ ")
                    };
                    let mut ext_ineqs = node.ineqs.clone();
                    ext_ineqs.extend(tr.guard_ineqs.iter().cloned());
                    let (br, _, _) = self.trace_cone_pass(
                        &comp,
                        &cr.core_vars,
                        node.zero_mask,
                        node.pos_mask,
                        &ext_ineqs,
                        &id_sym,
                    );
                    let _ = writeln!(
                        s,
                        "theorem routerStep{q}_br{j} (st : State) (h : routerCone{q} st) (hg : {g_prop}) : routerInv (stepPass st) := by\n  simp only [routerCone{q}] at h\n  unfold stepPass"
                    );
                    let end_st = self.emit_linear_chain(s, &tracked, &br, "st", "");
                    let prf = format!(
                        "by simp only [routerCone{target}]; {}",
                        and_omega(cone_lens[target])
                    );
                    let _ = writeln!(
                        s,
                        "  unfold routerInv\n  exact {}\n",
                        wrap_disj(prf, target)
                    );
                    let _ = end_st;
                    tr_guard_props.push((g_cl, g_prop));
                }

                let mut leaf_arms: Vec<String> =
                    vec![format!("(simp only [routerCone{q}] at h; omega)")];
                for (j, (g_cl, _)) in tr_guard_props.iter().enumerate() {
                    if g_cl.is_empty() {
                        leaf_arms.push(format!("(exact routerStep{q}_br{j} st h trivial)"));
                    } else {
                        let strict_and_omega = match g_cl.len() {
                            0 => "trivial".to_string(),
                            1 => "omega".to_string(),
                            n => format!("exact ⟨{}⟩", vec!["by omega"; n].join(", ")),
                        };
                        leaf_arms.push(format!(
                            "(exact routerStep{q}_br{j} st h (by simp only [routerCone{q}] at h; {strict_and_omega}))"
                        ));
                    }
                }
                let leaf_tac = format!("first | {}", leaf_arms.join(" | "));
                let atom_props: Vec<&str> = atom_specs.iter().map(|(_, _, p)| p.as_str()).collect();

                fn emit_cases_tree(
                    s: &mut String,
                    atoms: &[&str],
                    depth: usize,
                    indent: usize,
                    leaf_tac: &str,
                ) {
                    let ind = " ".repeat(indent);
                    if depth >= atoms.len() {
                        let _ = writeln!(s, "{ind}{leaf_tac}");
                        return;
                    }
                    let _ = writeln!(s, "{ind}by_cases ha{depth} : ({})", atoms[depth]);
                    let _ = writeln!(s, "{ind}·");
                    emit_cases_tree(s, atoms, depth + 1, indent + 2, leaf_tac);
                    let _ = writeln!(s, "{ind}·");
                    emit_cases_tree(s, atoms, depth + 1, indent + 2, leaf_tac);
                }

                let _ = writeln!(
                    s,
                    "theorem routerStep{q} (st : State) (h : routerCone{q} st) : routerInv (stepPass st) := by"
                );
                emit_cases_tree(s, &atom_props, 0, 2, &leaf_tac);
                let _ = writeln!(s);
            }
        }

        // Assemble inductive step `routerInv_stepPass`.
        let _ = writeln!(
            s,
            "theorem routerInv_stepPass (st : State) (h : routerInv st) : routerInv (stepPass st) := by\n  simp only [routerInv] at h"
        );
        if n_cones == 1 {
            let _ = writeln!(s, "  exact routerStep0 st h\n");
        } else {
            for q in 0..n_cones {
                let ind = " ".repeat(2 + 2 * q);
                if q + 1 < n_cones {
                    let _ = writeln!(
                        s,
                        "{ind}cases h with\n{ind}| inl h{q} => exact routerStep{q} st h{q}\n{ind}| inr h =>"
                    );
                } else {
                    let _ = writeln!(s, "{ind}exact routerStep{q} st h\n");
                }
            }
        }

        emit_runsteps_ind(s, "routerInv", "routerInv");

        // Safety: every cone implies `st.x{sv} > 0`.
        let _ = writeln!(
            s,
            "theorem routerInv_implies_pos (st : State) (h : routerInv st) : st.x{} > 0 := by\n  simp only [routerInv] at h",
            self.sv
        );
        if n_cones == 1 {
            let _ = writeln!(s, "  simp only [routerCone0] at h; omega\n");
        } else {
            for q in 0..n_cones {
                let ind = " ".repeat(2 + 2 * q);
                if q + 1 < n_cones {
                    let _ = writeln!(
                        s,
                        "{ind}cases h with\n{ind}| inl h{q} => simp only [routerCone{q}] at h{q}; omega\n{ind}| inr h =>"
                    );
                } else {
                    let _ = writeln!(s, "{ind}simp only [routerCone{q}] at h; omega\n");
                }
            }
        }

        self.emit_never_zero_prefixed(
            s,
            "routerPrefix",
            tr,
            "exact routerInv_implies_pos _ (routerInv_runSteps t initState router_init)",
            "exact routerInv_implies_pos _ (routerInv_runSteps (t - routerPrefix) (runSteps routerPrefix initState) router_init)",
        );
    }
}
