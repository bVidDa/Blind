use super::common::{
    and_omega, and_tac, dedup_guards, emit_chunked_prefix_and_pos, emit_runsteps_ind,
    op_branch_eq_prop, OpBranch,
};
use super::*;

fn emit_scale_op_cases(
    s: &mut String,
    guards: &[usize],
    delta: Option<(usize, usize)>,
    has_mult_ge2: bool,
    idx: usize,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    let mut lemmas = vec!["Nat.mul_zero", "Nat.mul_add"];
    if delta.is_some() {
        lemmas.push("Nat.mul_sub_left_distrib");
    }
    if has_mult_ge2 {
        lemmas.push("Nat.mul_left_comm");
        lemmas.push("Nat.mul_assoc");
    }
    let mul_simp = format!("simp only [{}]", lemmas.join(", "));
    if idx == guards.len() {
        if let Some((a, b)) = delta {
            let _ = writeln!(
                s,
                "{ind}by_cases hd : st.x{a} <= st.x{b}\n\
                 {ind}· have hd' : k * st.x{a} <= k * st.x{b} := (scale_le_iff k _ _ hk).2 hd\n\
                 {ind}  simp only [hd, hd', ite_true]\n\
                 {ind}  {mul_simp}\n\
                 {ind}· have hd' : ¬ (k * st.x{a} <= k * st.x{b}) := mt (scale_le_iff k _ _ hk).1 hd\n\
                 {ind}  simp only [hd, hd', ite_false]\n\
                 {ind}  {mul_simp}"
            );
        } else {
            let _ = writeln!(s, "{ind}{mul_simp}");
        }
        return;
    }
    let g = guards[idx];
    let _ = writeln!(
        s,
        "{ind}by_cases hg{idx} : st.x{g} > 0\n\
         {ind}· have hg{idx}' : k * st.x{g} > 0 := (scale_pos_iff k _ hk).2 hg{idx}\n\
         {ind}  simp only [hg{idx}, hg{idx}', ite_true]"
    );
    emit_scale_op_cases(s, guards, delta, has_mult_ge2, idx + 1, ind_n + 2);
    let _ = writeln!(
        s,
        "{ind}· have hg{idx}' : ¬ (k * st.x{g} > 0) := mt (scale_pos_iff k _ hk).1 hg{idx}\n\
         {ind}  simp only [hg{idx}, hg{idx}', ite_false]"
    );
}

impl LeanCtx<'_> {
    pub(super) fn emit_periodic_orbit(&self, s: &mut String, po: &PeriodicOrbitCert) {
        let (pfx, per, sv) = (po.prefix_steps, po.period, self.sv);
        let (anchor_ref, anchor_st, defs_emitted) = if pfx == 0 {
            let _ = writeln!(s, "def orbitPeriod : Nat := {per}\n");
            ("initState", self.initial.to_vec(), false)
        } else {
            let anchor = self.step_seq(self.initial, pfx).pop().unwrap();
            let flds: Vec<String> = (0..self.width)
                .map(|v| format!("x{v} := {}", anchor[v].to_decimal_string()))
                .collect();
            let _ = writeln!(
                s,
                "def prefixSteps : Nat := {pfx}\ndef orbitPeriod : Nat := {per}\ndef anchorState : State := {{ {} }}\n",
                flds.join(", ")
            );
            let _ = emit_chunked_prefix_and_pos(
                s,
                self.ops,
                self.width,
                sv,
                self.initial,
                pfx,
                "initState",
                "prefixSteps",
                "anchorState",
                "pfx",
                "anchor_eq",
                "prefix_pos",
                true,
            );
            ("anchorState", anchor, true)
        };
        let _ = emit_chunked_prefix_and_pos(
            s,
            self.ops,
            self.width,
            sv,
            &anchor_st,
            per,
            anchor_ref,
            "orbitPeriod",
            anchor_ref,
            "cyc",
            "anchor_cycle",
            "cycle_pos",
            !defs_emitted,
        );
        let _ = writeln!(s, "theorem anchor_iter (q : Nat) : runSteps (orbitPeriod * q) {anchor_ref} = {anchor_ref} := by\n  induction q with\n  | zero =>\n    rw [Nat.mul_zero]; rfl\n  | succ m ih =>\n    rw [Nat.mul_succ, Nat.add_comm, runSteps_add, anchor_cycle]\n    exact ih\n");
        let _ = writeln!(s, "theorem tail_pos (d : Nat) : (runSteps d {anchor_ref}).x{sv} > 0 := by\n  have hpos : 0 < orbitPeriod := by unfold orbitPeriod; omega\n  have hdiv : d = orbitPeriod * (d / orbitPeriod) + d % orbitPeriod := (Nat.div_add_mod d orbitPeriod).symm\n  rw [hdiv, runSteps_add, anchor_iter]\n  exact cycle_pos (d % orbitPeriod) (Nat.mod_lt d hpos)\n");
        if pfx == 0 {
            let _ = writeln!(
                s,
                "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  tail_pos t"
            );
        } else {
            let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n    rw [ht, runSteps_add, anchor_eq]\n    exact tail_pos (t - prefixSteps)");
        }
    }

    pub(super) fn emit_homogeneous_scaling(&self, s: &mut String, hs: &HomogeneousScalingCert) {
        let (pfx, per, sc, sv) = (hs.prefix_steps, hs.period, hs.scale, self.sv);
        let sc_fields: Vec<String> = (0..self.width)
            .map(|v| format!("x{v} := k * st.x{v}"))
            .collect();
        let _ = writeln!(
            s,
            "def scaleState (k : Nat) (st : State) : State :=\n  {{ {} }}\n\n\
             theorem scale_pos_iff (k a : Nat) (hk : 0 < k) : k * a > 0 ↔ a > 0 := by\n  \
               constructor\n  \
               · intro h\n    cases a with\n    | zero => simp at h\n    | succ _ => exact Nat.succ_pos _\n  \
               · intro h\n    exact Nat.mul_pos hk h\n\n\
             theorem scale_le_iff (k a b : Nat) (hk : 0 < k) : k * a <= k * b ↔ a <= b := by\n  \
               constructor\n  \
               · intro h\n    exact Nat.le_of_mul_le_mul_left h hk\n  \
               · intro h\n    exact Nat.mul_le_mul_left k h\n\n\
             theorem scaleState_one (st : State) : scaleState 1 st = st := by\n  \
               cases st; simp only [scaleState, Nat.one_mul]\n\n\
             theorem scaleState_scaleState (a b : Nat) (st : State) :\n    \
               scaleState a (scaleState b st) = scaleState (a * b) st := by\n  \
               simp only [scaleState, Nat.mul_assoc]\n",
            sc_fields.join(", ")
        );

        for (i, op) in self.ops.iter().enumerate() {
            let guards = dedup_guards(op);
            let delta = (op.nsrc == 2 && op.sources[0] != op.sources[1])
                .then_some((op.sources[0] as usize, op.sources[1] as usize));
            let hk_name = if guards.is_empty() && delta.is_none() {
                "_hk"
            } else {
                "hk"
            };
            let _ = writeln!(
                s,
                "theorem stepOp{i}_scale (k : Nat) ({hk_name} : 0 < k) (st : State) :\n    \
                   stepOp{i} (scaleState k st) = scaleState k (stepOp{i} st) := by\n  \
                   unfold stepOp{i}\n  simp only [scaleState]"
            );
            let has_mult_ge2 = super::common::target_mults(op, self.width)
                .into_iter()
                .any(|m| m >= 2);
            emit_scale_op_cases(s, &guards, delta, has_mult_ge2, 0, 2);
            let _ = writeln!(s);
        }

        if self.ops.is_empty() {
            let _ = writeln!(
                s,
                "theorem stepPass_scale (k : Nat) (_hk : 0 < k) (st : State) :\n    \
                   stepPass (scaleState k st) = scaleState k (stepPass st) := rfl\n"
            );
        } else {
            let rws: Vec<String> = (0..self.ops.len())
                .map(|i| format!("stepOp{i}_scale k hk"))
                .collect();
            let _ = writeln!(
                s,
                "theorem stepPass_scale (k : Nat) (hk : 0 < k) (st : State) :\n    \
                   stepPass (scaleState k st) = scaleState k (stepPass st) := by\n  \
                   unfold stepPass\n  simp only [{}]\n",
                rws.join(", ")
            );
        }

        let _ = writeln!(
            s,
            "theorem runSteps_scale (n k : Nat) (hk : 0 < k) (st : State) :\n    \
               runSteps n (scaleState k st) = scaleState k (runSteps n st) := by\n  \
               induction n generalizing st with\n  | zero => rfl\n  | succ m ih =>\n    \
                 simp only [runSteps]\n    rw [stepPass_scale k hk st, ih (stepPass st)]\n"
        );

        let (anchor_ref, defs_emitted) = if pfx == 0 {
            let _ = writeln!(
                s,
                "def scalePeriod : Nat := {per}\ndef scaleFactor : Nat := {sc}\n"
            );
            ("initState", false)
        } else {
            let anchor = self.step_seq(self.initial, pfx).pop().unwrap();
            let flds: Vec<String> = (0..self.width)
                .map(|v| format!("x{v} := {}", anchor[v].to_decimal_string()))
                .collect();
            let _ = writeln!(
                s,
                "def prefixSteps : Nat := {pfx}\ndef scalePeriod : Nat := {per}\ndef scaleFactor : Nat := {sc}\ndef anchorState : State := {{ {} }}\n",
                flds.join(", ")
            );
            let _ = emit_chunked_prefix_and_pos(
                s,
                self.ops,
                self.width,
                sv,
                self.initial,
                pfx,
                "initState",
                "prefixSteps",
                "anchorState",
                "pfx",
                "anchor_eq",
                "prefix_pos",
                true,
            );
            ("anchorState", true)
        };
        if !defs_emitted {
            let _ = emit_chunked_prefix_and_pos(
                s,
                self.ops,
                self.width,
                sv,
                self.initial,
                0,
                "initState",
                "0",
                "initState",
                "z",
                "z_eq",
                "z_pos",
                true,
            );
        }
        let _ = writeln!(
            s,
            "theorem cyc_chk : checkRunAndPos scalePeriod {anchor_ref} (scaleState scaleFactor {anchor_ref}) = true := by\n  decide\n\n\
             theorem anchor_scale : runSteps scalePeriod {anchor_ref} = scaleState scaleFactor {anchor_ref} :=\n  \
               checkRunAndPos_eq scalePeriod {anchor_ref} (scaleState scaleFactor {anchor_ref}) cyc_chk\n\n\
             theorem anchor_iter (q : Nat) : runSteps (scalePeriod * q) {anchor_ref} = scaleState (scaleFactor ^ q) {anchor_ref} := by\n  \
               induction q with\n  | zero =>\n    rw [Nat.mul_zero, Nat.pow_zero, scaleState_one]; rfl\n  \
               | succ m ih =>\n    \
                 have hsf : 0 < scaleFactor := by unfold scaleFactor; omega\n    \
                 rw [Nat.mul_succ, Nat.add_comm, runSteps_add, anchor_scale, runSteps_scale _ _ hsf, ih, scaleState_scaleState, Nat.pow_succ, Nat.mul_comm]\n\n\
             theorem cycle_pos (r : Nat) (hr : r < scalePeriod) : (runSteps r {anchor_ref}).x{sv} > 0 :=\n  \
               checkRunAndPos_pos scalePeriod {anchor_ref} (scaleState scaleFactor {anchor_ref}) cyc_chk r hr\n\n\
             theorem tail_pos (d : Nat) : (runSteps d {anchor_ref}).x{sv} > 0 := by\n  \
               have hpos : 0 < scalePeriod := by unfold scalePeriod; omega\n  \
               have hdiv : d = scalePeriod * (d / scalePeriod) + d % scalePeriod := (Nat.div_add_mod d scalePeriod).symm\n  \
               rw [hdiv, runSteps_add, anchor_iter]\n  \
               have hpow : 0 < scaleFactor ^ (d / scalePeriod) := Nat.pow_pos (by unfold scaleFactor; omega)\n  \
               rw [runSteps_scale (d % scalePeriod) (scaleFactor ^ (d / scalePeriod)) hpow {anchor_ref}]\n  \
               simp only [scaleState]\n  \
               exact Nat.mul_pos hpow (cycle_pos (d % scalePeriod) (Nat.mod_lt d hpos))\n"
        );
        if pfx == 0 {
            let _ = writeln!(
                s,
                "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  tail_pos t"
            );
        } else {
            let _ = writeln!(
                s,
                "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  \
                   by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  \
                   · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n    \
                     rw [ht, runSteps_add, anchor_eq]\n    exact tail_pos (t - prefixSteps)"
            );
        }
    }

    pub(super) fn emit_positive_regime(&self, s: &mut String, reg: &PositiveRegimeCert) {
        let (tr, per, core) = (
            reg.transient_steps as usize,
            reg.period as usize,
            &reg.core_vars,
        );
        let (k, comp) = (core.len(), self.analyze_component(core));
        let mut tracked = comp.ro_guards.clone();
        for &v in core.iter().chain(core::iter::once(&self.sv)) {
            if !tracked.contains(&v) {
                tracked.push(v);
            }
        }
        let _ = writeln!(s, "def transientSteps : Nat := {tr}\n");
        if tr > 0 {
            self.emit_prefix_pos(s, "transientSteps");
        }
        let id_sym: Vec<Vec<i64>> = (0..k)
            .map(|i| {
                let mut v = vec![0i64; k];
                v[i] = 1;
                v
            })
            .collect();
        let (br1, l1_c, _) = self.trace_cone_pass(
            &comp,
            core,
            reg.zero_mask,
            reg.pos_mask,
            &reg.ineqs,
            &id_sym,
        );
        let mut cl = self.cone_clauses(
            "st",
            core,
            &comp.ro_guards,
            reg.zero_mask,
            reg.pos_mask,
            &reg.ineqs,
        );
        if !core.contains(&self.sv) {
            cl.push(format!("st.x{} > 0", self.sv));
        }
        let _ = writeln!(s, "def regimeInv (st : State) : Prop :=\n  {}\n\ntheorem regime_init : regimeInv (runSteps transientSteps initState) := by\n  unfold regimeInv\n  decide\n", if cl.is_empty() { "True".into() } else { cl.join(" ∧ ") });
        if per == 1 {
            let _ = writeln!(s, "theorem regimeInv_stepPass (st : State) (h : regimeInv st) : regimeInv (stepPass st) := by\n  simp only [regimeInv] at h\n  unfold stepPass");
            let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
            let _ = writeln!(s, "  simp only [regimeInv]\n  {}\n", and_omega(cl.len()));
            emit_runsteps_ind(s, "regimeInv", "regimeInv");
            let _ = writeln!(s, "theorem regimeInv_implies_pos (st : State) (h : regimeInv st) : st.x{} > 0 := by\n  simp only [regimeInv] at h; omega\n", self.sv);
            self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact regimeInv_implies_pos _ (regimeInv_runSteps t initState regime_init)", "exact regimeInv_implies_pos _ (regimeInv_runSteps (t - transientSteps) (runSteps transientSteps initState) regime_init)");
        } else {
            let (br2, _, _) =
                self.trace_cone_pass(&comp, core, reg.zero_mask, reg.pos_mask, &reg.ineqs, &l1_c);
            let _ = writeln!(s, "theorem regimeInv_step2 (st : State) (h : regimeInv st) : regimeInv (runSteps 2 st) := by\n  simp only [regimeInv] at h\n  change regimeInv (stepPass (stepPass st))\n  unfold stepPass");
            let mid = self.emit_linear_chain(s, &tracked, &br1, "st", "p1_");
            let _ = self.emit_linear_chain(s, &tracked, &br2, &mid, "p2_");
            let _ = writeln!(s, "  simp only [regimeInv]\n  {}\n", and_omega(cl.len()));
            emit_period_iter(s, "regimeInv_iter2", "regimeInv", "2", "regimeInv_step2");
            let _ = writeln!(s, "theorem regimeInv_odd_pos (st : State) (h : regimeInv st) : (stepPass st).x{} > 0 := by\n  simp only [regimeInv] at h\n  unfold stepPass", self.sv);
            let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
            let _ = writeln!(s, "  omega\n\ntheorem regimeInv_tail_pos (d : Nat) (st : State) (h : regimeInv st) : (runSteps d st).x{} > 0 := by\n  have hdiv : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm\n  rw [hdiv, runSteps_add]\n  have he := regimeInv_iter2 (d / 2) st h\n  have hm : d % 2 < 2 := Nat.mod_lt d (by omega)\n  revert hm; generalize d % 2 = rem; intro hm\n  match rem, hm with\n  | 0, _ => simp only [runSteps, regimeInv] at *; omega\n  | 1, _ => exact regimeInv_odd_pos _ he\n  | _ + 2, hm => omega\n", self.sv);
            self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact regimeInv_tail_pos t initState regime_init", "exact regimeInv_tail_pos (t - transientSteps) (runSteps transientSteps initState) regime_init");
        }
    }

    fn emit_pass_mod_branch(
        &self,
        s: &mut String,
        idx: usize,
        gp: usize,
        exprs: &[Vec<i64>],
        nb: usize,
        ind_n: usize,
    ) {
        let ind = " ".repeat(ind_n);
        if idx == self.ops.len() {
            let _ = writeln!(
                s,
                "{ind}simp only [passModInv, modM, modR]\n{ind}{}",
                and_omega(nb)
            );
            return;
        }
        let (op, all_v, guards) = (
            &self.ops[idx],
            (0..self.width).collect::<Vec<_>>(),
            dedup_guards(&self.ops[idx]),
        );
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
        let finish = |s: &mut String, pad: &str, br: OpBranch, nx: &[Vec<i64>], ni: usize| {
            let eqs = op_branch_eq_prop(op, self.width, &prev, &next, &all_v, br);
            let _ = writeln!(s, "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}", and_tac(all_v.len(), "rfl", "rfl"));
            self.emit_pass_mod_branch(s, idx + 1, 0, nx, nb, ni);
        };
        if gp < guards.len() {
            let g = guards[gp];
            let g_zero = exprs[g].iter().all(|&c| c == 0);
            let g_pos = exprs[g][self.sv] > 0 && exprs[g].iter().all(|&c| c >= 0);
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            if g_zero {
                let _ = writeln!(s, "{ind}  omega");
            } else {
                self.emit_pass_mod_branch(s, idx, gp + 1, exprs, nb, ind_n + 2);
            }
            let _ = writeln!(s, "{ind}·");
            if g_pos {
                let _ = writeln!(s, "{ind}  omega");
            } else {
                finish(
                    s,
                    &format!("{ind}  "),
                    OpBranch::Unchanged,
                    exprs,
                    ind_n + 2,
                );
            }
            return;
        }
        let apply_t = |amt: &[i64], nx: &mut [Vec<i64>]| {
            for &t in op.target_slice() {
                for (d, &a) in nx[t as usize].iter_mut().zip(amt) {
                    *d = d.saturating_add(a);
                }
            }
        };
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s0 = op.sources[0] as usize;
            let mut nx = exprs.to_vec();
            let amt = core::mem::replace(&mut nx[s0], vec![0i64; self.width]);
            apply_t(&amt, &mut nx);
            finish(s, &ind, OpBranch::FireOne(s0), &nx, ind_n);
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let _ = writeln!(s, "{ind}split at h{idx}");
            for (sm, bg) in [(a, b), (b, a)] {
                let mut nx = exprs.to_vec();
                let amt = core::mem::replace(&mut nx[sm], vec![0i64; self.width]);
                for (d, &v) in nx[bg].iter_mut().zip(&amt) {
                    *d = d.saturating_sub(v);
                }
                apply_t(&amt, &mut nx);
                let _ = writeln!(s, "{ind}·");
                finish(
                    s,
                    &format!("{ind}  "),
                    OpBranch::FireDelta(sm, bg),
                    &nx,
                    ind_n + 2,
                );
            }
        }
    }

    pub(super) fn emit_pass_modular(
        &self,
        s: &mut String,
        modulus: u64,
        residue: u64,
        support_zero_mask: u64,
    ) {
        let zeros: Vec<usize> = (0..self.width)
            .filter(|&v| ((support_zero_mask >> v) & 1) != 0)
            .collect();
        let mut cl = vec![format!("st.x{} % modM = modR", self.sv)];
        cl.extend(zeros.iter().map(|&v| format!("st.x{v} = 0")));
        let _ = writeln!(s, "def modM : Nat := {modulus}\ndef modR : Nat := {residue}\n\ndef passModInv (st : State) : Prop :=\n  {}\n\ntheorem init_passMod : passModInv initState := by\n  simp only [passModInv, initState, modM, modR]\n  {}\n\ntheorem passModInv_stepPass (st : State) (h : passModInv st) : passModInv (stepPass st) := by\n  simp only [passModInv, modM, modR] at h\n  unfold stepPass", cl.join(" ∧ "), and_omega(cl.len()));
        for i in 0..self.ops.len() {
            let _ = writeln!(
                s,
                "  generalize h{i} : stepOp{i} {} = s{}",
                if i == 0 { "st".into() } else { format!("s{i}") },
                i + 1
            );
        }
        let init_e: Vec<Vec<i64>> = (0..self.width)
            .map(|v| {
                let mut r = vec![0i64; self.width];
                if ((support_zero_mask >> v) & 1) == 0 {
                    r[v] = 1;
                }
                r
            })
            .collect();
        self.emit_pass_mod_branch(s, 0, 0, &init_e, cl.len(), 2);
        let _ = writeln!(s);
        emit_runsteps_ind(s, "passModInv", "passModInv");
        let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 := by\n  have hm := passModInv_runSteps t initState init_passMod\n  simp only [passModInv, modM, modR] at hm\n  omega", self.sv);
    }
}
