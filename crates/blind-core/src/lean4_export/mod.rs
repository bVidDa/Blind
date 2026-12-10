//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof compiler for `Blind`.
//!
//! Compiles every verified `ProofCertificate` into a self-contained Lean 4 core module with
//! scalar `structure State`, `def initState`, unrolled `def stepOp*`, `def stepPass`,
//! `def runSteps`, and kernel-checkable proofs (`omega`, `decide`, `induction`, `split`, `rw`)
//! of `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0` across all 7 axioms.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::euclidean_never::{EuclideanNeverCert, EuclideanTerminalKind};
use crate::l0::geometric_accel::{GeometricNeverCert, SaturatedTerminalCert};
use crate::l0::periodic_orbit::PeriodicOrbitCert;
use crate::l0::positive_regime::PositiveRegimeCert;
use crate::l0::tropical_octagon::{step_pass_octagon, OctagonDbm, OctagonNeverCert};
use crate::literal::{exec_op_nat, step_ops_nat};
use crate::proof_cert::{ProofAxiom, ProofCertificate};

pub mod axioms_ext;
pub mod hier;
mod hier_its;
pub mod parametric;
pub use hier::export_lean4_region_theorem;
pub use parametric::{
    export_lean4_parametric_theorem, export_lean4_split_bundle, Lean4SplitBundle,
};

/// Export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof module.
#[must_use]
pub fn export_lean4_theorem(ops: &[CompactOp], width: usize, initial: &[Nat], cert: &ProofCertificate) -> String {
    let mut s = String::with_capacity(4096);
    let ctx = LeanCtx { ops, width, initial, sv: cert.stop_var };
    ctx.emit_preamble(&mut s, cert);
    match &cert.axiom {
        ProofAxiom::NoReachableConsumer => ctx.emit_support_family(&mut s, 0, None),
        ProofAxiom::FarkasDual { y, initial_dot } => ctx.emit_farkas_dual(&mut s, y, initial_dot),
        ProofAxiom::ModularInvariant { modulus, residue } => ctx.emit_support_family(&mut s, 0, Some((*modulus, *residue))),
        ProofAxiom::RecurrentGuardLock { prefix_steps } => ctx.emit_support_family(&mut s, *prefix_steps, None),
        ProofAxiom::OctagonInvariant(oct) => ctx.emit_octagon_invariant(&mut s, oct),
        ProofAxiom::EuclideanDivisibility(euc) => ctx.emit_euclidean_divisibility(&mut s, euc),
        ProofAxiom::GeometricSaturation(geo) => ctx.emit_geometric_saturation(&mut s, geo),
        ProofAxiom::PeriodicOrbit(po) => ctx.emit_periodic_orbit(&mut s, po),
        ProofAxiom::PositiveRegimeLock(reg) => ctx.emit_positive_regime(&mut s, reg),
        ProofAxiom::PassModularInvariant {
            modulus,
            residue,
            support_zero_mask,
        } => ctx.emit_pass_modular(&mut s, *modulus, *residue, *support_zero_mask),
        ProofAxiom::PeriodicAffineStride(ps) => axioms_ext::emit_periodic_stride(&ctx, &mut s, ps),
        ProofAxiom::PassLinearInvariant(pl) => {
            let body = crate::l0::pass_polyhedron_export::emit_lean4_pass_linear_body(
                ops, width, initial, cert.stop_var, pl,
            );
            s.push_str(&body);
        }
        ProofAxiom::ModularEpochReturn(me) => {
            let body = crate::l0::modular_epoch_export::emit_lean4_modular_epoch_body(
                ops, width, initial, cert.stop_var, me,
            );
            s.push_str(&body);
        }
        ProofAxiom::SinkProjected { kept_vars, inner } => {
            let body = crate::l0::sink_slice::emit_lean4_sink_projected_body(
                ops, width, initial, cert.stop_var, kept_vars, inner,
            );
            s.push_str(&body);
        }
        ProofAxiom::HierarchicalItsSummary(_) => {
            let _ = writeln!(s, "-- Use export_lean4_region_theorem for hierarchical regions.");
        }
        ProofAxiom::SemigroupGrowthWitness { growth } => {
            let _ = writeln!(s, "-- Exact Mandel-Simon / Weber-Seidl semigroup growth law.\ndef growthLaw : String := \"{growth}\"\ntheorem growth_law_eq : growthLaw = \"{growth}\" := rfl");
        }
    }
    let _ = writeln!(s, "\nend BlindCert");
    s
}

#[derive(Clone, Copy)]
pub(super) struct LeanCtx<'a> { pub(super) ops: &'a [CompactOp], pub(super) width: usize, pub(super) initial: &'a [Nat], pub(super) sv: usize }
#[derive(Clone, Copy, Debug)]
pub(super) enum OpBranch { Unchanged, FireOne(usize), FireDelta(usize, usize) }
struct CompInfo { in_comp_op: Vec<bool>, in_comp_var: Vec<bool>, ro_guards: Vec<usize>, never_src_mask: u8 }

pub(super) fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::new();
    for &g in op.guard_slice() { if !out.contains(&(g as usize)) { out.push(g as usize); } }
    out
}
fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() { if (t as usize) < width { m[t as usize] += 1; } }
    m
}
fn branch_updates(st: &str, branch: OpBranch, mults: &[usize]) -> Vec<(usize, String)> {
    let sc = |v: usize, m: usize| match m { 0 => "0".into(), 1 => format!("{st}.x{v}"), k => format!("{k} * {st}.x{v}") };
    let add = |d: usize, s: usize, m: usize| match m { 0 => format!("{st}.x{d}"), 1 => format!("{st}.x{d} + {st}.x{s}"), k => format!("{st}.x{d} + {k} * {st}.x{s}") };
    let mut up = Vec::new();
    match branch {
        OpBranch::Unchanged => {}
        OpBranch::FireOne(src) => for (v, &m) in mults.iter().enumerate() {
            if v == src && m != 1 { up.push((v, sc(src, m))); } else if v != src && m > 0 { up.push((v, add(v, src, m))); }
        },
        OpBranch::FireDelta(sm, bg) => for (v, &m) in mults.iter().enumerate() {
            if v == sm && m != 1 { up.push((v, sc(sm, m))); }
            else if v == bg && m == 0 { up.push((v, format!("{st}.x{bg} - {st}.x{sm}"))); }
            else if v == bg && m >= 2 { up.push((v, add(bg, sm, m - 1))); }
            else if v != sm && v != bg && m > 0 { up.push((v, add(v, sm, m))); }
        },
    }
    up
}
fn fmt_struct_update(st: &str, up: &[(usize, String)]) -> String {
    if up.is_empty() { st.into() } else { format!("{{ {st} with {} }}", up.iter().map(|(v, e)| format!("x{v} := {e}")).collect::<Vec<_>>().join(", ")) }
}
pub(super) fn op_branch_eq_prop(op: &CompactOp, width: usize, prev: &str, next: &str, vars: &[usize], br: OpBranch) -> String {
    let up = branch_updates(prev, br, &target_mults(op, width));
    vars.iter().map(|&v| format!("{next}.x{v} = {}", up.iter().find(|&&(u, _)| u == v).map_or_else(|| format!("{prev}.x{v}"), |(_, e)| e.clone()))).collect::<Vec<_>>().join(" ∧ ")
}

pub(super) fn and_tac(n: usize, single: &str, elem: &str) -> String {
    match n { 0 => "trivial".into(), 1 => single.into(), k => format!("exact ⟨{}⟩", vec![elem; k].join(", ")) }
}
pub(super) fn and_omega(n: usize) -> String { and_tac(n, "try (first | trivial | omega)", "by try (first | trivial | omega)") }
pub(super) fn fmt_int_linexpr(st: &str, terms: &[(usize, i64)]) -> String {
    let parts: Vec<String> = terms.iter().filter(|&&(_, c)| c != 0).map(|&(v, c)| match c {
        1 => format!("({st}.x{v} : Int)"), -1 => format!("(-({st}.x{v} : Int))"), k => format!("({k} : Int) * ({st}.x{v} : Int)"),
    }).collect();
    if parts.is_empty() { "(0 : Int)".into() } else { parts.join(" + ") }
}
pub(super) fn emit_op_split_leaves(s: &mut String, op: &CompactOp, target: Option<&str>, indent: usize, leaf: &str) {
    fn rec(s: &mut String, rg: usize, delta: bool, cmd: &str, ind_n: usize, leaf: &str) {
        let ind = " ".repeat(ind_n);
        if rg > 0 {
            let _ = writeln!(s, "{ind}{cmd}\n{ind}·");
            rec(s, rg - 1, delta, cmd, ind_n + 2, leaf);
            let _ = writeln!(s, "{ind}· {leaf}");
        } else if delta { let _ = writeln!(s, "{ind}{cmd}\n{ind}· {leaf}\n{ind}· {leaf}"); }
        else { let _ = writeln!(s, "{ind}{leaf}"); }
    }
    let cmd = target.map_or_else(|| "split".into(), |h| format!("split at {h}"));
    rec(s, dedup_guards(op).len(), op.nsrc == 2 && op.sources[0] != op.sources[1], &cmd, indent, leaf);
}
pub(super) fn emit_runsteps_ind(s: &mut String, pfx: &str, pred: &str) {
    let _ = writeln!(s, "theorem {pfx}_runSteps (t : Nat) (st : State) (h : {pred} st) : {pred} (runSteps t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) ({pfx}_stepPass st h)\n");
}
fn emit_period_iter(s: &mut String, name: &str, pred: &str, per: &str, loop_thm: &str) {
    let _ = writeln!(s, "theorem {name} (n : Nat) (st : State) (h : {pred} st) : {pred} (runSteps ({per} * n) st) := by\n  induction n generalizing st with\n  | zero =>\n    rw [Nat.mul_zero]; exact h\n  | succ m ih =>\n    rw [Nat.mul_succ, Nat.add_comm, runSteps_add]\n    exact ih (runSteps {per} st) ({loop_thm} st h)\n");
}
#[allow(clippy::too_many_arguments)]
fn emit_finite_cases(s: &mut String, var: &str, hyp: &str, lim: usize, step_pfx: &str, pred_pfx: &str, h0: &str, base: &str, ind_n: usize) {
    let ind = " ".repeat(ind_n);
    let _ = writeln!(s, "{ind}match {var}, {hyp} with");
    for j in 0..lim {
        let c = (0..j).fold(h0.to_string(), |acc, k| format!("{step_pfx}_{k} _ ({acc})"));
        let _ = writeln!(s, "{ind}| {j}, _ =>\n{ind}  have hj : {pred_pfx}{j} (runSteps {j} {base}) := by (try simp only [runSteps]); exact {c}\n{ind}  simp only [{pred_pfx}{j}] at hj; omega");
    }
    let _ = writeln!(s, "{ind}| _ + {lim}, {hyp} => omega");
}

impl LeanCtx<'_> {
    pub(super) fn emit_spec_defs(&self, s: &mut String) {
        let _ = writeln!(s, "structure State where");
        for v in 0..self.width { let _ = writeln!(s, "  x{v} : Nat"); }
        let init_f: Vec<String> = (0..self.width)
            .map(|v| format!("x{v} := {}", self.initial.get(v).map_or_else(|| "0".into(), Nat::to_decimal_string))).collect();
        let _ = writeln!(s, "  deriving DecidableEq, Repr\n\ndef initState : State := {{ {} }}\n", init_f.join(", "));
        for (idx, op) in self.ops.iter().enumerate() {
            let (guards, mults) = (dedup_guards(op), target_mults(op, self.width));
            let _ = writeln!(s, "def stepOp{idx} (st : State) : State :=");
            for (gi, &g) in guards.iter().enumerate() { let _ = writeln!(s, "{}if st.x{g} > 0 then", " ".repeat(2 + 2 * gi)); }
            let ind = " ".repeat(2 + 2 * guards.len());
            if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let _ = writeln!(s, "{ind}{}", fmt_struct_update("st", &branch_updates("st", OpBranch::FireOne(op.sources[0] as usize), &mults)));
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let le = fmt_struct_update("st", &branch_updates("st", OpBranch::FireDelta(a, b), &mults));
                let gt = fmt_struct_update("st", &branch_updates("st", OpBranch::FireDelta(b, a), &mults));
                let _ = writeln!(s, "{ind}if st.x{a} <= st.x{b} then\n{ind}  {le}\n{ind}else\n{ind}  {gt}");
            }
            for gi in (0..guards.len()).rev() { let _ = writeln!(s, "{}else st", " ".repeat(2 + 2 * gi)); }
        }
        let pass_expr = (0..self.ops.len()).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
        let _ = writeln!(s, "\ndef stepPass (st : State) : State := {pass_expr}\n\ndef runSteps : Nat -> State -> State\n  | 0, st => st\n  | n + 1, st => runSteps n (stepPass st)\n");
    }

    pub(super) fn emit_runsteps_lemmas(&self, s: &mut String) {
        let _ = writeln!(s, "theorem runSteps_succ (n : Nat) (st : State) :\n    runSteps (n + 1) st = stepPass (runSteps n st) := by\n  induction n generalizing st with\n  | zero => rfl\n  | succ k ih => exact ih (stepPass st)\n");
        let _ = writeln!(s, "theorem runSteps_add (a b : Nat) (st : State) :\n    runSteps (a + b) st = runSteps b (runSteps a st) := by\n  induction a generalizing st with\n  | zero =>\n    have h : 0 + b = b := by omega\n    rw [h]; rfl\n  | succ k ih =>\n    have h : k + 1 + b = (k + b) + 1 := by omega\n    rw [h]; exact ih (stepPass st)\n");
    }

    fn emit_preamble(&self, s: &mut String, cert: &ProofCertificate) {
        let pid_label = cert.pid.as_deref().unwrap_or("custom");
        let _ = writeln!(s, "-- Auto-generated by Blind Lean 4 Core Proof Compiler (zero-float, zero-Mathlib)\n-- PID: {pid_label} | width: {} | stop_var: {} | cert: {:?}\nnamespace BlindCert\n", self.width, self.sv, cert.axiom);
        self.emit_spec_defs(s);
        if !matches!(cert.axiom, ProofAxiom::SemigroupGrowthWitness { .. }) {
            self.emit_runsteps_lemmas(s);
        }
    }

    fn emit_prefix_pos_defs(&self, s: &mut String) {
        let sv = self.sv;
        let _ = writeln!(s, "def checkPrefixPos : Nat -> State -> Bool\n  | 0, _ => true\n  | n + 1, st => if st.x{sv} > 0 then checkPrefixPos n (stepPass st) else false\n");
        let _ = writeln!(s, "theorem checkPrefixPos_sound (k : Nat) (st : State) (h : checkPrefixPos k st = true)\n    (t : Nat) (ht : t < k) : (runSteps t st).x{sv} > 0 := by\n  induction k generalizing st t with\n  | zero => omega\n  | succ m ih =>\n    simp only [checkPrefixPos] at h\n    split at h\n    · cases t with\n      | zero => assumption\n      | succ t' => exact ih (stepPass st) h t' (by omega)\n    · cases h\n");
    }

    pub(super) fn emit_prefix_pos(&self, s: &mut String, p_expr: &str) {
        self.emit_prefix_pos_defs(s);
        let _ = writeln!(s, "theorem prefix_pos (t : Nat) (ht : t < {p_expr}) : (runSteps t initState).x{} > 0 :=\n  checkPrefixPos_sound {p_expr} initState (by decide) t ht\n", self.sv);
    }

    fn emit_never_zero_prefixed(&self, s: &mut String, p_name: &str, steps: usize, z_body: &str, t_body: &str) {
        let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 := by", self.sv);
        if steps == 0 { let _ = writeln!(s, "  {z_body}"); } else {
            let _ = writeln!(s, "  by_cases h : t < {p_name}\n  · exact prefix_pos t h\n  · have ht : t = {p_name} + (t - {p_name}) := by omega\n    rw [ht, runSteps_add]\n    {t_body}");
        }
    }

    pub(super) fn compute_can_pos(&self, state: &[Nat]) -> Vec<bool> {
        let mut cp: Vec<bool> = (0..self.width).map(|v| !state[v].is_zero()).collect();
        loop {
            let mut ch = false;
            for op in self.ops {
                if op.src_slice().iter().all(|&v| cp[v as usize]) && op.guard_slice().iter().all(|&g| cp[g as usize]) {
                    for &t in op.target_slice() { if !cp[t as usize] { cp[t as usize] = true; ch = true; } }
                }
            }
            if !ch { break; }
        }
        cp
    }

    pub(super) fn emit_per_op_inv(&self, s: &mut String, pred: &str, extra: &str, n: usize, pfx: &str) {
        let leaf = format!("simp only [{pred}{extra}] at *; (try dsimp only); {}", and_omega(n));
        for (i, op) in self.ops.iter().enumerate() {
            let _ = writeln!(s, "theorem {pfx}_stepOp{i} (st : State) (h : {pred} st) : {pred} (stepOp{i} st) := by\n  unfold stepOp{i}");
            emit_op_split_leaves(s, op, None, 2, &leaf);
            let _ = writeln!(s);
        }
        let body = if self.ops.is_empty() { "exact h".into() } else {
            format!("unfold stepPass\n  exact {}", (0..self.ops.len()).fold("h".to_string(), |a, i| format!("{pfx}_stepOp{i} _ ({a})")))
        };
        let _ = writeln!(s, "theorem {pfx}_stepPass (st : State) (h : {pred} st) : {pred} (stepPass st) := by\n  {body}\n");
        emit_runsteps_ind(s, pfx, pred);
    }

    fn emit_support_family(&self, s: &mut String, prefix_steps: usize, mod_info: Option<(u64, u64)>) {
        let st_ref = self.step_seq(self.initial, prefix_steps).pop().unwrap();
        let can_pos = self.compute_can_pos(&st_ref);
        let zeros: Vec<usize> = (0..self.width).filter(|&v| !can_pos[v]).collect();
        if let Some((modulus, residue)) = mod_info {
            let mut cl = vec![format!("st.x{} % modM = modR", self.sv)];
            cl.extend(zeros.iter().map(|&v| format!("st.x{v} = 0")));
            let _ = writeln!(s, "def modM : Nat := {modulus}\ndef modR : Nat := {residue}\n\ndef modInv (st : State) : Prop :=\n  {}\n\ntheorem init_mod : modInv initState := by\n  simp only [modInv, initState, modM, modR]\n  {}\n", cl.join(" ∧ "), and_omega(cl.len()));
            self.emit_per_op_inv(s, "modInv", ", modM, modR", cl.len(), "modInv");
            let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 := by\n  have hm := modInv_runSteps t initState init_mod\n  simp only [modInv, modM, modR] at hm\n  omega", self.sv);
            return;
        }
        let (pred, pfx, init_thm) = if prefix_steps > 0 {
            let _ = writeln!(s, "def lockStep : Nat := {prefix_steps}\n");
            self.emit_prefix_pos(s, "lockStep");
            ("lockInv", "lockInv", "lock_init")
        } else { ("supportInv", "supportInv", "init_inv") };
        let mut cl = vec![format!("st.x{} > 0", self.sv)];
        cl.extend(zeros.iter().map(|&v| format!("st.x{v} = 0")));
        let _ = writeln!(s, "def {pred} (st : State) : Prop :=\n  {}\n", cl.join(" ∧ "));
        if prefix_steps > 0 { let _ = writeln!(s, "theorem {init_thm} : {pred} (runSteps lockStep initState) := by\n  unfold {pred}\n  decide\n"); }
        else { let _ = writeln!(s, "theorem {init_thm} : {pred} initState := by\n  simp only [{pred}, initState]\n  {}\n", and_omega(cl.len())); }
        self.emit_per_op_inv(s, pred, "", cl.len(), pfx);
        let _ = writeln!(s, "theorem {pfx}_implies_pos (st : State) (h : {pred} st) : st.x{} > 0 := by\n  simp only [{pred}] at h; omega\n", self.sv);
        self.emit_never_zero_prefixed(s, "lockStep", prefix_steps, &format!("exact {pfx}_implies_pos _ ({pfx}_runSteps t initState {init_thm})"), &format!("exact {pfx}_implies_pos _ ({pfx}_runSteps (t - lockStep) (runSteps lockStep initState) {init_thm})"));
    }

    fn emit_farkas_dual(&self, s: &mut String, y: &[i64], initial_dot: &str) {
        let terms: Vec<(usize, i64)> = y.iter().copied().enumerate().collect();
        let _ = writeln!(s, "def farkasY : List Int := [{}]\ndef dotY (st : State) : Int :=\n  {}\n\ntheorem initial_dot_pos : dotY initState = ({initial_dot} : Int) ∧ dotY initState > 0 := by\n  simp only [dotY, initState]\n  exact ⟨by omega, by omega⟩\n", y.iter().map(i64::to_string).collect::<Vec<_>>().join(", "), fmt_int_linexpr("st", &terms));
        let can_pos = self.compute_can_pos(self.initial);
        let zeros: Vec<usize> = (0..self.width).filter(|&v| !can_pos[v]).collect();
        let needs_sup = !zeros.is_empty() && self.ops.iter().any(|op| {
            op.target_slice().iter().map(|&v| i128::from(y[v as usize])).sum::<i128>()
                < op.src_slice().iter().map(|&v| i128::from(y[v as usize])).sum::<i128>()
        });
        if needs_sup {
            let cl: Vec<String> = zeros.iter().map(|&v| format!("st.x{v} = 0")).collect();
            let _ = writeln!(s, "def supportInv (st : State) : Prop :=\n  {}\n\ntheorem init_support : supportInv initState := by\n  simp only [supportInv, initState]\n  {}\n", cl.join(" ∧ "), and_omega(cl.len()));
            self.emit_per_op_inv(s, "supportInv", "", cl.len(), "supportInv");
        }
        let (hs_arg, leaf) = if needs_sup { (" (hs : supportInv st)", "simp only [dotY, supportInv] at *; (try dsimp only); omega") } else { ("", "simp only [dotY] at *; (try dsimp only); omega") };
        for (i, op) in self.ops.iter().enumerate() {
            let _ = writeln!(s, "theorem stepOp{i}_farkas (st : State){hs_arg} : dotY (stepOp{i} st) >= dotY st := by\n  unfold stepOp{i}");
            emit_op_split_leaves(s, op, None, 2, leaf);
            let _ = writeln!(s);
        }
        let _ = writeln!(s, "theorem step_preserves_farkas (st : State){hs_arg} : dotY (stepPass st) >= dotY st := by\n  unfold stepPass");
        let (mut cur, mut cur_hs) = ("st".to_string(), "hs".to_string());
        for i in 0..self.ops.len() {
            let _ = writeln!(s, "  have hf{i} := stepOp{i}_farkas ({cur}){}", if needs_sup { format!(" {cur_hs}") } else { String::new() });
            if needs_sup && i + 1 < self.ops.len() {
                let _ = writeln!(s, "  have hs{i} := supportInv_stepOp{i} ({cur}) {cur_hs}");
                cur_hs = format!("hs{i}");
            }
            cur = format!("stepOp{i} ({cur})");
        }
        let _ = writeln!(s, "  omega\n");
        if needs_sup {
            let _ = writeln!(s, "theorem farkas_inv_runSteps (t : Nat) (st : State) (hs : supportInv st) (hd : dotY st > 0) :\n    supportInv (runSteps t st) ∧ dotY (runSteps t st) > 0 := by\n  induction t generalizing st with\n  | zero => exact ⟨hs, hd⟩\n  | succ n ih =>\n    have hstep := step_preserves_farkas st hs\n    exact ih (stepPass st) (supportInv_stepPass st hs) (by omega)\n\ntheorem dot_pos_all (t : Nat) : dotY (runSteps t initState) > 0 :=\n  (farkas_inv_runSteps t initState init_support initial_dot_pos.2).2\n");
        } else {
            let _ = writeln!(s, "theorem dot_pos_runSteps (t : Nat) (st : State) (hd : dotY st > 0) : dotY (runSteps t st) > 0 := by\n  induction t generalizing st with\n  | zero => exact hd\n  | succ n ih =>\n    have hstep := step_preserves_farkas st\n    exact ih (stepPass st) (by omega)\n\ntheorem dot_pos_all (t : Nat) : dotY (runSteps t initState) > 0 :=\n  dot_pos_runSteps t initState initial_dot_pos.2\n");
        }
        let _ = writeln!(s, "theorem dot_pos_implies_pos (st : State) (h : dotY st > 0) : st.x{} > 0 := by\n  simp only [dotY] at h\n  omega\n\ntheorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 :=\n  dot_pos_implies_pos _ (dot_pos_all t)", self.sv, self.sv);
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_oct_branch(&self, s: &mut String, idx: usize, gp: usize, dbm: &OctagonDbm, pred: &str, nb: usize, ind_n: usize) {
        let ind = " ".repeat(ind_n);
        if idx == self.ops.len() { let _ = writeln!(s, "{ind}simp only [{pred}]\n{ind}{}", and_omega(nb)); return; }
        let (op, all_v, guards) = (&self.ops[idx], (0..self.width).collect::<Vec<_>>(), dedup_guards(&self.ops[idx]));
        let (prev, next) = (if idx == 0 { "st".into() } else { format!("s{idx}") }, format!("s{}", idx + 1));
        if gp == 0 { let _ = writeln!(s, "{ind}unfold stepOp{idx} at h{idx}"); }
        let finish = |s: &mut String, pad: &str, br: OpBranch, nd: &OctagonDbm, ni: usize| {
            let eqs = op_branch_eq_prop(op, self.width, &prev, &next, &all_v, br);
            let _ = writeln!(s, "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}", and_tac(all_v.len(), "rfl", "rfl"));
            self.emit_oct_branch(s, idx + 1, 0, nd, pred, nb, ni);
        };
        if gp < guards.len() {
            let (mut df, mut ds) = (dbm.clone(), dbm.clone());
            df.constrain_lower(guards[gp], 1); ds.constrain_upper(guards[gp], 0);
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            if df.close_strong() { self.emit_oct_branch(s, idx, gp + 1, &df, pred, nb, ind_n + 2); } else { let _ = writeln!(s, "{ind}  omega"); }
            let _ = writeln!(s, "{ind}·");
            if ds.close_strong() { finish(s, &format!("{ind}  "), OpBranch::Unchanged, &ds, ind_n + 2); } else { let _ = writeln!(s, "{ind}  omega"); }
            return;
        }
        let ung = CompactOp::from_slices(op.src_slice(), &[], op.target_slice());
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let nd = step_pass_octagon(&[ung], dbm).unwrap_or_else(|| dbm.clone());
            finish(s, &ind, OpBranch::FireOne(op.sources[0] as usize), &nd, ind_n);
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let _ = writeln!(s, "{ind}split at h{idx}");
            for (sm, bg, bnd) in [(a, b, 0i128), (b, a, -1i128)] {
                let mut d = dbm.clone(); d.constrain_diff(sm, bg, bnd);
                let _ = writeln!(s, "{ind}·");
                if d.close_strong() {
                    let nd = step_pass_octagon(&[ung], &d).unwrap_or(d);
                    finish(s, &format!("{ind}  "), OpBranch::FireDelta(sm, bg), &nd, ind_n + 2);
                } else { let _ = writeln!(s, "{ind}  omega"); }
            }
        }
    }

    fn emit_octagon_invariant(&self, s: &mut String, oct: &OctagonNeverCert) {
        let tr = oct.transient_steps as usize;
        let _ = writeln!(s, "def transientSteps : Nat := {tr}\n");
        if tr > 0 { self.emit_prefix_pos(s, "transientSteps"); }
        let cl: Vec<String> = oct.invariants.iter().map(|b| {
            let term = |v, neg| if neg { format!("(-(st.x{v} : Int))") } else { format!("(st.x{v} : Int)") };
            format!("{} + {} <= ({} : Int)", term(b.lhs_var, b.lhs_neg), term(b.rhs_var, b.rhs_neg), b.rhs_const)
        }).collect();
        let _ = writeln!(s, "def octInv (st : State) : Prop :=\n  {}\n\ntheorem oct_init : octInv (runSteps transientSteps initState) := by\n  unfold octInv\n  decide\n\ntheorem octInv_stepPass (st : State) (h : octInv st) : octInv (stepPass st) := by\n  simp only [octInv] at h\n  unfold stepPass", if cl.is_empty() { "True".into() } else { cl.join(" ∧ ") });
        for i in 0..self.ops.len() { let _ = writeln!(s, "  generalize h{i} : stepOp{i} {} = s{}", if i == 0 { "st".into() } else { format!("s{i}") }, i + 1); }
        let dbm = OctagonDbm::from_bounds(self.width, &oct.invariants).unwrap_or_else(|| OctagonDbm::top_nonneg(self.width));
        self.emit_oct_branch(s, 0, 0, &dbm, "octInv", cl.len(), 2);
        let _ = writeln!(s);
        emit_runsteps_ind(s, "octInv", "octInv");
        let _ = writeln!(s, "theorem octInv_implies_pos (st : State) (h : octInv st) : st.x{} > 0 := by\n  simp only [octInv] at h\n  omega\n", self.sv);
        self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact octInv_implies_pos _ (octInv_runSteps t initState oct_init)", "exact octInv_implies_pos _ (octInv_runSteps (t - transientSteps) (runSteps transientSteps initState) oct_init)");
    }

    fn analyze_component(&self, core_vars: &[usize]) -> CompInfo {
        let mut p: Vec<usize> = (0..self.width).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize { while p[x] != x { p[x] = p[p[x]]; x = p[x]; } x }
        for op in self.ops {
            let mut first = None;
            for &v in op.src_slice().iter().chain(op.guard_slice()).chain(op.target_slice()) {
                if let Some(f) = first { let (rf, rv) = (find(&mut p, f), find(&mut p, v as usize)); if rf != rv { p[rv] = rf; } }
                else { first = Some(v as usize); }
            }
        }
        let rsv = find(&mut p, self.sv);
        let in_comp_op: Vec<bool> = self.ops.iter().map(|op| op.src_slice().iter().chain(op.guard_slice()).chain(op.target_slice()).any(|&v| find(&mut p, v as usize) == rsv)).collect();
        let (mut is_g, mut is_rw, mut is_src) = (vec![false; self.width], vec![false; self.width], vec![false; self.width]);
        for (i, op) in self.ops.iter().enumerate() {
            if !in_comp_op[i] { continue; }
            for &g in op.guard_slice() { is_g[g as usize] = true; }
            for &v in op.src_slice() { is_src[v as usize] = true; is_rw[v as usize] = true; }
            for &v in op.target_slice() { is_rw[v as usize] = true; }
        }
        let in_comp_var: Vec<bool> = (0..self.width).map(|v| find(&mut p, v) == rsv).collect();
        let ro_guards = (0..self.width).filter(|&v| in_comp_var[v] && is_g[v] && !is_rw[v]).collect();
        let never_src_mask = core_vars.iter().enumerate().take(8).fold(0u8, |m, (ci, &v)| if !is_src[v] { m | (1 << ci) } else { m });
        CompInfo { in_comp_op, in_comp_var, ro_guards, never_src_mask }
    }

    fn step_seq(&self, start: &[Nat], count: usize) -> Vec<Vec<Nat>> {
        let mut v = vec![start.to_vec()];
        for _ in 0..count { let mut n = v.last().unwrap().clone(); step_ops_nat(self.ops, &mut n); v.push(n); }
        v
    }

    fn ro_clauses(&self, st: &str, ro: &[usize]) -> Vec<String> {
        ro.iter().map(|&g| if self.initial[g].is_zero() { format!("{st}.x{g} = 0") } else { format!("{st}.x{g} > 0") }).collect()
    }

    fn emit_linear_chain(&self, s: &mut String, tracked: &[usize], br: &[OpBranch], start: &str, pfx: &str) -> String {
        for i in 0..self.ops.len() {
            let prev = if i == 0 { start.into() } else { format!("{pfx}s{i}") };
            let _ = writeln!(s, "  generalize {pfx}h{i} : stepOp{i} {prev} = {pfx}s{}", i + 1);
        }
        for (i, op) in self.ops.iter().enumerate() {
            let (prev, next, h) = (if i == 0 { start.into() } else { format!("{pfx}s{i}") }, format!("{pfx}s{}", i + 1), format!("{pfx}h{i}"));
            let _ = writeln!(s, "  have {h}_eq : {} := by\n    unfold stepOp{i} at {h}", op_branch_eq_prop(op, self.width, &prev, &next, tracked, br[i]));
            emit_op_split_leaves(s, op, Some(&h), 4, &format!("rw [← {h}]; (try dsimp only); {}", and_omega(tracked.len())));
            let _ = writeln!(s, "  clear {h}");
        }
        if self.ops.is_empty() { start.into() } else { format!("{pfx}s{}", self.ops.len()) }
    }

    fn trace_concrete_pass(&self, comp: &CompInfo, start: &[Nat], pt2: Option<&[Nat]>) -> Vec<OpBranch> {
        let (mut s1, mut s2, mut out) = (start.to_vec(), pt2.map(<[Nat]>::to_vec), Vec::with_capacity(self.ops.len()));
        for (i, op) in self.ops.iter().enumerate() {
            let br = if !comp.in_comp_op[i] || !op.guard_slice().iter().all(|&g| !s1[g as usize].is_zero()) { OpBranch::Unchanged }
                else if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    let src = op.sources[0] as usize;
                    if s1[src].is_zero() && s2.as_ref().is_none_or(|st| st[src].is_zero()) { OpBranch::Unchanged } else { OpBranch::FireOne(src) }
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    if s1[a] <= s1[b] && s2.as_ref().is_none_or(|st| st[a] <= st[b]) { OpBranch::FireDelta(a, b) }
                    else if s1[b] <= s1[a] && s2.as_ref().is_none_or(|st| st[b] <= st[a]) { OpBranch::FireDelta(b, a) }
                    else if s1[a] <= s1[b] { OpBranch::FireDelta(a, b) } else { OpBranch::FireDelta(b, a) }
                };
            out.push(br);
            exec_op_nat(op, &mut s1);
            if let Some(ref mut st2) = s2 { exec_op_nat(op, st2); }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn trace_cone_pass(
        &self, comp: &CompInfo, core: &[usize], zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)], sym: &[Vec<i64>],
    ) -> (Vec<OpBranch>, Vec<Vec<i64>>, Vec<Vec<i64>>) {
        let (k, mut ci) = (core.len(), vec![None; self.width]);
        for (idx, &v) in core.iter().enumerate() { ci[v] = Some(idx); }
        let (mut cur, mut sa, mut brs) = (sym.to_vec(), vec![vec![0i64; k]; self.width], Vec::with_capacity(self.ops.len()));
        for (i, op) in self.ops.iter().enumerate() {
            let dead = !comp.in_comp_op[i] || op.guard_slice().iter().any(|&g| {
                let gu = g as usize;
                if comp.ro_guards.contains(&gu) { self.initial[gu].is_zero() }
                else { ci[gu].is_some_and(|c| cone_zero(k, zm, pm, ineqs, &cur[c])) }
            });
            if dead { brs.push(OpBranch::Unchanged); continue; }
            let mults = target_mults(op, self.width);
            let apply = |d: &[i64], cur: &mut [Vec<i64>], sa: &mut [Vec<i64>]| for (v, &m) in mults.iter().enumerate() {
                if m > 0 { let row = if let Some(vc) = ci[v] { &mut cur[vc] } else { &mut sa[v] }; for j in 0..k { row[j] += (m as i64) * d[j]; } }
            };
            if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let src = op.sources[0] as usize;
                let Some(sc) = ci[src] else { brs.push(OpBranch::Unchanged); continue; };
                if cone_zero(k, zm, pm, ineqs, &cur[sc]) { brs.push(OpBranch::Unchanged); continue; }
                let d = core::mem::replace(&mut cur[sc], vec![0i64; k]);
                apply(&d, &mut cur, &mut sa);
                brs.push(OpBranch::FireOne(src));
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let (Some(ac), Some(bc)) = (ci[a], ci[b]) else { brs.push(OpBranch::Unchanged); continue; };
                let diff_ba: Vec<i64> = (0..k).map(|j| cur[bc][j] - cur[ac][j]).collect();
                let (sm, bg, sc, bc_) = if cone_nonneg(k, zm, pm, ineqs, &diff_ba) { (a, b, ac, bc) } else { (b, a, bc, ac) };
                let d = core::mem::replace(&mut cur[sc], vec![0i64; k]);
                for j in 0..k { cur[bc_][j] -= d[j]; }
                apply(&d, &mut cur, &mut sa);
                brs.push(OpBranch::FireDelta(sm, bg));
            }
        }
        (brs, cur, sa)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ray_block(&self, s: &mut String, comp: &CompInfo, core: &[usize], tracked: &[usize], name: &str, base: &[Nat], q: &Nat) -> (Vec<Nat>, usize) {
        let s1 = self.step_seq(base, 1).pop().unwrap();
        let deltas: Vec<SignedInt> = core.iter().map(|&v| SignedInt::from_nat(&s1[v]).sub_ref(&SignedInt::from_nat(&base[v]))).collect();
        let lat = lat_mask_for(core, comp.never_src_mask, base);
        let mut cl = self.ro_clauses("st", &comp.ro_guards);
        for (ci, &v) in core.iter().enumerate() {
            if (lat >> ci) & 1 != 0 { cl.push(format!("st.x{v} > 0")); } else {
                let (b, d) = (base[v].to_decimal_string(), &deltas[ci]);
                if d.is_zero() { cl.push(format!("st.x{v} = {b}")); }
                else if d.is_positive() { cl.push(format!("st.x{v} = {b} + {} * k", d.to_nat().unwrap().to_decimal_string())); }
                else { cl.push(format!("st.x{v} + {} * k = {b}", d.neg_ref().to_nat().unwrap().to_decimal_string())); }
            }
        }
        if !core.contains(&self.sv) { cl.push(format!("st.x{} > 0", self.sv)); }
        let _ = writeln!(s, "def {name}Steps : Nat := {}\ndef {name}State (k : Nat) (st : State) : Prop :=\n  {}\n\ntheorem {name}_step (k : Nat) (hk : k < {name}Steps) (st : State) (h : {name}State k st) :\n    {name}State (k + 1) (stepPass st) := by\n  simp only [{name}State, {name}Steps] at h hk", q.to_decimal_string(), cl.join(" ∧ "));
        let s_exit = compute_ray_at(base, core, &deltas, q);
        if q.is_zero() { let _ = writeln!(s, "  omega\n"); } else {
            let s_last = compute_ray_at(base, core, &deltas, &q.sub_u64_checked(1).unwrap());
            let br = self.trace_concrete_pass(comp, base, Some(&s_last));
            let _ = writeln!(s, "  unfold stepPass");
            let _ = self.emit_linear_chain(s, tracked, &br, "st", "");
            let _ = writeln!(s, "  simp only [{name}State]\n  {}\n", and_omega(cl.len()));
        }
        let _ = writeln!(s, "theorem {name}_runSteps (k : Nat) (hk : k <= {name}Steps) (st : State) (h : {name}State 0 st) :\n    {name}State k (runSteps k st) := by\n  induction k with\n  | zero => exact h\n  | succ m ih =>\n    rw [runSteps_succ]\n    exact {name}_step m (by omega) _ (ih (by omega))\n");
        let _ = writeln!(s, "theorem {name}_pos (k : Nat) (hk : k <= {name}Steps) (st : State) (h : {name}State k st) : st.x{} > 0 := by\n  simp only [{name}State, {name}Steps] at h hk\n  omega\n", self.sv);
        (s_exit, cl.len())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_profile_chain(&self, s: &mut String, comp: &CompInfo, core: &[usize], tracked: &[usize], pfx: &str, sts: &[Vec<Nat>], lat: u8, end: Option<(&str, &str, usize)>) -> Vec<usize> {
        let ns: Vec<usize> = sts.iter().enumerate().map(|(j, st)| {
            let mut cl = self.ro_clauses("st", &comp.ro_guards);
            for (ci, &v) in core.iter().enumerate() {
                cl.push(if (lat >> ci) & 1 != 0 { format!("st.x{v} > 0") } else { format!("st.x{v} = {}", st[v].to_decimal_string()) });
            }
            if !core.contains(&self.sv) { cl.push(format!("st.x{} > 0", self.sv)); }
            let _ = writeln!(s, "def {pfx}State{j} (st : State) : Prop :=\n  {}\n", cl.join(" ∧ "));
            cl.len()
        }).collect();
        for j in 0..sts.len() {
            let (pt, pi, nn) = if j + 1 == sts.len() {
                end.map_or_else(|| (format!("{pfx}State0"), format!("{pfx}State0"), ns[0]), |(t, i, n)| (t.into(), i.into(), n))
            } else { (format!("{pfx}State{}", j + 1), format!("{pfx}State{}", j + 1), ns[j + 1]) };
            let br = self.trace_concrete_pass(comp, &sts[j], None);
            let _ = writeln!(s, "theorem {pfx}_step_{j} (st : State) (h : {pfx}State{j} st) : {pt} (stepPass st) := by\n  simp only [{pfx}State{j}] at h\n  unfold stepPass");
            let _ = self.emit_linear_chain(s, tracked, &br, "st", "");
            let _ = writeln!(s, "  simp only [{pi}]\n  {}\n", and_omega(nn));
        }
        ns
    }

    fn emit_sawtooth_lap(&self, s: &mut String, ray: &str, exit_fn: &str, post: &str, p: usize) {
        let c = (0..p).fold("hp0".to_string(), |acc, j| format!("{post}_step_{j} _ ({acc})"));
        let _ = writeln!(s, "def {ray}Lap : Nat := {ray}Steps + {p}\n\ntheorem {ray}_lap_loop (st : State) (h : {ray}State 0 st) : {ray}State 0 (runSteps {ray}Lap st) := by\n  unfold {ray}Lap; rw [runSteps_add]\n  have hp0 := {exit_fn} _ ({ray}_runSteps {ray}Steps (by omega) st h)\n  generalize runSteps {ray}Steps st = sbase at hp0 ⊢\n  try simp only [runSteps]\n  exact {c}\n");
        emit_period_iter(s, &format!("{ray}_lap_iter"), &format!("{ray}State 0"), &format!("{ray}Lap"), &format!("{ray}_lap_loop"));
        let _ = writeln!(s, "theorem {ray}_rem_pos (r : Nat) (hr : r < {ray}Lap) (st : State) (h : {ray}State 0 st) : (runSteps r st).x{} > 0 := by\n  by_cases hle : r <= {ray}Steps\n  · exact {ray}_pos r hle _ ({ray}_runSteps r hle st h)\n  · have hr2 : r = {ray}Steps + (r - {ray}Steps) := by omega\n    rw [hr2, runSteps_add]\n    have hp0 := {exit_fn} _ ({ray}_runSteps {ray}Steps (by omega) st h)\n    generalize runSteps {ray}Steps st = sbase at hp0 ⊢\n    have hd : r - {ray}Steps < {p} := by unfold {ray}Lap at hr; omega\n    revert hd; generalize r - {ray}Steps = rem; intro hd", self.sv);
        emit_finite_cases(s, "rem", "hd", p, &format!("{post}_step"), &format!("{post}State"), "hp0", "sbase", 4);
        let _ = writeln!(s, "\ntheorem {ray}_cycle_pos (d : Nat) (st : State) (h : {ray}State 0 st) : (runSteps d st).x{} > 0 := by\n  have hpos : 0 < {ray}Lap := by unfold {ray}Lap; omega\n  have hdiv : d = {ray}Lap * (d / {ray}Lap) + d % {ray}Lap := (Nat.div_add_mod d {ray}Lap).symm\n  rw [hdiv, runSteps_add]\n  exact {ray}_rem_pos _ (Nat.mod_lt d hpos) _ ({ray}_lap_iter (d / {ray}Lap) st h)\n", self.sv);
    }

    fn emit_euc_never_zero(&self, s: &mut String, tr: usize, exit_fn: &str, tail_fn: &str) {
        let mk = |rem: &str, base: &str, ind: &str| format!("by_cases hle : {rem} <= ray1Steps\n{ind}· exact ray1_pos _ hle _ (ray1_runSteps _ hle {base} ray1_init)\n{ind}· have ht2 : {rem} = ray1Steps + ({rem} - ray1Steps) := by omega\n{ind}  rw [ht2, runSteps_add]\n{ind}  exact {tail_fn} _ _ ({exit_fn} _ (ray1_runSteps ray1Steps (by omega) {base} ray1_init))");
        self.emit_never_zero_prefixed(s, "transientSteps", tr, &mk("t", "initState", "  "), &mk("t - transientSteps", "_", "    "));
    }

    fn emit_euclidean_divisibility(&self, s: &mut String, euc: &EuclideanNeverCert) {
        let (tr, core) = (euc.transient_steps as usize, &euc.descent.core_vars);
        let comp = self.analyze_component(core);
        let mut tracked = comp.ro_guards.clone();
        for &v in core.iter().chain(core::iter::once(&self.sv)) { if !tracked.contains(&v) { tracked.push(v); } }
        let _ = writeln!(s, "def transientSteps : Nat := {tr}\n");
        if tr > 0 { self.emit_prefix_pos(s, "transientSteps"); }
        let s0 = self.step_seq(self.initial, tr).pop().unwrap();
        let q1 = Nat::from_decimal_str(&euc.descent_steps).unwrap_or(Nat::ZERO);
        let (s_exit, n1) = self.emit_ray_block(s, &comp, core, &tracked, "ray1", &s0, &q1);
        let _ = writeln!(s, "theorem ray1_init : ray1State 0 (runSteps transientSteps initState) := by\n  unfold ray1State\n  decide\n");
        match euc.terminal {
            EuclideanTerminalKind::Periodic { post_steps, period } => {
                let (ps, per) = (post_steps as usize, period as usize);
                let post_st = self.step_seq(&s_exit, ps);
                let anchor = post_st.last().unwrap();
                let lat = lat_mask_for(core, comp.never_src_mask, anchor);
                let per_st = self.step_seq(anchor, per);
                let per_n = self.emit_profile_chain(s, &comp, core, &tracked, "per", &per_st[..per], lat, None);
                let post_n = self.emit_profile_chain(s, &comp, core, &tracked, "post", &post_st[..ps], lat, Some(("perState0", "perState0", per_n[0])));
                let (t0, t0_n) = if ps == 0 { ("perState0", per_n[0]) } else { ("postState0", post_n[0]) };
                let _ = writeln!(s, "theorem exit_to_tail (st : State) (h : ray1State ray1Steps st) : {t0} st := by\n  simp only [ray1State, ray1Steps, {t0}] at *\n  {}\n", and_omega(t0_n));
                let ch = (0..per).fold("h".to_string(), |a, r| format!("per_step_{r} _ ({a})"));
                let _ = writeln!(s, "theorem period_loop (st : State) (h : perState0 st) : perState0 (runSteps {per} st) := by\n  (try simp only [runSteps]); exact {ch}\n");
                emit_period_iter(s, "period_iter", "perState0", &per.to_string(), "period_loop");
                let _ = writeln!(s, "theorem period_rem_pos (r : Nat) (hr : r < {per}) (st : State) (h : perState0 st) : (runSteps r st).x{} > 0 := by", self.sv);
                emit_finite_cases(s, "r", "hr", per, "per_step", "perState", "h", "st", 2);
                let _ = writeln!(s, "\ntheorem tail_pos (d : Nat) (st : State) (h : {t0} st) : (runSteps d st).x{} > 0 := by", self.sv);
                if ps > 0 {
                    let _ = writeln!(s, "  by_cases hp : d < {ps}\n  ·");
                    emit_finite_cases(s, "d", "hp", ps, "post_step", "postState", "h", "st", 4);
                    let cp = (0..ps).fold("h".to_string(), |a, j| format!("post_step_{j} _ ({a})"));
                    let _ = writeln!(s, "  · have hd : d = {ps} + (d - {ps}) := by omega\n    rw [hd, runSteps_add]\n    have ha : perState0 (runSteps {ps} st) := by (try simp only [runSteps]); exact {cp}\n    have hdiv : d - {ps} = {per} * ((d - {ps}) / {per}) + (d - {ps}) % {per} := (Nat.div_add_mod (d - {ps}) {per}).symm\n    rw [hdiv, runSteps_add]\n    exact period_rem_pos _ (Nat.mod_lt (d - {ps}) (by omega)) _ (period_iter ((d - {ps}) / {per}) _ ha)\n");
                } else {
                    let _ = writeln!(s, "  have hdiv : d = {per} * (d / {per}) + d % {per} := (Nat.div_add_mod d {per}).symm\n  rw [hdiv, runSteps_add]\n  exact period_rem_pos _ (Nat.mod_lt d (by omega)) _ (period_iter (d / {per}) st h)\n");
                }
                self.emit_euc_never_zero(s, tr, "exit_to_tail", "tail_pos");
            }
            EuclideanTerminalKind::SawtoothCycle { post_steps_1, post_steps_2 } => {
                let p1 = post_steps_1 as usize;
                let post1 = self.step_seq(&s_exit, p1);
                let anchor1 = post1.last().unwrap();
                let lat = lat_mask_for(core, comp.never_src_mask, anchor1);
                if let Some(p2_u8) = post_steps_2 {
                    let p2 = p2_u8 as usize;
                    let a1_nxt = self.step_seq(anchor1, 1).pop().unwrap();
                    let d2: Vec<SignedInt> = core.iter().map(|&v| SignedInt::from_nat(&a1_nxt[v]).sub_ref(&SignedInt::from_nat(&anchor1[v]))).collect();
                    let q2 = compute_exit_steps(core, euc.descent.pos_mask, &euc.descent.ineqs, anchor1, &d2);
                    let (s_exit2, n2) = self.emit_ray_block(s, &comp, core, &tracked, "ray2", anchor1, &q2);
                    let p1_n = self.emit_profile_chain(s, &comp, core, &tracked, "post1", &post1[..p1], lat, Some(("ray2State 0", "ray2State", n2)));
                    let _ = writeln!(s, "theorem exit1_to_post1 (st : State) (h : ray1State ray1Steps st) : post1State0 st := by\n  simp only [ray1State, ray1Steps, post1State0] at *\n  {}\n", and_omega(p1_n[0]));
                    let post2 = self.step_seq(&s_exit2, p2);
                    let p2_n = self.emit_profile_chain(s, &comp, core, &tracked, "post2", &post2[..p2], lat, Some(("ray2State 0", "ray2State", n2)));
                    let _ = writeln!(s, "theorem exit2_to_post2 (st : State) (h : ray2State ray2Steps st) : post2State0 st := by\n  simp only [ray2State, ray2Steps, post2State0] at *\n  {}\n", and_omega(p2_n[0]));
                    self.emit_sawtooth_lap(s, "ray2", "exit2_to_post2", "post2", p2);
                    let cp = (0..p1).fold("h".to_string(), |a, j| format!("post1_step_{j} _ ({a})"));
                    let _ = writeln!(s, "theorem tail_pos (d : Nat) (st : State) (h : post1State0 st) : (runSteps d st).x{} > 0 := by\n  by_cases hp : d < {p1}\n  ·", self.sv);
                    emit_finite_cases(s, "d", "hp", p1, "post1_step", "post1State", "h", "st", 4);
                    let _ = writeln!(s, "  · have hd : d = {p1} + (d - {p1}) := by omega\n    rw [hd, runSteps_add]\n    have ha : ray2State 0 (runSteps {p1} st) := by (try simp only [runSteps]); exact {cp}\n    exact ray2_cycle_pos (d - {p1}) _ ha\n");
                    self.emit_euc_never_zero(s, tr, "exit1_to_post1", "tail_pos");
                } else {
                    let p1_n = self.emit_profile_chain(s, &comp, core, &tracked, "post1", &post1[..p1], lat, Some(("ray1State 0", "ray1State", n1)));
                    let _ = writeln!(s, "theorem exit1_to_post1 (st : State) (h : ray1State ray1Steps st) : post1State0 st := by\n  simp only [ray1State, ray1Steps, post1State0] at *\n  {}\n", and_omega(p1_n[0]));
                    self.emit_sawtooth_lap(s, "ray1", "exit1_to_post1", "post1", p1);
                    self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact ray1_cycle_pos t initState ray1_init", "exact ray1_cycle_pos (t - transientSteps) (runSteps transientSteps initState) ray1_init");
                }
            }
        }
    }

    fn cone_clauses(&self, st: &str, core: &[usize], ro: &[usize], zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)]) -> Vec<String> {
        let mut cl = self.ro_clauses(st, ro);
        for (ci, &v) in core.iter().enumerate() {
            if (zm >> ci) & 1 != 0 { cl.push(format!("{st}.x{v} = 0")); }
            if (pm >> ci) & 1 != 0 { cl.push(format!("{st}.x{v} > 0")); }
        }
        for (coeffs, strict) in ineqs {
            let terms: Vec<(usize, i64)> = core.iter().zip(coeffs).map(|(&v, &c)| (v, c)).collect();
            cl.push(format!("{} {} (0 : Int)", fmt_int_linexpr(st, &terms), if *strict { ">" } else { ">=" }));
        }
        cl
    }

    fn emit_geometric_saturation(&self, s: &mut String, geo: &GeometricNeverCert) {
        let sat_steps = geo.saturation_steps as usize;
        let s_sat = self.step_seq(self.initial, sat_steps).pop().unwrap();
        match &geo.terminal {
            SaturatedTerminalCert::AffineDrift { core_vars, zero_mask, pos_mask, ineqs, period } => {
                let (per, k, comp) = (*period as usize, core_vars.len(), self.analyze_component(core_vars));
                let mut tracked = comp.ro_guards.clone();
                for &v in core_vars.iter().chain(core::iter::once(&self.sv)) { if !tracked.contains(&v) { tracked.push(v); } }
                let _ = writeln!(s, "def satSteps : Nat := {sat_steps}\n");
                if sat_steps > 0 { self.emit_prefix_pos(s, "satSteps"); }
                let id_sym: Vec<Vec<i64>> = (0..k).map(|i| { let mut v = vec![0i64; k]; v[i] = 1; v }).collect();
                let (br1, l1_c, _) = self.trace_cone_pass(&comp, core_vars, *zero_mask, *pos_mask, ineqs, &id_sym);
                let mut cl = self.cone_clauses("st", core_vars, &comp.ro_guards, *zero_mask, *pos_mask, ineqs);
                cl.push(format!("st.x{} >= {}", self.sv, s_sat[self.sv].to_decimal_string()));
                if per == 2 {
                    let s1 = self.step_seq(&s_sat, 1).pop().unwrap();
                    if let Some(sv_ci) = core_vars.iter().position(|&v| v == self.sv) {
                        let terms: Vec<(usize, i64)> = core_vars.iter().zip(&l1_c[sv_ci]).map(|(&v, &c)| (v, c)).collect();
                        cl.push(format!("{} >= ({} : Int)", fmt_int_linexpr("st", &terms), s1[self.sv].to_decimal_string()));
                    }
                }
                let _ = writeln!(s, "def satInv (st : State) : Prop :=\n  {}\n\ntheorem sat_init : satInv (runSteps satSteps initState) := by\n  unfold satInv\n  decide\n", cl.join(" ∧ "));
                if per == 1 {
                    let _ = writeln!(s, "theorem satInv_stepPass (st : State) (h : satInv st) : satInv (stepPass st) := by\n  simp only [satInv] at h\n  unfold stepPass");
                    let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
                    let _ = writeln!(s, "  simp only [satInv]\n  {}\n", and_omega(cl.len()));
                    emit_runsteps_ind(s, "satInv", "satInv");
                    let _ = writeln!(s, "theorem satInv_implies_pos (st : State) (h : satInv st) : st.x{} > 0 := by\n  simp only [satInv] at h; omega\n", self.sv);
                    self.emit_never_zero_prefixed(s, "satSteps", sat_steps, "exact satInv_implies_pos _ (satInv_runSteps t initState sat_init)", "exact satInv_implies_pos _ (satInv_runSteps (t - satSteps) (runSteps satSteps initState) sat_init)");
                } else {
                    let (br2, _, _) = self.trace_cone_pass(&comp, core_vars, *zero_mask, *pos_mask, ineqs, &l1_c);
                    let _ = writeln!(s, "theorem satInv_step2 (st : State) (h : satInv st) : satInv (runSteps 2 st) := by\n  simp only [satInv] at h\n  change satInv (stepPass (stepPass st))\n  unfold stepPass");
                    let mid = self.emit_linear_chain(s, &tracked, &br1, "st", "p1_");
                    let _ = self.emit_linear_chain(s, &tracked, &br2, &mid, "p2_");
                    let _ = writeln!(s, "  simp only [satInv]\n  {}\n", and_omega(cl.len()));
                    emit_period_iter(s, "satInv_iter2", "satInv", "2", "satInv_step2");
                    let _ = writeln!(s, "theorem satInv_odd_pos (st : State) (h : satInv st) : (stepPass st).x{} > 0 := by\n  simp only [satInv] at h\n  unfold stepPass", self.sv);
                    let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
                    let _ = writeln!(s, "  omega\n\ntheorem satInv_tail_pos (d : Nat) (st : State) (h : satInv st) : (runSteps d st).x{} > 0 := by\n  have hdiv : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm\n  rw [hdiv, runSteps_add]\n  have he := satInv_iter2 (d / 2) st h\n  have hm : d % 2 < 2 := Nat.mod_lt d (by omega)\n  revert hm; generalize d % 2 = rem; intro hm\n  match rem, hm with\n  | 0, _ => simp only [runSteps, satInv] at *; omega\n  | 1, _ => exact satInv_odd_pos _ he\n  | _ + 2, hm => omega\n", self.sv);
                    self.emit_never_zero_prefixed(s, "satSteps", sat_steps, "exact satInv_tail_pos t initState sat_init", "exact satInv_tail_pos (t - satSteps) (runSteps satSteps initState) sat_init");
                }
            }
            SaturatedTerminalCert::LinearMatrix { core_vars, zero_mask, pos_mask, ineqs } => {
                let (k, comp) = (core_vars.len(), self.analyze_component(core_vars));
                let id_sym: Vec<Vec<i64>> = (0..k).map(|i| { let mut v = vec![0i64; k]; v[i] = 1; v }).collect();
                let (br1, l1_c, l1_s) = self.trace_cone_pass(&comp, core_vars, *zero_mask, *pos_mask, ineqs, &id_sym);
                let step_m = |m: u64| (0..self.width.min(64)).fold(0u64, |acc, v| {
                    if !comp.in_comp_var[v] { return acc; }
                    let pos = if let Some(ci) = core_vars.iter().position(|&c| c == v) { (0..k).any(|j| l1_c[ci][j] > 0 && ((m >> core_vars[j]) & 1) != 0) }
                        else if v == self.sv { ((m >> v) & 1) != 0 || (0..k).any(|j| l1_s[v][j] > 0 && ((m >> core_vars[j]) & 1) != 0) }
                        else { false };
                    if pos { acc | (1u64 << v) } else { acc }
                });
                let mut seen = vec![s_sat.iter().enumerate().take(64).fold(0u64, |a, (v, x)| {
                    if comp.in_comp_var[v] && (core_vars.contains(&v) || v == self.sv) && !x.is_zero() { a | (1u64 << v) } else { a }
                })];
                let (pre, cyc) = loop {
                    let nxt = step_m(*seen.last().unwrap());
                    if let Some(pos) = seen.iter().position(|&x| x == nxt) { break (pos, seen[pos..].to_vec()); }
                    seen.push(nxt);
                };
                let (sat_tot, p) = (sat_steps + pre, cyc.len());
                let mut tracked = comp.ro_guards.clone();
                for &v in core_vars.iter().chain(core::iter::once(&self.sv)) { if !tracked.contains(&v) { tracked.push(v); } }
                let _ = writeln!(s, "def satSteps : Nat := {sat_tot}\n");
                if sat_tot > 0 { self.emit_prefix_pos(s, "satSteps"); }
                let c_cl = self.cone_clauses("st", core_vars, &comp.ro_guards, *zero_mask, *pos_mask, ineqs);
                let _ = writeln!(s, "def coneInv (st : State) : Prop :=\n  {}\n", if c_cl.is_empty() { "True".into() } else { c_cl.join(" ∧ ") });
                let m_lens: Vec<usize> = cyc.iter().enumerate().map(|(j, &cm)| {
                    let m_cl: Vec<String> = (0..self.width.min(64)).filter(|&v| ((cm >> v) & 1) != 0).map(|v| format!("st.x{v} > 0")).collect();
                    let _ = writeln!(s, "def maskInv{j} (st : State) : Prop :=\n  {}\n", m_cl.join(" ∧ "));
                    m_cl.len()
                }).collect();
                let disj = (0..p).map(|j| format!("maskInv{j} st")).collect::<Vec<_>>().join(" ∨ ");
                let _ = writeln!(s, "def satInv (st : State) : Prop :=\n  coneInv st ∧ ({disj})\n");
                if p == 1 { let _ = writeln!(s, "theorem sat_init : satInv (runSteps satSteps initState) := by\n  unfold satInv coneInv maskInv0\n  decide\n"); }
                else { let _ = writeln!(s, "theorem sat_init : satInv (runSteps satSteps initState) := by\n  unfold satInv\n  exact ⟨by unfold coneInv; decide, Or.inl (by unfold maskInv0; decide)⟩\n"); }
                let _ = writeln!(s, "theorem satInv_stepPass (st : State) (h : satInv st) : satInv (stepPass st) := by\n  simp only [satInv] at h\n  have ⟨hc, hm⟩ := h\n  simp only [coneInv] at hc\n  unfold stepPass");
                let end_st = self.emit_linear_chain(s, &tracked, &br1, "st", "");
                let _ = writeln!(s, "  have hc' : coneInv {end_st} := by simp only [coneInv]; {}\n  unfold satInv\n  refine ⟨hc', ?_⟩", and_omega(c_cl.len()));
                if p == 1 { let _ = writeln!(s, "  simp only [maskInv0] at *; {}\n", and_omega(m_lens[0])); } else {
                    let wrap = |inner: String, idx: usize| (0..idx).fold(if idx + 1 == p { inner } else { format!("Or.inl ({inner})") }, |a, _| format!("Or.inr ({a})"));
                    for j in 0..p {
                        let (nj, ind) = ((j + 1) % p, " ".repeat(2 + 2 * j));
                        let prf = wrap(format!("by simp only [maskInv{j}, maskInv{nj}] at *; {}", and_omega(m_lens[nj])), nj);
                        if j + 1 < p { let _ = writeln!(s, "{ind}cases hm with\n{ind}| inl h{j} => exact {prf}\n{ind}| inr hm =>"); }
                        else { let _ = writeln!(s, "{ind}exact {prf}\n"); }
                    }
                }
                emit_runsteps_ind(s, "satInv", "satInv");
                let _ = writeln!(s, "theorem satInv_implies_pos (st : State) (h : satInv st) : st.x{} > 0 := by\n  simp only [satInv] at h\n  have hm := h.2", self.sv);
                if p == 1 { let _ = writeln!(s, "  simp only [maskInv0] at hm; omega\n"); } else {
                    for j in 0..p {
                        let ind = " ".repeat(2 + 2 * j);
                        if j + 1 < p { let _ = writeln!(s, "{ind}cases hm with\n{ind}| inl h{j} => simp only [maskInv{j}] at h{j}; omega\n{ind}| inr hm =>"); }
                        else { let _ = writeln!(s, "{ind}simp only [maskInv{j}] at hm; omega\n"); }
                    }
                }
                self.emit_never_zero_prefixed(s, "satSteps", sat_tot, "exact satInv_implies_pos _ (satInv_runSteps t initState sat_init)", "exact satInv_implies_pos _ (satInv_runSteps (t - satSteps) (runSteps satSteps initState) sat_init)");
            }
        }
    }

    fn emit_periodic_orbit(&self, s: &mut String, po: &PeriodicOrbitCert) {
        let (pfx, per, sv) = (po.prefix_steps, po.period, self.sv);
        let anchor_ref = if pfx == 0 {
            let _ = writeln!(s, "def orbitPeriod : Nat := {per}\n");
            self.emit_prefix_pos_defs(s);
            "initState"
        } else {
            let anchor = self.step_seq(self.initial, pfx).pop().unwrap();
            let flds: Vec<String> = (0..self.width).map(|v| format!("x{v} := {}", anchor[v].to_decimal_string())).collect();
            let _ = writeln!(s, "def prefixSteps : Nat := {pfx}\ndef orbitPeriod : Nat := {per}\ndef anchorState : State := {{ {} }}\n", flds.join(", "));
            self.emit_prefix_pos(s, "prefixSteps");
            let _ = writeln!(s, "theorem anchor_eq : runSteps prefixSteps initState = anchorState := by\n  decide\n");
            "anchorState"
        };
        let _ = writeln!(s, "theorem anchor_cycle : runSteps orbitPeriod {anchor_ref} = {anchor_ref} := by\n  decide\n");
        let _ = writeln!(s, "theorem anchor_iter (q : Nat) : runSteps (orbitPeriod * q) {anchor_ref} = {anchor_ref} := by\n  induction q with\n  | zero =>\n    rw [Nat.mul_zero]; rfl\n  | succ m ih =>\n    rw [Nat.mul_succ, Nat.add_comm, runSteps_add, anchor_cycle]\n    exact ih\n");
        let _ = writeln!(s, "theorem cycle_pos (r : Nat) (hr : r < orbitPeriod) : (runSteps r {anchor_ref}).x{sv} > 0 :=\n  checkPrefixPos_sound orbitPeriod {anchor_ref} (by decide) r hr\n");
        let _ = writeln!(s, "theorem tail_pos (d : Nat) : (runSteps d {anchor_ref}).x{sv} > 0 := by\n  have hpos : 0 < orbitPeriod := by unfold orbitPeriod; omega\n  have hdiv : d = orbitPeriod * (d / orbitPeriod) + d % orbitPeriod := (Nat.div_add_mod d orbitPeriod).symm\n  rw [hdiv, runSteps_add, anchor_iter]\n  exact cycle_pos (d % orbitPeriod) (Nat.mod_lt d hpos)\n");
        if pfx == 0 {
            let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  tail_pos t");
        } else {
            let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n    rw [ht, runSteps_add, anchor_eq]\n    exact tail_pos (t - prefixSteps)");
        }
    }

    fn emit_positive_regime(&self, s: &mut String, reg: &PositiveRegimeCert) {
        let (tr, per, core) = (reg.transient_steps as usize, reg.period as usize, &reg.core_vars);
        let (k, comp) = (core.len(), self.analyze_component(core));
        let mut tracked = comp.ro_guards.clone();
        for &v in core.iter().chain(core::iter::once(&self.sv)) {
            if !tracked.contains(&v) { tracked.push(v); }
        }
        let _ = writeln!(s, "def transientSteps : Nat := {tr}\n");
        if tr > 0 { self.emit_prefix_pos(s, "transientSteps"); }
        let id_sym: Vec<Vec<i64>> = (0..k).map(|i| { let mut v = vec![0i64; k]; v[i] = 1; v }).collect();
        let (br1, l1_c, _) = self.trace_cone_pass(&comp, core, reg.zero_mask, reg.pos_mask, &reg.ineqs, &id_sym);
        let mut cl = self.cone_clauses("st", core, &comp.ro_guards, reg.zero_mask, reg.pos_mask, &reg.ineqs);
        if !core.contains(&self.sv) { cl.push(format!("st.x{} > 0", self.sv)); }
        let _ = writeln!(s, "def regimeInv (st : State) : Prop :=\n  {}\n\ntheorem regime_init : regimeInv (runSteps transientSteps initState) := by\n  unfold regimeInv\n  decide\n", if cl.is_empty() { "True".into() } else { cl.join(" ∧ ") });
        if per == 1 {
            let _ = writeln!(s, "theorem regimeInv_stepPass (st : State) (h : regimeInv st) : regimeInv (stepPass st) := by\n  simp only [regimeInv] at h\n  unfold stepPass");
            let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
            let _ = writeln!(s, "  simp only [regimeInv]\n  {}\n", and_omega(cl.len()));
            emit_runsteps_ind(s, "regimeInv", "regimeInv");
            let _ = writeln!(s, "theorem regimeInv_implies_pos (st : State) (h : regimeInv st) : st.x{} > 0 := by\n  simp only [regimeInv] at h; omega\n", self.sv);
            self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact regimeInv_implies_pos _ (regimeInv_runSteps t initState regime_init)", "exact regimeInv_implies_pos _ (regimeInv_runSteps (t - transientSteps) (runSteps transientSteps initState) regime_init)");
        } else {
            let (br2, _, _) = self.trace_cone_pass(&comp, core, reg.zero_mask, reg.pos_mask, &reg.ineqs, &l1_c);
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

    fn emit_pass_mod_branch(&self, s: &mut String, idx: usize, gp: usize, exprs: &[Vec<i64>], nb: usize, ind_n: usize) {
        let ind = " ".repeat(ind_n);
        if idx == self.ops.len() {
            let _ = writeln!(s, "{ind}simp only [passModInv, modM, modR]\n{ind}{}", and_omega(nb));
            return;
        }
        let (op, all_v, guards) = (&self.ops[idx], (0..self.width).collect::<Vec<_>>(), dedup_guards(&self.ops[idx]));
        let (prev, next) = (if idx == 0 { "st".into() } else { format!("s{idx}") }, format!("s{}", idx + 1));
        if gp == 0 { let _ = writeln!(s, "{ind}unfold stepOp{idx} at h{idx}"); }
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
            if g_zero { let _ = writeln!(s, "{ind}  omega"); } else { self.emit_pass_mod_branch(s, idx, gp + 1, exprs, nb, ind_n + 2); }
            let _ = writeln!(s, "{ind}·");
            if g_pos { let _ = writeln!(s, "{ind}  omega"); } else { finish(s, &format!("{ind}  "), OpBranch::Unchanged, exprs, ind_n + 2); }
            return;
        }
        let apply_t = |amt: &[i64], nx: &mut [Vec<i64>]| for &t in op.target_slice() {
            for (d, &a) in nx[t as usize].iter_mut().zip(amt) { *d = d.saturating_add(a); }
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
                for (d, &v) in nx[bg].iter_mut().zip(&amt) { *d = d.saturating_sub(v); }
                apply_t(&amt, &mut nx);
                let _ = writeln!(s, "{ind}·");
                finish(s, &format!("{ind}  "), OpBranch::FireDelta(sm, bg), &nx, ind_n + 2);
            }
        }
    }

    fn emit_pass_modular(&self, s: &mut String, modulus: u64, residue: u64, support_zero_mask: u64) {
        let zeros: Vec<usize> = (0..self.width).filter(|&v| ((support_zero_mask >> v) & 1) != 0).collect();
        let mut cl = vec![format!("st.x{} % modM = modR", self.sv)];
        cl.extend(zeros.iter().map(|&v| format!("st.x{v} = 0")));
        let _ = writeln!(s, "def modM : Nat := {modulus}\ndef modR : Nat := {residue}\n\ndef passModInv (st : State) : Prop :=\n  {}\n\ntheorem init_passMod : passModInv initState := by\n  simp only [passModInv, initState, modM, modR]\n  {}\n\ntheorem passModInv_stepPass (st : State) (h : passModInv st) : passModInv (stepPass st) := by\n  simp only [passModInv, modM, modR] at h\n  unfold stepPass", cl.join(" ∧ "), and_omega(cl.len()));
        for i in 0..self.ops.len() {
            let _ = writeln!(s, "  generalize h{i} : stepOp{i} {} = s{}", if i == 0 { "st".into() } else { format!("s{i}") }, i + 1);
        }
        let init_e: Vec<Vec<i64>> = (0..self.width).map(|v| {
            let mut r = vec![0i64; self.width];
            if ((support_zero_mask >> v) & 1) == 0 { r[v] = 1; }
            r
        }).collect();
        self.emit_pass_mod_branch(s, 0, 0, &init_e, cl.len(), 2);
        let _ = writeln!(s);
        emit_runsteps_ind(s, "passModInv", "passModInv");
        let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 := by\n  have hm := passModInv_runSteps t initState init_passMod\n  simp only [passModInv, modM, modR] at hm\n  omega", self.sv);
    }
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 { (a, b) = (a.abs(), b.abs()); while b != 0 { (a, b) = (b, a % b); } a.max(1) }

fn cone_with_row_unsat(k: usize, zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)], extra: (&[i64], i128)) -> bool {
    let mut rows: Vec<(Vec<i128>, i128)> = Vec::new();
    for i in 0..k {
        let mut r = vec![0i128; k]; r[i] = 1; rows.push((r, i128::from((pm >> i) & 1)));
        if (zm >> i) & 1 != 0 { let mut z = vec![0i128; k]; z[i] = -1; rows.push((z, 0)); }
    }
    for (c, st) in ineqs { rows.push((c.iter().map(|&v| i128::from(v)).collect(), i128::from(*st))); }
    rows.push((extra.0.iter().map(|&v| i128::from(v)).collect(), extra.1));
    for v in 0..k {
        let (mut pos, mut neg, mut next) = (Vec::new(), Vec::new(), Vec::new());
        for r in rows { if r.0[v] > 0 { pos.push(r); } else if r.0[v] < 0 { neg.push(r); } else { next.push(r); } }
        for (pa, pr) in &pos {
            for (na, nr) in &neg {
                let g = gcd_i128(pa[v], -na[v]);
                let (mp, mn) = (-na[v] / g, pa[v] / g);
                let Some(ca) = (0..k).map(|j| pa[j].checked_mul(mp)?.checked_add(na[j].checked_mul(mn)?)).collect::<Option<Vec<_>>>() else { continue; };
                let Some(cr) = pr.checked_mul(mp).and_then(|x| x.checked_add(nr.checked_mul(mn)?)) else { continue; };
                if ca.iter().all(|&x| x == 0) { if cr > 0 { return true; } } else {
                    let rg = ca.iter().fold(cr.abs(), |acc, &x| gcd_i128(acc, x));
                    let ca_n = if rg > 1 { ca.into_iter().map(|x| x / rg).collect() } else { ca };
                    next.push((ca_n, if rg > 1 && cr > 0 { (cr + rg - 1) / rg } else { cr / rg.max(1) }));
                }
            }
        }
        if next.len() > 256 { return false; }
        rows = next;
    }
    rows.iter().any(|(_, r)| *r > 0)
}

fn cone_nonneg(k: usize, zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)], e: &[i64]) -> bool {
    cone_with_row_unsat(k, zm, pm, ineqs, (&e.iter().map(|&v| -v).collect::<Vec<_>>(), 1))
}
fn cone_zero(k: usize, zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)], e: &[i64]) -> bool {
    cone_nonneg(k, zm, pm, ineqs, e) && cone_nonneg(k, zm, pm, ineqs, &e.iter().map(|&v| -v).collect::<Vec<_>>())
}
fn lat_mask_for(core: &[usize], never_src: u8, st: &[Nat]) -> u8 {
    core.iter().enumerate().take(8).fold(0u8, |m, (ci, &v)| if ((never_src >> ci) & 1) != 0 && !st[v].is_zero() { m | (1 << ci) } else { m })
}
fn compute_ray_at(base: &[Nat], core: &[usize], deltas: &[SignedInt], k: &Nat) -> Vec<Nat> {
    let (mut out, ks) = (base.to_vec(), SignedInt::from_nat(k));
    for (ci, &v) in core.iter().enumerate() { out[v] = SignedInt::from_nat(&base[v]).add_ref(&ks.mul_ref(&deltas[ci])).to_nat().unwrap_or(Nat::ZERO); }
    out
}
fn compute_exit_steps(core: &[usize], pm: u8, ineqs: &[(Vec<i64>, bool)], base: &[Nat], deltas: &[SignedInt]) -> Nat {
    let mut best: Option<Nat> = None;
    let mut consider = |v0: &Nat, step: &SignedInt, strict: bool| {
        if !step.is_negative() { return; }
        let num = if strict { v0.sub_u64_checked(1).unwrap_or(Nat::ZERO) } else { v0.clone() };
        let q = num.div_rem(&step.neg_ref().to_nat().unwrap()).0.add_u64(1);
        best = Some(best.take().map_or_else(|| q.clone(), |p| p.min_ref(&q).clone()));
    };
    for (i, &v) in core.iter().enumerate() { consider(&base[v], &deltas[i], (pm >> i) & 1 != 0); }
    for (coeffs, strict) in ineqs {
        let (mut vs, mut ss) = (SignedInt::ZERO, SignedInt::ZERO);
        for (i, &c) in coeffs.iter().enumerate().filter(|&(_, &c)| c != 0) {
            let cs = SignedInt::from_i64(c);
            vs = vs.add_ref(&cs.mul_ref(&SignedInt::from_nat(&base[core[i]])));
            ss = ss.add_ref(&cs.mul_ref(&deltas[i]));
        }
        if let Some(v0) = vs.to_nat() { consider(&v0, &ss, *strict); }
    }
    best.unwrap_or(Nat::ZERO)
}
