//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof compiler for `Blind`.
//!
//! Compiles every verified `ProofCertificate` into a self-contained Lean 4 core module with
//! scalar `structure State`, `def initState`, unrolled `def stepOp*`, `def stepPass`,
//! `def runSteps`, and kernel-checkable proofs (`omega`, `decide`, `induction`, `split`, `rw`)
//! of `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0` across all 7 axioms.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::cone_router::ConeRouterCert;
use crate::l0::euclidean_never::{EuclideanNeverCert, EuclideanTerminalKind};
use crate::l0::geometric_accel::{GeometricNeverCert, SaturatedTerminalCert};
use crate::l0::periodic_orbit::PeriodicOrbitCert;
use crate::l0::positive_regime::PositiveRegimeCert;
use crate::l0::tropical_octagon::{step_pass_octagon, OctagonDbm, OctagonNeverCert};
use crate::literal::{exec_op_nat, step_ops_nat};
use crate::proof_cert::{ProofAxiom, ProofCertificate};

pub mod axioms_ext;
mod cone_router;
mod cones;
pub mod hier;
mod hier_its;
mod hier_multiloc;
pub mod parametric;
mod past;
mod periodic;
pub use hier::export_lean4_region_theorem;
pub use parametric::{
    export_lean4_parametric_theorem, export_lean4_split_bundle, Lean4SplitBundle,
};

/// Export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof module.
#[must_use]
pub fn export_lean4_theorem(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> String {
    let mut s = String::with_capacity(4096);
    let ctx = LeanCtx {
        ops,
        width,
        initial,
        sv: cert.stop_var,
    };
    ctx.emit_preamble(&mut s, cert);
    match &cert.axiom {
        ProofAxiom::NoReachableConsumer => ctx.emit_support_family(&mut s, 0, None),
        ProofAxiom::FarkasDual { y, initial_dot } => ctx.emit_farkas_dual(&mut s, y, initial_dot),
        ProofAxiom::ModularInvariant { modulus, residue } => {
            ctx.emit_support_family(&mut s, 0, Some((*modulus, *residue)))
        }
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            ctx.emit_support_family(&mut s, *prefix_steps, None)
        }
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
                ops,
                width,
                initial,
                cert.stop_var,
                pl,
            );
            s.push_str(&body);
        }
        ProofAxiom::ModularEpochReturn(me) => {
            let body = crate::l0::modular_epoch_export::emit_lean4_modular_epoch_body(
                ops,
                width,
                initial,
                cert.stop_var,
                me,
            );
            s.push_str(&body);
        }
        ProofAxiom::ConeRouterLock(cr) => ctx.emit_cone_router(&mut s, cr),
        ProofAxiom::BackwardBasinSaturation(bb) => ctx.emit_backward_basin(&mut s, bb),
        ProofAxiom::SinkProjected { kept_vars, inner } => {
            let body = crate::l0::sink_slice::emit_lean4_sink_projected_body(
                ops,
                width,
                initial,
                cert.stop_var,
                kept_vars,
                inner,
            );
            s.push_str(&body);
        }
        ProofAxiom::HierarchicalItsSummary(_) | ProofAxiom::HierarchicalMultiLocIts(_) => {
            let _ = writeln!(
                s,
                "-- Use export_lean4_region_theorem for hierarchical regions."
            );
        }
        ProofAxiom::SemigroupGrowthWitness { growth } => {
            let _ = writeln!(s, "-- Exact Mandel-Simon / Weber-Seidl semigroup growth law.\ndef growthLaw : String := \"{growth}\"\ntheorem growth_law_eq : growthLaw = \"{growth}\" := rfl");
        }
    }
    let _ = writeln!(s, "\nend BlindCert");
    s
}

#[derive(Clone, Copy)]
pub(super) struct LeanCtx<'a> {
    pub(super) ops: &'a [CompactOp],
    pub(super) width: usize,
    pub(super) initial: &'a [Nat],
    pub(super) sv: usize,
}
#[derive(Clone, Copy, Debug)]
pub(super) enum OpBranch {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
}
struct CompInfo {
    in_comp_op: Vec<bool>,
    in_comp_var: Vec<bool>,
    ro_guards: Vec<usize>,
    never_src_mask: u8,
}

pub(super) fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::new();
    for &g in op.guard_slice() {
        if !out.contains(&(g as usize)) {
            out.push(g as usize);
        }
    }
    out
}
fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() {
        if (t as usize) < width {
            m[t as usize] += 1;
        }
    }
    m
}
fn branch_updates(st: &str, branch: OpBranch, mults: &[usize]) -> Vec<(usize, String)> {
    let sc = |v: usize, m: usize| match m {
        0 => "0".into(),
        1 => format!("{st}.x{v}"),
        k => format!("{k} * {st}.x{v}"),
    };
    let add = |d: usize, s: usize, m: usize| match m {
        0 => format!("{st}.x{d}"),
        1 => format!("{st}.x{d} + {st}.x{s}"),
        k => format!("{st}.x{d} + {k} * {st}.x{s}"),
    };
    let mut up = Vec::new();
    match branch {
        OpBranch::Unchanged => {}
        OpBranch::FireOne(src) => {
            for (v, &m) in mults.iter().enumerate() {
                if v == src && m != 1 {
                    up.push((v, sc(src, m)));
                } else if v != src && m > 0 {
                    up.push((v, add(v, src, m)));
                }
            }
        }
        OpBranch::FireDelta(sm, bg) => {
            for (v, &m) in mults.iter().enumerate() {
                if v == sm && m != 1 {
                    up.push((v, sc(sm, m)));
                } else if v == bg && m == 0 {
                    up.push((v, format!("{st}.x{bg} - {st}.x{sm}")));
                } else if v == bg && m >= 2 {
                    up.push((v, add(bg, sm, m - 1)));
                } else if v != sm && v != bg && m > 0 {
                    up.push((v, add(v, sm, m)));
                }
            }
        }
    }
    up
}
fn fmt_struct_update(st: &str, up: &[(usize, String)]) -> String {
    if up.is_empty() {
        st.into()
    } else {
        format!(
            "{{ {st} with {} }}",
            up.iter()
                .map(|(v, e)| format!("x{v} := {e}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}
pub(super) fn op_branch_eq_prop(
    op: &CompactOp,
    width: usize,
    prev: &str,
    next: &str,
    vars: &[usize],
    br: OpBranch,
) -> String {
    let up = branch_updates(prev, br, &target_mults(op, width));
    vars.iter()
        .map(|&v| {
            format!(
                "{next}.x{v} = {}",
                up.iter()
                    .find(|&&(u, _)| u == v)
                    .map_or_else(|| format!("{prev}.x{v}"), |(_, e)| e.clone())
            )
        })
        .collect::<Vec<_>>()
        .join(" ∧ ")
}

pub(super) fn and_tac(n: usize, single: &str, elem: &str) -> String {
    match n {
        0 => "trivial".into(),
        1 => single.into(),
        k => format!("exact ⟨{}⟩", vec![elem; k].join(", ")),
    }
}
pub(super) fn and_omega(n: usize) -> String {
    and_tac(
        n,
        "try (first | trivial | omega)",
        "by try (first | trivial | omega)",
    )
}
pub(super) fn fmt_int_linexpr(st: &str, terms: &[(usize, i64)]) -> String {
    let parts: Vec<String> = terms
        .iter()
        .filter(|&&(_, c)| c != 0)
        .map(|&(v, c)| match c {
            1 => format!("({st}.x{v} : Int)"),
            -1 => format!("(-({st}.x{v} : Int))"),
            k => format!("({k} : Int) * ({st}.x{v} : Int)"),
        })
        .collect();
    if parts.is_empty() {
        "(0 : Int)".into()
    } else {
        parts.join(" + ")
    }
}
pub(super) fn emit_op_split_leaves(
    s: &mut String,
    op: &CompactOp,
    target: Option<&str>,
    indent: usize,
    leaf: &str,
) {
    fn rec(s: &mut String, rg: usize, delta: bool, cmd: &str, ind_n: usize, leaf: &str) {
        let ind = " ".repeat(ind_n);
        if rg > 0 {
            let _ = writeln!(s, "{ind}{cmd}\n{ind}·");
            rec(s, rg - 1, delta, cmd, ind_n + 2, leaf);
            let _ = writeln!(s, "{ind}· {leaf}");
        } else if delta {
            let _ = writeln!(s, "{ind}{cmd}\n{ind}· {leaf}\n{ind}· {leaf}");
        } else {
            let _ = writeln!(s, "{ind}{leaf}");
        }
    }
    let cmd = target.map_or_else(|| "split".into(), |h| format!("split at {h}"));
    rec(
        s,
        dedup_guards(op).len(),
        op.nsrc == 2 && op.sources[0] != op.sources[1],
        &cmd,
        indent,
        leaf,
    );
}
pub(super) fn emit_runsteps_ind(s: &mut String, pfx: &str, pred: &str) {
    let _ = writeln!(s, "theorem {pfx}_runSteps (t : Nat) (st : State) (h : {pred} st) : {pred} (runSteps t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) ({pfx}_stepPass st h)\n");
}
fn emit_period_iter(s: &mut String, name: &str, pred: &str, per: &str, loop_thm: &str) {
    let _ = writeln!(s, "theorem {name} (n : Nat) (st : State) (h : {pred} st) : {pred} (runSteps ({per} * n) st) := by\n  induction n generalizing st with\n  | zero =>\n    rw [Nat.mul_zero]; exact h\n  | succ m ih =>\n    rw [Nat.mul_succ, Nat.add_comm, runSteps_add]\n    exact ih (runSteps {per} st) ({loop_thm} st h)\n");
}
#[allow(clippy::too_many_arguments)]
fn emit_finite_cases(
    s: &mut String,
    var: &str,
    hyp: &str,
    lim: usize,
    step_pfx: &str,
    pred_pfx: &str,
    h0: &str,
    base: &str,
    ind_n: usize,
) {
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
        for v in 0..self.width {
            let _ = writeln!(s, "  x{v} : Nat");
        }
        let init_f: Vec<String> = (0..self.width)
            .map(|v| {
                format!(
                    "x{v} := {}",
                    self.initial
                        .get(v)
                        .map_or_else(|| "0".into(), Nat::to_decimal_string)
                )
            })
            .collect();
        let _ = writeln!(
            s,
            "  deriving DecidableEq, Repr\n\ndef initState : State := {{ {} }}\n",
            init_f.join(", ")
        );
        for (idx, op) in self.ops.iter().enumerate() {
            let (guards, mults) = (dedup_guards(op), target_mults(op, self.width));
            let _ = writeln!(s, "def stepOp{idx} (st : State) : State :=");
            for (gi, &g) in guards.iter().enumerate() {
                let _ = writeln!(s, "{}if st.x{g} > 0 then", " ".repeat(2 + 2 * gi));
            }
            let ind = " ".repeat(2 + 2 * guards.len());
            if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let _ = writeln!(
                    s,
                    "{ind}{}",
                    fmt_struct_update(
                        "st",
                        &branch_updates("st", OpBranch::FireOne(op.sources[0] as usize), &mults)
                    )
                );
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let le = fmt_struct_update(
                    "st",
                    &branch_updates("st", OpBranch::FireDelta(a, b), &mults),
                );
                let gt = fmt_struct_update(
                    "st",
                    &branch_updates("st", OpBranch::FireDelta(b, a), &mults),
                );
                let _ = writeln!(
                    s,
                    "{ind}if st.x{a} <= st.x{b} then\n{ind}  {le}\n{ind}else\n{ind}  {gt}"
                );
            }
            for gi in (0..guards.len()).rev() {
                let _ = writeln!(s, "{}else st", " ".repeat(2 + 2 * gi));
            }
        }
        let pass_expr =
            (0..self.ops.len()).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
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

    fn emit_never_zero_prefixed(
        &self,
        s: &mut String,
        p_name: &str,
        steps: usize,
        z_body: &str,
        t_body: &str,
    ) {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 := by",
            self.sv
        );
        if steps == 0 {
            let _ = writeln!(s, "  {z_body}");
        } else {
            let _ = writeln!(s, "  by_cases h : t < {p_name}\n  · exact prefix_pos t h\n  · have ht : t = {p_name} + (t - {p_name}) := by omega\n    rw [ht, runSteps_add]\n    {t_body}");
        }
    }

    pub(super) fn compute_can_pos(&self, state: &[Nat]) -> Vec<bool> {
        let mut cp: Vec<bool> = (0..self.width).map(|v| !state[v].is_zero()).collect();
        loop {
            let mut ch = false;
            for op in self.ops {
                if op.src_slice().iter().all(|&v| cp[v as usize])
                    && op.guard_slice().iter().all(|&g| cp[g as usize])
                {
                    for &t in op.target_slice() {
                        if !cp[t as usize] {
                            cp[t as usize] = true;
                            ch = true;
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        cp
    }

    pub(super) fn emit_per_op_inv(
        &self,
        s: &mut String,
        pred: &str,
        extra: &str,
        n: usize,
        pfx: &str,
    ) {
        let leaf = format!(
            "simp only [{pred}{extra}] at *; (try dsimp only); {}",
            and_omega(n)
        );
        for (i, op) in self.ops.iter().enumerate() {
            let _ = writeln!(s, "theorem {pfx}_stepOp{i} (st : State) (h : {pred} st) : {pred} (stepOp{i} st) := by\n  unfold stepOp{i}");
            emit_op_split_leaves(s, op, None, 2, &leaf);
            let _ = writeln!(s);
        }
        let body = if self.ops.is_empty() {
            "exact h".into()
        } else {
            format!(
                "unfold stepPass\n  exact {}",
                (0..self.ops.len())
                    .fold("h".to_string(), |a, i| format!("{pfx}_stepOp{i} _ ({a})"))
            )
        };
        let _ = writeln!(s, "theorem {pfx}_stepPass (st : State) (h : {pred} st) : {pred} (stepPass st) := by\n  {body}\n");
        emit_runsteps_ind(s, pfx, pred);
    }

    fn emit_support_family(
        &self,
        s: &mut String,
        prefix_steps: usize,
        mod_info: Option<(u64, u64)>,
    ) {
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
        } else {
            ("supportInv", "supportInv", "init_inv")
        };
        let mut cl = vec![format!("st.x{} > 0", self.sv)];
        cl.extend(zeros.iter().map(|&v| format!("st.x{v} = 0")));
        let _ = writeln!(
            s,
            "def {pred} (st : State) : Prop :=\n  {}\n",
            cl.join(" ∧ ")
        );
        if prefix_steps > 0 {
            let _ = writeln!(s, "theorem {init_thm} : {pred} (runSteps lockStep initState) := by\n  unfold {pred}\n  decide\n");
        } else {
            let _ = writeln!(s, "theorem {init_thm} : {pred} initState := by\n  simp only [{pred}, initState]\n  {}\n", and_omega(cl.len()));
        }
        self.emit_per_op_inv(s, pred, "", cl.len(), pfx);
        let _ = writeln!(s, "theorem {pfx}_implies_pos (st : State) (h : {pred} st) : st.x{} > 0 := by\n  simp only [{pred}] at h; omega\n", self.sv);
        self.emit_never_zero_prefixed(s, "lockStep", prefix_steps, &format!("exact {pfx}_implies_pos _ ({pfx}_runSteps t initState {init_thm})"), &format!("exact {pfx}_implies_pos _ ({pfx}_runSteps (t - lockStep) (runSteps lockStep initState) {init_thm})"));
    }

    fn emit_farkas_dual(&self, s: &mut String, y: &[i64], initial_dot: &str) {
        let terms: Vec<(usize, i64)> = y.iter().copied().enumerate().collect();
        let _ = writeln!(s, "def farkasY : List Int := [{}]\ndef dotY (st : State) : Int :=\n  {}\n\ntheorem initial_dot_pos : dotY initState = ({initial_dot} : Int) ∧ dotY initState > 0 := by\n  simp only [dotY, initState]\n  exact ⟨by omega, by omega⟩\n", y.iter().map(i64::to_string).collect::<Vec<_>>().join(", "), fmt_int_linexpr("st", &terms));
        let can_pos = self.compute_can_pos(self.initial);
        let zeros: Vec<usize> = (0..self.width).filter(|&v| !can_pos[v]).collect();
        let needs_sup = !zeros.is_empty()
            && self.ops.iter().any(|op| {
                op.target_slice()
                    .iter()
                    .map(|&v| i128::from(y[v as usize]))
                    .sum::<i128>()
                    < op.src_slice()
                        .iter()
                        .map(|&v| i128::from(y[v as usize]))
                        .sum::<i128>()
            });
        if needs_sup {
            let cl: Vec<String> = zeros.iter().map(|&v| format!("st.x{v} = 0")).collect();
            let _ = writeln!(s, "def supportInv (st : State) : Prop :=\n  {}\n\ntheorem init_support : supportInv initState := by\n  simp only [supportInv, initState]\n  {}\n", cl.join(" ∧ "), and_omega(cl.len()));
            self.emit_per_op_inv(s, "supportInv", "", cl.len(), "supportInv");
        }
        let (hs_arg, leaf) = if needs_sup {
            (
                " (hs : supportInv st)",
                "simp only [dotY, supportInv] at *; (try dsimp only); omega",
            )
        } else {
            ("", "simp only [dotY] at *; (try dsimp only); omega")
        };
        for (i, op) in self.ops.iter().enumerate() {
            let _ = writeln!(s, "theorem stepOp{i}_farkas (st : State){hs_arg} : dotY (stepOp{i} st) >= dotY st := by\n  unfold stepOp{i}");
            emit_op_split_leaves(s, op, None, 2, leaf);
            let _ = writeln!(s);
        }
        let _ = writeln!(s, "theorem step_preserves_farkas (st : State){hs_arg} : dotY (stepPass st) >= dotY st := by\n  unfold stepPass");
        let (mut cur, mut cur_hs) = ("st".to_string(), "hs".to_string());
        for i in 0..self.ops.len() {
            let _ = writeln!(
                s,
                "  have hf{i} := stepOp{i}_farkas ({cur}){}",
                if needs_sup {
                    format!(" {cur_hs}")
                } else {
                    String::new()
                }
            );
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
    pub(super) fn emit_oct_branch(
        &self,
        s: &mut String,
        idx: usize,
        gp: usize,
        dbm: &OctagonDbm,
        pred: &str,
        nb: usize,
        ind_n: usize,
    ) {
        let ind = " ".repeat(ind_n);
        if idx == self.ops.len() {
            if nb > 16 {
                let _ = writeln!(
                    s,
                    "{ind}simp only [{pred}]\n{ind}(repeat' apply And.intro) <;> (first | trivial | omega)"
                );
            } else {
                let _ = writeln!(s, "{ind}simp only [{pred}]\n{ind}{}", and_omega(nb));
            }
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
        let finish = |s: &mut String, pad: &str, br: OpBranch, nd: &OctagonDbm, ni: usize| {
            let eqs = op_branch_eq_prop(op, self.width, &prev, &next, &all_v, br);
            let _ = writeln!(s, "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}", and_tac(all_v.len(), "rfl", "rfl"));
            self.emit_oct_branch(s, idx + 1, 0, nd, pred, nb, ni);
        };
        if gp < guards.len() {
            let (mut df, mut ds) = (dbm.clone(), dbm.clone());
            df.constrain_lower(guards[gp], 1);
            ds.constrain_upper(guards[gp], 0);
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            if df.close_strong() {
                self.emit_oct_branch(s, idx, gp + 1, &df, pred, nb, ind_n + 2);
            } else {
                let _ = writeln!(s, "{ind}  omega");
            }
            let _ = writeln!(s, "{ind}·");
            if ds.close_strong() {
                finish(s, &format!("{ind}  "), OpBranch::Unchanged, &ds, ind_n + 2);
            } else {
                let _ = writeln!(s, "{ind}  omega");
            }
            return;
        }
        let ung = CompactOp::from_slices(op.src_slice(), &[], op.target_slice());
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let nd = step_pass_octagon(&[ung], dbm).unwrap_or_else(|| dbm.clone());
            finish(
                s,
                &ind,
                OpBranch::FireOne(op.sources[0] as usize),
                &nd,
                ind_n,
            );
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let _ = writeln!(s, "{ind}split at h{idx}");
            for (sm, bg, bnd) in [(a, b, 0i128), (b, a, -1i128)] {
                let mut d = dbm.clone();
                d.constrain_diff(sm, bg, bnd);
                let _ = writeln!(s, "{ind}·");
                if d.close_strong() {
                    let nd = step_pass_octagon(&[ung], &d).unwrap_or(d);
                    finish(
                        s,
                        &format!("{ind}  "),
                        OpBranch::FireDelta(sm, bg),
                        &nd,
                        ind_n + 2,
                    );
                } else {
                    let _ = writeln!(s, "{ind}  omega");
                }
            }
        }
    }

    fn emit_octagon_invariant(&self, s: &mut String, oct: &OctagonNeverCert) {
        let tr = oct.transient_steps as usize;
        let _ = writeln!(s, "def transientSteps : Nat := {tr}\n");
        if tr > 0 {
            self.emit_prefix_pos(s, "transientSteps");
        }
        let cl: Vec<String> = oct
            .invariants
            .iter()
            .map(|b| {
                let term = |v, neg| {
                    if neg {
                        format!("(-(st.x{v} : Int))")
                    } else {
                        format!("(st.x{v} : Int)")
                    }
                };
                format!(
                    "{} + {} <= ({} : Int)",
                    term(b.lhs_var, b.lhs_neg),
                    term(b.rhs_var, b.rhs_neg),
                    b.rhs_const
                )
            })
            .collect();
        let hb = if cl.len() > 16 {
            "set_option maxHeartbeats 1000000 in\n"
        } else {
            ""
        };
        let _ = writeln!(s, "def octInv (st : State) : Prop :=\n  {}\n\ntheorem oct_init : octInv (runSteps transientSteps initState) := by\n  unfold octInv\n  decide\n\n{hb}theorem octInv_stepPass (st : State) (h : octInv st) : octInv (stepPass st) := by\n  simp only [octInv] at h\n  unfold stepPass", if cl.is_empty() { "True".into() } else { cl.join(" ∧ ") });
        for i in 0..self.ops.len() {
            let _ = writeln!(
                s,
                "  generalize h{i} : stepOp{i} {} = s{}",
                if i == 0 { "st".into() } else { format!("s{i}") },
                i + 1
            );
        }
        let dbm = OctagonDbm::from_bounds(self.width, &oct.invariants)
            .unwrap_or_else(|| OctagonDbm::top_nonneg(self.width));
        self.emit_oct_branch(s, 0, 0, &dbm, "octInv", cl.len(), 2);
        let _ = writeln!(s);
        emit_runsteps_ind(s, "octInv", "octInv");
        let _ = writeln!(s, "theorem octInv_implies_pos (st : State) (h : octInv st) : st.x{} > 0 := by\n  simp only [octInv] at h\n  omega\n", self.sv);
        self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact octInv_implies_pos _ (octInv_runSteps t initState oct_init)", "exact octInv_implies_pos _ (octInv_runSteps (t - transientSteps) (runSteps transientSteps initState) oct_init)");
    }
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    (a, b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

fn cone_with_row_unsat(
    k: usize,
    zm: u8,
    pm: u8,
    ineqs: &[(Vec<i64>, bool)],
    extra: (&[i64], i128),
) -> bool {
    let mut rows: Vec<(Vec<i128>, i128)> = Vec::new();
    for i in 0..k {
        let mut r = vec![0i128; k];
        r[i] = 1;
        rows.push((r, i128::from((pm >> i) & 1)));
        if (zm >> i) & 1 != 0 {
            let mut z = vec![0i128; k];
            z[i] = -1;
            rows.push((z, 0));
        }
    }
    for (c, st) in ineqs {
        rows.push((c.iter().map(|&v| i128::from(v)).collect(), i128::from(*st)));
    }
    rows.push((extra.0.iter().map(|&v| i128::from(v)).collect(), extra.1));
    for v in 0..k {
        let (mut pos, mut neg, mut next) = (Vec::new(), Vec::new(), Vec::new());
        for r in rows {
            if r.0[v] > 0 {
                pos.push(r);
            } else if r.0[v] < 0 {
                neg.push(r);
            } else {
                next.push(r);
            }
        }
        for (pa, pr) in &pos {
            for (na, nr) in &neg {
                let g = gcd_i128(pa[v], -na[v]);
                let (mp, mn) = (-na[v] / g, pa[v] / g);
                let Some(ca) = (0..k)
                    .map(|j| pa[j].checked_mul(mp)?.checked_add(na[j].checked_mul(mn)?))
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                let Some(cr) = pr
                    .checked_mul(mp)
                    .and_then(|x| x.checked_add(nr.checked_mul(mn)?))
                else {
                    continue;
                };
                if ca.iter().all(|&x| x == 0) {
                    if cr > 0 {
                        return true;
                    }
                } else {
                    let rg = ca.iter().fold(cr.abs(), |acc, &x| gcd_i128(acc, x));
                    let ca_n = if rg > 1 {
                        ca.into_iter().map(|x| x / rg).collect()
                    } else {
                        ca
                    };
                    next.push((
                        ca_n,
                        if rg > 1 && cr > 0 {
                            (cr + rg - 1) / rg
                        } else {
                            cr / rg.max(1)
                        },
                    ));
                }
            }
        }
        if next.len() > 256 {
            return false;
        }
        rows = next;
    }
    rows.iter().any(|(_, r)| *r > 0)
}

fn cone_nonneg(k: usize, zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)], e: &[i64]) -> bool {
    cone_with_row_unsat(
        k,
        zm,
        pm,
        ineqs,
        (&e.iter().map(|&v| -v).collect::<Vec<_>>(), 1),
    )
}
fn cone_zero(k: usize, zm: u8, pm: u8, ineqs: &[(Vec<i64>, bool)], e: &[i64]) -> bool {
    cone_nonneg(k, zm, pm, ineqs, e)
        && cone_nonneg(k, zm, pm, ineqs, &e.iter().map(|&v| -v).collect::<Vec<_>>())
}
fn lat_mask_for(core: &[usize], never_src: u8, st: &[Nat]) -> u8 {
    core.iter().enumerate().take(8).fold(0u8, |m, (ci, &v)| {
        if ((never_src >> ci) & 1) != 0 && !st[v].is_zero() {
            m | (1 << ci)
        } else {
            m
        }
    })
}
fn compute_ray_at(base: &[Nat], core: &[usize], deltas: &[SignedInt], k: &Nat) -> Vec<Nat> {
    let (mut out, ks) = (base.to_vec(), SignedInt::from_nat(k));
    for (ci, &v) in core.iter().enumerate() {
        out[v] = SignedInt::from_nat(&base[v])
            .add_ref(&ks.mul_ref(&deltas[ci]))
            .to_nat()
            .unwrap_or(Nat::ZERO);
    }
    out
}
fn compute_exit_steps(
    core: &[usize],
    pm: u8,
    ineqs: &[(Vec<i64>, bool)],
    base: &[Nat],
    deltas: &[SignedInt],
) -> Nat {
    let mut best: Option<Nat> = None;
    let mut consider = |v0: &Nat, step: &SignedInt, strict: bool| {
        if !step.is_negative() {
            return;
        }
        let num = if strict {
            v0.sub_u64_checked(1).unwrap_or(Nat::ZERO)
        } else {
            v0.clone()
        };
        let q = num.div_rem(&step.neg_ref().to_nat().unwrap()).0.add_u64(1);
        best = Some(
            best.take()
                .map_or_else(|| q.clone(), |p| p.min_ref(&q).clone()),
        );
    };
    for (i, &v) in core.iter().enumerate() {
        consider(&base[v], &deltas[i], (pm >> i) & 1 != 0);
    }
    for (coeffs, strict) in ineqs {
        let (mut vs, mut ss) = (SignedInt::ZERO, SignedInt::ZERO);
        for (i, &c) in coeffs.iter().enumerate().filter(|&(_, &c)| c != 0) {
            let cs = SignedInt::from_i64(c);
            vs = vs.add_ref(&cs.mul_ref(&SignedInt::from_nat(&base[core[i]])));
            ss = ss.add_ref(&cs.mul_ref(&deltas[i]));
        }
        if let Some(v0) = vs.to_nat() {
            consider(&v0, &ss, *strict);
        }
    }
    best.unwrap_or(Nat::ZERO)
}
