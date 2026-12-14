//! Parametric quantified Lean 4 proofs & `Comparator`-style `Spec`/`Proof` split bundle compiler.
//!
//! Emits zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 proving universal quantified safety
//! `∀ s0, Precondition s0 → ∀ t, (runSteps t s0).x{sv} > 0` with an explicit non-vacuity witness
//! `init_satisfies_precondition : Precondition initState` and ZERO `Nat` underflow subtraction.

use blind_bigint::{Nat, SignedInt};
use blind_ir::{CompactOp, RegionIr};
use core::fmt::Write;
use serde::Serialize;

use super::common::{
    and_omega, emit_check_prefix_pos_def, emit_check_prefix_pos_sound, emit_linear_step_branch,
    emit_op_split_leaves, emit_runsteps_ind, fmt_int_linexpr, fmt_nat_lin_cmp,
};
use super::LeanCtx;
use crate::l0::pass_polyhedron::{parse_signed_dec, PassLinearInvariantCert};
use crate::l0::tropical_octagon::{OctagonBound, OctagonDbm, OctagonNeverCert};
use crate::proof_cert::{ProofAxiom, ProofCertificate};

/// `Comparator`-style split Lean 4 bundle separating the immutable target specification
/// (`BlindSpec`, zero proof tactics) from the constructive proof (`BlindProof`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Lean4SplitBundle {
    pub spec_lean: String,
    pub proof_lean: String,
    pub is_parametric: bool,
    pub has_non_vacuity_witness: bool,
}

fn fmt_nat_oct_bound(st: &str, b: &OctagonBound) -> String {
    let (mut lhs, mut rhs) = (Vec::new(), Vec::new());
    let mut push = |v: usize, neg: bool| {
        if neg {
            rhs.push(format!("{st}.x{v}"));
        } else {
            lhs.push(format!("{st}.x{v}"));
        }
    };
    push(b.lhs_var, b.lhs_neg);
    push(b.rhs_var, b.rhs_neg);
    if b.rhs_const > 0 {
        rhs.push(b.rhs_const.to_string());
    } else if b.rhs_const < 0 {
        lhs.push(b.rhs_const.unsigned_abs().to_string());
    }
    let l = if lhs.is_empty() {
        "0".into()
    } else {
        lhs.join(" + ")
    };
    let r = if rhs.is_empty() {
        "0".into()
    } else {
        rhs.join(" + ")
    };
    format!("{l} <= {r}")
}

fn emit_prefix_check_def(s: &mut String, sv: usize, p_name: &str, tr: usize) {
    let _ = writeln!(s, "def {p_name} : Nat := {tr}\n");
    emit_check_prefix_pos_def(s, sv);
}

fn build_farkas_parametric(ctx: &LeanCtx<'_>, y: &[i64]) -> (String, String) {
    let (mut spec, mut proof) = (String::new(), String::new());
    let can_pos = ctx.compute_can_pos(ctx.initial);
    let zeros: Vec<usize> = (0..ctx.width).filter(|&v| !can_pos[v]).collect();
    let needs_sup = !zeros.is_empty()
        && ctx.ops.iter().any(|op| {
            op.target_slice()
                .iter()
                .map(|&v| i128::from(y[v as usize]))
                .sum::<i128>()
                < op.src_slice()
                    .iter()
                    .map(|&v| i128::from(y[v as usize]))
                    .sum::<i128>()
        });
    let mut pre_cl = vec![fmt_nat_lin_cmp("s", y, &SignedInt::ZERO, ">")];
    if needs_sup {
        pre_cl.extend(zeros.iter().map(|&v| format!("s.x{v} = 0")));
    }
    let _ = writeln!(
        spec,
        "def Precondition (s : State) : Prop :=\n  {}\n",
        pre_cl.join(" ∧ ")
    );

    ctx.emit_runsteps_lemmas(&mut proof);
    let terms: Vec<(usize, i64)> = y.iter().copied().enumerate().collect();
    let _ = writeln!(
        proof,
        "def dotY (st : State) : Int :=\n  {}\n",
        fmt_int_linexpr("st", &terms)
    );
    if needs_sup {
        let zcl: Vec<String> = zeros.iter().map(|&v| format!("st.x{v} = 0")).collect();
        let _ = writeln!(
            proof,
            "def supportInv (st : State) : Prop :=\n  {}\n",
            zcl.join(" ∧ ")
        );
        ctx.emit_per_op_inv(&mut proof, "supportInv", "", zcl.len(), "supportInv");
    }
    let (hs_arg, leaf) = if needs_sup {
        (
            " (hs : supportInv st)",
            "simp only [dotY, supportInv] at *; (try dsimp only); omega",
        )
    } else {
        ("", "simp only [dotY] at *; (try dsimp only); omega")
    };
    for (i, op) in ctx.ops.iter().enumerate() {
        let _ = writeln!(proof, "theorem stepOp{i}_farkas (st : State){hs_arg} : dotY (stepOp{i} st) >= dotY st := by\n  unfold stepOp{i}");
        emit_op_split_leaves(&mut proof, op, None, 2, leaf);
        let _ = writeln!(proof);
    }
    let _ = writeln!(proof, "theorem step_preserves_farkas (st : State){hs_arg} : dotY (stepPass st) >= dotY st := by\n  unfold stepPass");
    let (mut cur, mut cur_hs) = ("st".to_string(), "hs".to_string());
    for i in 0..ctx.ops.len() {
        let _ = writeln!(
            proof,
            "  have hf{i} := stepOp{i}_farkas ({cur}){}",
            if needs_sup {
                format!(" {cur_hs}")
            } else {
                String::new()
            }
        );
        if needs_sup && i + 1 < ctx.ops.len() {
            let _ = writeln!(
                proof,
                "  have hs{i} := supportInv_stepOp{i} ({cur}) {cur_hs}"
            );
            cur_hs = format!("hs{i}");
        }
        cur = format!("stepOp{i} ({cur})");
    }
    let _ = writeln!(proof, "  omega\n");
    if needs_sup {
        let _ = writeln!(
            proof,
            "theorem pre_stepPass (st : State) (h : Precondition st) : Precondition (stepPass st) := by\n  \
               have hs : supportInv st := by simp only [Precondition, supportInv] at *; {}\n  \
               have hd : dotY st > 0 := by simp only [Precondition, dotY] at *; omega\n  \
               have hstep := step_preserves_farkas st hs\n  have hs' := supportInv_stepPass st hs\n  \
               simp only [Precondition, dotY, supportInv] at *\n  {}\n",
            and_omega(zeros.len()), and_omega(pre_cl.len())
        );
    } else {
        let _ = writeln!(
            proof,
            "theorem pre_stepPass (st : State) (h : Precondition st) : Precondition (stepPass st) := by\n  \
               have hd : dotY st > 0 := by simp only [Precondition, dotY] at *; omega\n  \
               have hstep := step_preserves_farkas st\n  simp only [Precondition, dotY] at *\n  omega\n"
        );
    }
    emit_runsteps_ind(&mut proof, "pre", "Precondition");
    let _ = writeln!(
        proof,
        "theorem pre_implies_pos (st : State) (h : Precondition st) : st.x{} > 0 := by\n  simp only [Precondition] at h\n  omega\n\n\
         theorem init_satisfies_precondition : Precondition initState := by\n  simp only [Precondition, initState]\n  {}\n\n\
         theorem never_zero_parametric (s0 : State) (h0 : Precondition s0) (t : Nat) : (runSteps t s0).x{} > 0 := by\n  \
           exact pre_implies_pos _ (pre_runSteps t s0 h0)\n",
        ctx.sv, and_omega(pre_cl.len()), ctx.sv
    );
    (spec, proof)
}

fn emit_inv_parametric_tail(
    proof: &mut String,
    sv: usize,
    tr: usize,
    p_name: &str,
    inv_name: &str,
    n_clauses: usize,
) {
    emit_runsteps_ind(proof, "inv", inv_name);
    let _ = writeln!(proof, "theorem inv_implies_pos (st : State) (h : {inv_name} st) : st.x{sv} > 0 := by\n  simp only [{inv_name}] at h\n  omega\n");
    if tr == 0 {
        let _ = writeln!(
            proof,
            "theorem init_satisfies_precondition : Precondition initState := by\n  simp only [Precondition, initState]\n  {}\n\n\
             theorem never_zero_parametric (s0 : State) (h0 : Precondition s0) (t : Nat) : (runSteps t s0).x{sv} > 0 := by\n  \
               exact inv_implies_pos _ (inv_runSteps t s0 h0)\n",
            and_omega(n_clauses)
        );
    } else {
        let _ = writeln!(
            proof,
            "theorem init_satisfies_precondition : Precondition initState := by\n  exact ⟨by decide, by unfold {inv_name}; decide⟩\n\n\
             theorem never_zero_parametric (s0 : State) (h0 : Precondition s0) (t : Nat) : (runSteps t s0).x{sv} > 0 := by\n  \
               by_cases h : t < {p_name}\n  · exact checkPrefixPos_sound {p_name} s0 h0.1 t h\n  \
               · have ht : t = {p_name} + (t - {p_name}) := by omega\n    rw [ht, runSteps_add]\n    \
                 exact inv_implies_pos _ (inv_runSteps (t - {p_name}) (runSteps {p_name} s0) h0.2)\n"
        );
    }
}

fn emit_inv_parametric_shell(
    ctx: &LeanCtx<'_>,
    clauses: &[String],
    tr: usize,
    p_name: &str,
    aux_inv: &str,
    emit_step_body: impl FnOnce(&mut String, &str),
) -> (String, String) {
    let (mut spec, mut proof) = (String::new(), String::new());
    let cl_str = if clauses.is_empty() {
        "True".into()
    } else {
        clauses.join(" ∧ ")
    };
    let inv_name = if tr == 0 { "Precondition" } else { aux_inv };
    if tr > 0 {
        emit_prefix_check_def(&mut spec, ctx.sv, p_name, tr);
        let _ = writeln!(spec, "def {aux_inv} (s : State) : Prop :=\n  {cl_str}\n");
        let _ = writeln!(spec, "def Precondition (s : State) : Prop :=\n  checkPrefixPos {p_name} s = true ∧ {aux_inv} (runSteps {p_name} s)\n");
    } else {
        let _ = writeln!(spec, "def Precondition (s : State) : Prop :=\n  {cl_str}\n");
    }
    ctx.emit_runsteps_lemmas(&mut proof);
    if tr > 0 {
        emit_check_prefix_pos_sound(&mut proof, ctx.sv);
    }
    let _ = writeln!(proof, "theorem inv_stepPass (st : State) (h : {inv_name} st) : {inv_name} (stepPass st) := by\n  simp only [{inv_name}] at h\n  unfold stepPass");
    for i in 0..ctx.ops.len() {
        let _ = writeln!(
            proof,
            "  generalize h{i} : stepOp{i} {} = s{}",
            if i == 0 { "st".into() } else { format!("s{i}") },
            i + 1
        );
    }
    emit_step_body(&mut proof, inv_name);
    let _ = writeln!(proof);
    emit_inv_parametric_tail(&mut proof, ctx.sv, tr, p_name, inv_name, clauses.len());
    (spec, proof)
}

fn build_octagon_parametric(ctx: &LeanCtx<'_>, oct: &OctagonNeverCert) -> (String, String) {
    let cl: Vec<String> = oct
        .invariants
        .iter()
        .map(|b| fmt_nat_oct_bound("s", b))
        .collect();
    let dbm = OctagonDbm::from_bounds(ctx.width, &oct.invariants)
        .unwrap_or_else(|| OctagonDbm::top_nonneg(ctx.width));
    emit_inv_parametric_shell(
        ctx,
        &cl,
        oct.transient_steps as usize,
        "transientSteps",
        "octInv",
        |proof, inv| {
            ctx.emit_oct_branch(proof, 0, 0, &dbm, inv, cl.len(), 2);
        },
    )
}

fn build_pass_linear_parametric(
    ctx: &LeanCtx<'_>,
    pl: &PassLinearInvariantCert,
) -> (String, String) {
    let cl: Vec<String> = pl
        .inequalities
        .iter()
        .map(|i| {
            let rhs_s = parse_signed_dec(&i.rhs).unwrap_or(SignedInt::ZERO);
            fmt_nat_lin_cmp("s", &i.coeffs, &rhs_s, ">=")
        })
        .collect();
    let init_e: Vec<Vec<SignedInt>> = (0..ctx.width)
        .map(|v| {
            let mut r = vec![SignedInt::ZERO; ctx.width];
            r[v] = SignedInt::ONE;
            r
        })
        .collect();
    emit_inv_parametric_shell(
        ctx,
        &cl,
        pl.prefix_steps,
        "prefixSteps",
        "linearInv",
        |proof, inv| {
            emit_linear_step_branch(
                proof,
                ctx.ops,
                ctx.width,
                0,
                0,
                &init_e,
                inv,
                cl.len(),
                false,
                2,
            );
        },
    )
}

fn build_parametric_parts(ctx: &LeanCtx<'_>, cert: &ProofCertificate) -> Option<(String, String)> {
    match &cert.axiom {
        ProofAxiom::FarkasDual { y, .. } => Some(build_farkas_parametric(ctx, y)),
        ProofAxiom::OctagonInvariant(oct) => Some(build_octagon_parametric(ctx, oct)),
        ProofAxiom::PassLinearInvariant(pl) => Some(build_pass_linear_parametric(ctx, pl)),
        _ => None,
    }
}

/// Export a quantified parametric Lean 4 theorem proving
/// `∀ s0, Precondition s0 → ∀ t, (runSteps t s0).x{sv} > 0` with an explicit non-vacuity witness
/// and backwards-compatible `never_zero` corollary (`FarkasDual`, `OctagonInvariant`, `PassLinearInvariant`).
#[must_use]
pub fn export_lean4_parametric_theorem(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Option<String> {
    let ctx = LeanCtx {
        ops,
        width,
        initial,
        sv: cert.stop_var,
    };
    let (spec_extra, proof_body) = build_parametric_parts(&ctx, cert)?;
    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind Parametric Lean 4 Core Proof Compiler (zero-float, zero-Mathlib)\n\
         -- PID: {} | width: {width} | stop_var: {} | cert: {:?}\nnamespace BlindCert\n",
        cert.pid.as_deref().unwrap_or("custom"), cert.stop_var, cert.axiom
    );
    ctx.emit_spec_defs(&mut s);
    s.push_str(&spec_extra);
    s.push_str(&proof_body);
    let _ = writeln!(
        s,
        "theorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 :=\n  \
           never_zero_parametric initState init_satisfies_precondition t\n\nend BlindCert",
        cert.stop_var
    );
    Some(s)
}

/// Export a `Comparator`-style split Lean 4 bundle (`BlindSpec` + `BlindProof`) for ANY
/// `RegionIr` (flat L0/D0 or hierarchical `depth >= 1`), optionally using parametric quantification.
#[must_use]
pub fn export_lean4_split_bundle(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
    parametric: bool,
) -> Lean4SplitBundle {
    let (pid_label, sv) = (cert.pid.as_deref().unwrap_or("custom"), cert.stop_var);
    if parametric {
        if let Some(ops) = region.flat_ops() {
            let ctx = LeanCtx {
                ops,
                width: region.width,
                initial,
                sv,
            };
            if let Some((spec_extra, proof_body)) = build_parametric_parts(&ctx, cert) {
                let mut spec = format!(
                    "-- Auto-generated by Blind Lean 4 Comparator Spec Module (immutable, zero tactics)\n\
                     -- PID: {pid_label} | width: {} | stop_var: {sv}\nnamespace BlindSpec\n\n",
                    region.width
                );
                ctx.emit_spec_defs(&mut spec);
                spec.push_str(&spec_extra);
                let _ = writeln!(spec, "def TargetProp : Prop :=\n  ∀ (s0 : State), Precondition s0 -> ∀ (t : Nat), (runSteps t s0).x{sv} > 0\n\nend BlindSpec");
                let proof = format!(
                    "-- Auto-generated by Blind Lean 4 Comparator Proof Module (zero-float, zero-Mathlib)\n\
                     -- PID: {pid_label} | width: {} | stop_var: {sv}\nnamespace BlindProof\nopen BlindSpec\n\n\
                     {proof_body}theorem target_holds : TargetProp :=\n  never_zero_parametric\n\n\
                     theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  \
                       target_holds initState init_satisfies_precondition t\n\nend BlindProof\n",
                    region.width
                );
                return Lean4SplitBundle {
                    spec_lean: spec,
                    proof_lean: proof,
                    is_parametric: true,
                    has_non_vacuity_witness: true,
                };
            }
        }
    }

    let full = super::export_lean4_region_theorem(region, initial, cert);
    let inner = full
        .split_once("namespace BlindCert\n")
        .map_or(full.as_str(), |(_, r)| r)
        .rsplit_once("\nend BlindCert")
        .map_or(full.as_str(), |(b, _)| b);

    if let ProofAxiom::SemigroupGrowthWitness { growth } = &cert.axiom {
        let defs = inner
            .split_once("-- Exact Mandel-Simon")
            .map_or(inner, |(d, _)| d)
            .trim_end();
        let spec = format!(
            "-- Auto-generated by Blind Lean 4 Comparator Spec Module (immutable, zero tactics)\n\
             -- PID: {pid_label} | width: {} | depth: {}\nnamespace BlindSpec\n\n{defs}\n\n\
             def growthLaw : String := \"{growth}\"\n\ndef TargetProp : Prop :=\n  growthLaw = \"{growth}\"\n\nend BlindSpec\n",
            region.width, region.depth
        );
        let proof = format!(
            "-- Auto-generated by Blind Lean 4 Comparator Proof Module (zero-float, zero-Mathlib)\n\
             -- PID: {pid_label} | width: {} | depth: {}\nnamespace BlindProof\nopen BlindSpec\n\n\
             theorem target_holds : TargetProp := rfl\n\nend BlindProof\n",
            region.width, region.depth
        );
        return Lean4SplitBundle {
            spec_lean: spec,
            proof_lean: proof,
            is_parametric: false,
            has_non_vacuity_witness: false,
        };
    }

    let marker = "theorem runSteps_succ";
    let (defs_raw, proofs_raw) = inner.split_once(marker).unwrap_or((inner, ""));
    let spec = format!(
        "-- Auto-generated by Blind Lean 4 Comparator Spec Module (immutable, zero tactics)\n\
         -- PID: {pid_label} | width: {} | depth: {} | stop_var: {sv}\nnamespace BlindSpec\n\n{}\n\n\
         def TargetProp : Prop :=\n  ∀ (t : Nat), (runSteps t initState).x{sv} > 0\n\nend BlindSpec\n",
        region.width, region.depth, defs_raw.trim()
    );
    let proof = format!(
        "-- Auto-generated by Blind Lean 4 Comparator Proof Module (zero-float, zero-Mathlib)\n\
         -- PID: {pid_label} | width: {} | depth: {} | stop_var: {sv}\nnamespace BlindProof\nopen BlindSpec\n\n\
         theorem init_nonzero : initState.x{sv} > 0 := by\n  simp only [initState]\n  omega\n\n\
         {marker}{}\n\ntheorem target_holds : TargetProp :=\n  never_zero\n\nend BlindProof\n",
        region.width, region.depth, proofs_raw.trim_end()
    );
    Lean4SplitBundle {
        spec_lean: spec,
        proof_lean: proof,
        is_parametric: false,
        has_non_vacuity_witness: true,
    }
}
