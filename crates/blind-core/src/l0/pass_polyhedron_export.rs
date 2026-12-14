//! Lean 4 core (zero-`axiom`, zero-`sorry`, zero-Mathlib) and pure-`LIA` SMT-LIB2
//! formal proof exporters for Axiom 16 (`PassLinearInvariantCert`).

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::pass_polyhedron::{parse_signed_dec, PassLinearIneq, PassLinearInvariantCert};
use crate::lean4_export::common::{
    and_omega_strict, emit_linear_step_branch, emit_prefix_pos_full, fmt_nat_lin_cmp,
};
use crate::smt2_export::common::{fmt_and, fmt_linexpr_const};
use crate::smt2_export::{emit_inductive_smt2_module, SmtInvariantSpec};

/// Emit a complete zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 proof body matching
/// `lean4_export/mod.rs` (`def Inv`, `theorem inv_init`, `theorem inv_step`, `theorem inv_pos`,
/// and `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0`).
#[must_use]
pub fn emit_lean4_pass_linear_body(
    ops: &[CompactOp],
    width: usize,
    _initial: &[Nat],
    sv: usize,
    cert: &PassLinearInvariantCert,
) -> String {
    let (mut s, tr, n_ineqs) = (
        String::with_capacity(4096),
        cert.prefix_steps,
        cert.inequalities.len(),
    );
    if tr > 0 {
        let _ = writeln!(s, "def prefixSteps : Nat := {tr}\n");
        emit_prefix_pos_full(&mut s, sv, "prefixSteps");
    }
    let clauses: Vec<String> = cert
        .inequalities
        .iter()
        .map(|i| {
            let rhs_s = parse_signed_dec(&i.rhs).unwrap_or(SignedInt::ZERO);
            fmt_nat_lin_cmp("st", &i.coeffs, &rhs_s, ">=")
        })
        .collect();
    let _ = writeln!(
        s,
        "def Inv (st : State) : Prop :=\n  {}\n",
        if clauses.is_empty() {
            "True".into()
        } else {
            clauses.join(" ∧ ")
        }
    );
    if tr == 0 {
        let _ = writeln!(
            s,
            "theorem inv_init : Inv initState := by\n  simp only [Inv, initState]\n  {}\n",
            and_omega_strict(n_ineqs)
        );
    } else {
        let _ = writeln!(s, "theorem inv_init : Inv (runSteps prefixSteps initState) := by\n  unfold Inv\n  decide\n");
    }
    let _ = writeln!(s, "theorem inv_step (st : State) (h : Inv st) : Inv (stepPass st) := by\n  simp only [Inv] at h\n  unfold stepPass");
    for i in 0..ops.len() {
        let _ = writeln!(
            s,
            "  generalize h{i} : stepOp{i} {} = s{}",
            if i == 0 { "st".into() } else { format!("s{i}") },
            i + 1
        );
    }
    let init_e: Vec<Vec<SignedInt>> = (0..width)
        .map(|v| {
            let mut r = vec![SignedInt::ZERO; width];
            r[v] = SignedInt::ONE;
            r
        })
        .collect();
    emit_linear_step_branch(&mut s, ops, width, 0, 0, &init_e, "Inv", n_ineqs, true, 2);
    let _ = writeln!(
        s,
        "\ntheorem inv_runSteps (t : Nat) (st : State) (h : Inv st) : Inv (runSteps t st) := by\n  \
           induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) (inv_step st h)\n\n\
         theorem inv_pos (st : State) (h : Inv st) : st.x{sv} > 0 := by\n  simp only [Inv] at h\n  omega\n\n\
         theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by"
    );
    if tr == 0 {
        let _ = writeln!(s, "  exact inv_pos _ (inv_runSteps t initState inv_init)");
    } else {
        let _ = writeln!(
            s,
            "  by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  \
             · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n    rw [ht, runSteps_add]\n    \
               exact inv_pos _ (inv_runSteps (t - prefixSteps) (runSteps prefixSteps initState) inv_init)"
        );
    }
    s
}

fn fmt_smt2_ineq(ineq: &PassLinearIneq) -> String {
    let lhs = fmt_linexpr_const(&ineq.coeffs, 0);
    let rhs = ineq
        .rhs
        .strip_prefix('-')
        .map_or_else(|| ineq.rhs.clone(), |r| format!("(- {r})"));
    format!("(>= {lhs} {rhs})")
}

pub(crate) fn build_pass_linear_smt2_spec(cert: &PassLinearInvariantCert) -> SmtInvariantSpec {
    let clauses: Vec<String> = cert.inequalities.iter().map(fmt_smt2_ineq).collect();
    SmtInvariantSpec {
        axiom_label: format!(
            "PassLinearInvariant(prefix={}, ineqs={}, active_branches={})",
            cert.prefix_steps,
            cert.inequalities.len(),
            cert.active_branches
        ),
        prefix_steps: cert.prefix_steps,
        stride: 1,
        inv_body: fmt_and(&clauses),
        extra_defs: Vec::new(),
    }
}

/// Emit a complete, runnable pure-`LIA` SMT-LIB2 proof script matching `smt2_export.rs`
/// (3 VCs: Base/Prefix, Inductive Step, Safety — all expected `unsat`).
#[must_use]
pub fn emit_smt2_pass_linear_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    cert: &PassLinearInvariantCert,
) -> String {
    emit_inductive_smt2_module(
        ops,
        width,
        initial,
        sv,
        None,
        &build_pass_linear_smt2_spec(cert),
    )
}
