//! Pure-`(set-logic LIA)` SMT-LIB2 formal proof exporter for
//! `ProofAxiom::HierarchicalMultiLocIts(HierMultiLocCert)` (Wave 54B).
//!
//! Emits self-contained, zero-float LIA verification conditions checked `unsat` by `z3` / `cvc5`:
//! - `VC_init` (or `VC_prefix`): `Init => ML_Inv_0` (or exact hierarchical prefix unrolling =>
//!   `x_sv > 0 ∧ ML_Init ∧ ML_Inv_0`)
//! - `VC_rule_{rj}` (for every CFG edge `from_loc -> to_loc`):
//!   `ML_Inv_{from}(x) ∧ ML_Guard_{rj}(x) => ML_Inv_{to}(ML_Step_{rj}(x))`
//! - `VC_bad` (safety at `Outer`, `loc = 0`): `ML_Inv_0(x) ∧ (x_sv == 0)` is `unsat`.

use blind_bigint::Nat;
use blind_ir::RegionIr;
use blind_its::{
    verify_multiloc_cert, ItsConjunction, ItsLinIneq, ItsModGuard, MultiLocCert, MultiLocMode,
};
use core::fmt::Write;

use super::hier::{CompiledStep, UnrollTrace};
use super::{fmt_and, fmt_int, fmt_op, fmt_or, fmt_params, fmt_vars};
use crate::hierarchy::multiloc_prove::{lower_l1_to_multiloc_its, HierMultiLocCert};

fn smt_lin_terms(coeffs: &[i64], constant: i64) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (i, &c) in coeffs.iter().enumerate() {
        match c {
            0 => {}
            1 => parts.push(format!("x{i}")),
            -1 => parts.push(format!("(- x{i})")),
            k => parts.push(format!("(* {} x{i})", fmt_int(i128::from(k)))),
        }
    }
    if constant != 0 {
        parts.push(fmt_int(i128::from(constant)));
    }
    fmt_op("+", "0", &parts)
}

fn smt_ineq(iq: &ItsLinIneq) -> String {
    format!(
        "(<= {} {})",
        smt_lin_terms(&iq.coeffs, 0),
        fmt_int(i128::from(iq.rhs))
    )
}

fn smt_mod(mg: &ItsModGuard) -> String {
    format!(
        "(= (mod {} {}) {})",
        smt_lin_terms(&mg.coeffs, 0),
        fmt_int(i128::from(mg.modulus)),
        fmt_int(i128::from(mg.residue))
    )
}

fn smt_conj(conj: &ItsConjunction) -> String {
    let mut parts = Vec::with_capacity(conj.ineqs.len() + conj.mods.len());
    for iq in &conj.ineqs {
        parts.push(smt_ineq(iq));
    }
    for mg in &conj.mods {
        parts.push(smt_mod(mg));
    }
    fmt_and(&parts)
}

fn smt_inv_bodies(cert: &MultiLocCert) -> Option<Vec<String>> {
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { per_loc_inv } => {
            Some(per_loc_inv.iter().map(smt_conj).collect())
        }
        MultiLocCert::PerLocOctagon { per_loc_bounds } => Some(
            per_loc_bounds
                .iter()
                .map(|b| fmt_and(&b.iter().map(smt_ineq).collect::<Vec<_>>()))
                .collect(),
        ),
        MultiLocCert::PerLocModular {
            modulus,
            per_loc_expr,
            per_loc_residues,
        } => {
            let m_s = fmt_int(i128::from(*modulus));
            Some(
                per_loc_expr
                    .iter()
                    .zip(per_loc_residues.iter())
                    .map(|(expr, res)| {
                        let e_s = smt_lin_terms(&expr.coeffs, expr.constant);
                        let disj: Vec<String> = res
                            .iter()
                            .map(|&r| format!("(= (mod {e_s} {m_s}) {})", fmt_int(i128::from(r))))
                            .collect();
                        fmt_or(&disj)
                    })
                    .collect(),
            )
        }
        _ => None,
    }
}

pub(super) fn emit_smt2_hier_multiloc(
    s: &mut String,
    region: &RegionIr,
    root_steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    hml: &HierMultiLocCert,
) -> Option<()> {
    let width = region.width;
    let mut trace = UnrollTrace::new(width);
    let anchor = if hml.prefix_steps > 0 {
        trace
            .unroll_passes(root_steps, initial, hml.prefix_steps)
            .ok()?
    } else {
        initial.to_vec()
    };
    if anchor[sv].is_zero() {
        return None;
    }

    let lowered = lower_l1_to_multiloc_its(region, &anchor, sv)?;
    if !verify_multiloc_cert(&lowered.spec, &hml.multiloc_cert) {
        return None;
    }
    let MultiLocMode::Safety(query) = &lowered.spec.mode else {
        return None;
    };
    let its = &lowered.spec.its;
    let inv_bodies = smt_inv_bodies(&hml.multiloc_cert)?;
    if inv_bodies.len() != its.num_locs {
        return None;
    }

    let params = fmt_params(width);
    let x_vars = fmt_vars("x", width);

    let _ = writeln!(
        s,
        "; Lowered MultiLocIts CFG: {} locations (Outer=0, InCall/Post pairs={}), {} rules",
        its.num_locs,
        lowered.call_locs.len(),
        its.rules.len()
    );
    let _ = writeln!(
        s,
        "(define-fun ML_Init ({params}) Bool\n  {}\n)",
        smt_conj(&its.init_constraints)
    );
    for (rj, rule) in its.rules.iter().enumerate() {
        let _ = writeln!(
            s,
            "(define-fun ML_Guard_{rj} ({params}) Bool\n  {}\n)",
            smt_conj(&rule.full_guard())
        );
        for (i, expr) in rule.update.iter().enumerate() {
            let _ = writeln!(
                s,
                "(define-fun ML_Step_{rj}_{i} ({params}) Int {})",
                smt_lin_terms(&expr.coeffs, expr.constant)
            );
        }
    }
    for (loc, body) in inv_bodies.iter().enumerate() {
        let _ = writeln!(s, "(define-fun ML_Inv_{loc} ({params}) Bool\n  {body}\n)");
    }
    let _ = writeln!(
        s,
        "(define-fun ML_Bad ({params}) Bool\n  {}\n)\n",
        smt_conj(&query.full_bad_guard())
    );

    // VC1: Base / Prefix initiation at Outer (loc = 0).
    if hml.prefix_steps == 0 {
        let _ = writeln!(s, "; VC_init (Initiation at Outer loc 0)\n(push 1)");
        for v in 0..width {
            let _ = writeln!(s, "(declare-const x{v} Int)");
        }
        let _ = writeln!(
            s,
            "(assert (and (ML_Init {x_vars}) (not (ML_Inv_0 {x_vars}))))\n\
             (check-sat) ; expected: unsat\n(pop 1)\n"
        );
    } else {
        let p = hml.prefix_steps;
        let _ = writeln!(
            s,
            "; VC_prefix (Exact {p}-pass prefix safety + ML_Inv_0 entry)\n(push 1)"
        );
        for line in &trace.decls {
            let _ = writeln!(s, "{line}");
        }
        let mut goals: Vec<String> = (0..=p).map(|t| format!("(> p{t}_{sv} 0)")).collect();
        goals.extend(trace.call_checks);
        let p_vars = fmt_vars(&format!("p{p}_"), width);
        goals.push(format!("(ML_Init {p_vars})"));
        goals.push(format!("(ML_Inv_0 {p_vars})"));
        let _ = writeln!(
            s,
            "(assert (not {}))\n(check-sat) ; expected: unsat\n(pop 1)\n",
            fmt_and(&goals)
        );
    }

    // VC2: Per-edge inductiveness for every lowered CFG rule.
    for (rj, rule) in its.rules.iter().enumerate() {
        let next_args = (0..width)
            .map(|i| format!("(ML_Step_{rj}_{i} {x_vars})"))
            .collect::<Vec<_>>()
            .join(" ");
        let _ = writeln!(
            s,
            "; VC_rule_{rj} ({}: loc {} -> loc {})\n(push 1)",
            rule.label(rj),
            rule.from_loc,
            rule.to_loc
        );
        for v in 0..width {
            let _ = writeln!(s, "(declare-const x{v} Int)");
        }
        let _ = writeln!(
            s,
            "(assert (and (ML_Inv_{} {x_vars}) (ML_Guard_{rj} {x_vars}) (not (ML_Inv_{} {next_args}))))\n\
             (check-sat) ; expected: unsat\n(pop 1)\n",
            rule.from_loc, rule.to_loc
        );
    }

    // VC3: Safety exclusion at Outer (loc = 0).
    let _ = writeln!(
        s,
        "; VC_bad (Safety at Outer loc 0: x{sv} == 0 unreachable)\n(push 1)"
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let _ = writeln!(
        s,
        "(assert (and (ML_Inv_{} {x_vars}) (ML_Bad {x_vars})))\n\
         (check-sat) ; expected: unsat\n(pop 1)",
        query.bad_loc
    );

    Some(())
}
