//! Pure-`(set-logic LIA)` SMT-LIB2 formal proof exporter for
//! `ProofAxiom::HierarchicalItsSummary(HierItsSummaryCert)` (Wave 50).
//!
//! Emits self-contained, zero-float LIA verification conditions checked `unsat` by `z3` / `cvc5`:
//! - VC1 (Base / Prefix): `Init => Inv` (or exact hierarchical prefix unrolling => `x_sv > 0 ∧ Inv`)
//! - VC2_call_k (per active `CallNode`): exact 1-step body soundness of each `CallSummaryKind`
//! - VC3 (Inductive Step & Call Preconditions): `Inv(x) ∧ x >= 0 => CallPreconditions ∧ Inv(x')`
//! - VC4 (Safety): `Inv(x) ∧ x >= 0 => x_sv > 0`

use blind_bigint::Nat;
use blind_ir::RegionIr;
use blind_its::{ItsCert, ItsLinIneq, ItsModGuard};
use core::fmt::Write;

use super::common::{fmt_and, fmt_int, fmt_linexpr_const, fmt_or, fmt_params, fmt_vars};
use super::hier::{CompiledStep, UnrollTrace};
use crate::hierarchy::compositional_prove::{
    compute_body_must_zero, CallSummaryKind, DeadCallReason, HierItsSummaryCert, SingleStepMode,
};

fn smt_its_lin(coeffs: &[i64]) -> String {
    fmt_linexpr_const(coeffs, 0)
}

fn smt_its_inv_body(cert: &ItsCert) -> Option<String> {
    let fmt_eq = |eq: &ItsLinIneq| {
        format!(
            "(= {} {})",
            smt_its_lin(&eq.coeffs),
            fmt_int(i128::from(eq.rhs))
        )
    };
    let fmt_iq = |iq: &ItsLinIneq| {
        format!(
            "(<= {} {})",
            smt_its_lin(&iq.coeffs),
            fmt_int(i128::from(iq.rhs))
        )
    };
    let fmt_mg = |mg: &ItsModGuard| {
        format!(
            "(= (mod {} {}) {})",
            smt_its_lin(&mg.coeffs),
            fmt_int(i128::from(mg.modulus)),
            fmt_int(i128::from(mg.residue))
        )
    };
    let mut parts = Vec::new();
    match cert {
        ItsCert::Octagon { ineqs } => {
            for iq in ineqs {
                parts.push(fmt_iq(iq));
            }
        }
        ItsCert::FarkasPolyhedron { equalities, ineqs } => {
            for eq in equalities {
                parts.push(fmt_eq(eq));
            }
            for iq in ineqs {
                parts.push(fmt_iq(iq));
            }
        }
        ItsCert::ModularInvariant { congruences, ineqs } => {
            for mg in congruences {
                parts.push(fmt_mg(mg));
            }
            for iq in ineqs {
                parts.push(fmt_iq(iq));
            }
        }
        _ => return None,
    }
    Some(fmt_and(&parts))
}

fn emit_body_funs(s: &mut String, cid: usize, body: &[CompiledStep], width: usize, params: &str) {
    let ops: Vec<(usize, &[usize])> = body
        .iter()
        .filter_map(|stp| match stp {
            CompiledStep::Op { id, mod_vars, .. } => Some((*id, mod_vars.as_slice())),
            CompiledStep::Call { .. } => None,
        })
        .collect();
    for v in 0..width {
        let mut cur: Vec<String> = (0..width).map(|u| format!("x{u}")).collect();
        let mut expr = String::new();
        let mut opens = 0usize;
        for (i, &(oid, mv)) in ops.iter().enumerate() {
            if mv.is_empty() {
                continue;
            }
            let args = cur.join(" ");
            let binds: Vec<String> = mv
                .iter()
                .map(|&u| format!("(b{i}_{u} (stepOp_{oid}_{u} {args}))"))
                .collect();
            let _ = write!(expr, "(let ({}) ", binds.join(" "));
            opens += 1;
            for &u in mv {
                cur[u] = format!("b{i}_{u}");
            }
        }
        expr.push_str(&cur[v]);
        for _ in 0..opens {
            expr.push(')');
        }
        let _ = writeln!(s, "(define-fun stepBody_{cid}_{v} ({params}) Int {expr})");
    }
}

fn smt_add_scaled(base: &str, mul_expr: &str, delta: i64) -> String {
    match delta {
        0 => base.to_owned(),
        1 => format!("(+ {base} {mul_expr})"),
        -1 => format!("(- {base} {mul_expr})"),
        k if k > 0 => format!("(+ {base} (* {k} {mul_expr}))"),
        k => format!("(- {base} (* {} {mul_expr}))", k.unsigned_abs()),
    }
}

fn smt_add_const(base: &str, delta: i64) -> String {
    match delta {
        0 => base.to_owned(),
        k if k > 0 => format!("(+ {base} {k})"),
        k => format!("(- {base} {})", k.unsigned_abs()),
    }
}

fn smt_ring_phase(ring_vars: &[usize], f: impl Fn(usize) -> String) -> String {
    let terms: Vec<String> = ring_vars
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, &v)| {
            let e = f(v);
            if i == 1 {
                e
            } else {
                format!("(* {i} {e})")
            }
        })
        .collect();
    match terms.len() {
        0 => "0".into(),
        1 => terms[0].clone(),
        _ => format!("(+ {})", terms.join(" ")),
    }
}

fn emit_call_body_vc(
    s: &mut String,
    cid: usize,
    width: usize,
    guard: Option<usize>,
    body: &[CompiledStep],
    summary: &CallSummaryKind,
) {
    let x_vars = fmt_vars("x", width);
    let nonneg: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    match summary {
        CallSummaryKind::DeadCall { .. } => {}
        CallSummaryKind::SingleStepCall { mode } => {
            let body_ops: Vec<_> = body
                .iter()
                .filter_map(|stp| match stp {
                    CompiledStep::Op { op, .. } => Some(*op),
                    CompiledStep::Call { .. } => None,
                })
                .collect();
            let must_zero = compute_body_must_zero(&body_ops, width);
            let zs: Vec<usize> = (0..width).filter(|&v| must_zero[v]).collect();
            let _ = writeln!(
                s,
                "; VC2_call_{cid} (SingleStepCall Body Soundness)\n(push 1)"
            );
            for v in 0..width {
                let _ = writeln!(s, "(declare-const x{v} Int)");
            }
            let mut viols = Vec::new();
            match mode {
                SingleStepMode::IdempotentBody => {
                    for &z in &zs {
                        viols.push(format!("(not (= (stepBody_{cid}_{z} {x_vars}) 0))"));
                    }
                    let mut noop_pre: Vec<String> =
                        zs.iter().map(|&z| format!("(= x{z} 0)")).collect();
                    let diff_v: Vec<String> = (0..width)
                        .map(|v| format!("(not (= (stepBody_{cid}_{v} {x_vars}) x{v}))"))
                        .collect();
                    noop_pre.push(fmt_or(&diff_v));
                    viols.push(fmt_and(&noop_pre));
                    if let Some(gv) = guard {
                        viols.push(format!("(not (= (stepBody_{cid}_{gv} {x_vars}) x{gv}))"));
                    }
                }
                SingleStepMode::GuardClearedInOne { guard_var } => {
                    viols.push(format!("(not (= (stepBody_{cid}_{guard_var} {x_vars}) 0))"));
                }
            }
            let mut conj = nonneg;
            conj.push(fmt_or(&viols));
            let _ = writeln!(
                s,
                "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
                fmt_and(&conj)
            );
        }
        CallSummaryKind::AffineDrainCall(aff) => {
            let mut fixed_map = vec![None; width];
            for &(v, c) in &aff.fixed_vars {
                fixed_map[v] = Some(c);
            }
            let mut delta_map = vec![0i64; width];
            for &(v, d) in &aff.deltas {
                delta_map[v] = d;
            }
            let _ = writeln!(
                s,
                "; VC2_call_{cid} (AffineDrainCall 1-Step Body Soundness)\n(push 1)"
            );
            for v in 0..width {
                let _ = writeln!(s, "(declare-const x{v} Int)");
            }
            let mut conj = nonneg;
            for &(fv, fc) in &aff.fixed_vars {
                conj.push(format!("(= x{fv} {fc})"));
            }
            if let Some(gv) = guard {
                conj.push(format!("(> x{gv} 0)"));
            }
            let eqs: Vec<String> = (0..width)
                .map(|v| {
                    let exp = if let Some(c) = fixed_map[v] {
                        c.to_string()
                    } else {
                        smt_add_const(&format!("x{v}"), delta_map[v])
                    };
                    format!("(= (stepBody_{cid}_{v} {x_vars}) {exp})")
                })
                .collect();
            conj.push(format!("(not {})", fmt_and(&eqs)));
            let _ = writeln!(
                s,
                "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
                fmt_and(&conj)
            );
        }
        CallSummaryKind::DivModCall(dm) => {
            let (d, q, r, sv) = (
                dm.divisor,
                dm.quotient_var,
                dm.remainder_var,
                dm.complement_var,
            );
            let mut fixed_map = vec![None; width];
            for &(v, c) in &dm.fixed_vars {
                fixed_map[v] = Some(c);
            }
            let mut extra_map = vec![0i64; width];
            for &(v, ed) in &dm.extra_deltas {
                extra_map[v] = ed;
            }
            let _ = writeln!(
                s,
                "; VC2_call_{cid} (DivModCall 1-Step Euclidean Body Soundness, d={d})\n(push 1)"
            );
            for v in 0..width {
                let _ = writeln!(s, "(declare-const x{v} Int)");
            }
            let mut conj = nonneg;
            for &(fv, fc) in &dm.fixed_vars {
                conj.push(format!("(= x{fv} {fc})"));
            }
            conj.push(format!("(= (+ x{r} x{sv}) {})", d - 1));
            if let Some(gv) = guard {
                conj.push(format!("(> x{gv} 0)"));
            }
            let mut post = Vec::new();
            for &(fv, fc) in &dm.fixed_vars {
                post.push(format!("(= (stepBody_{cid}_{fv} {x_vars}) {fc})"));
            }
            post.push(format!(
                "(= (+ (stepBody_{cid}_{r} {x_vars}) (stepBody_{cid}_{sv} {x_vars})) {})",
                d - 1
            ));
            post.push(format!(
                "(= (+ (* {d} (stepBody_{cid}_{q} {x_vars})) (stepBody_{cid}_{r} {x_vars})) (+ (* {d} x{q}) x{r} 1))"
            ));
            for v in 0..width {
                if fixed_map[v].is_some() || v == q || v == r || v == sv {
                    continue;
                }
                post.push(format!(
                    "(= (stepBody_{cid}_{v} {x_vars}) {})",
                    smt_add_const(&format!("x{v}"), extra_map[v])
                ));
            }
            conj.push(format!("(not {})", fmt_and(&post)));
            let _ = writeln!(
                s,
                "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
                fmt_and(&conj)
            );
        }
        CallSummaryKind::OneHotRingDivMod(ring) => {
            let d = ring.ring_vars.len();
            let q = ring.quotient_var;
            let mut fixed_map = vec![None; width];
            for &(v, c) in &ring.fixed_vars {
                fixed_map[v] = Some(c);
            }
            let mut extra_map = vec![0i64; width];
            for &(v, ed) in &ring.extra_deltas {
                extra_map[v] = ed;
            }
            let sum_r = format!(
                "(+ {})",
                ring.ring_vars
                    .iter()
                    .map(|&v| format!("x{v}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            let sum_r_post = format!(
                "(+ {})",
                ring.ring_vars
                    .iter()
                    .map(|&v| format!("(stepBody_{cid}_{v} {x_vars})"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            let phase_x = smt_ring_phase(&ring.ring_vars, |v| format!("x{v}"));
            let phase_post = smt_ring_phase(&ring.ring_vars, |v| {
                format!("(stepBody_{cid}_{v} {x_vars})")
            });
            let _ = writeln!(
                s,
                "; VC2_call_{cid} (OneHotRingDivMod 1-Step Body Soundness, d={d})\n(push 1)"
            );
            for v in 0..width {
                let _ = writeln!(s, "(declare-const x{v} Int)");
            }
            let mut conj = nonneg;
            for &(fv, fc) in &ring.fixed_vars {
                conj.push(format!("(= x{fv} {fc})"));
            }
            conj.push(format!("(= {sum_r} 1)"));
            if let Some(gv) = guard {
                conj.push(format!("(> x{gv} 0)"));
            }
            let mut post = Vec::new();
            for &(fv, fc) in &ring.fixed_vars {
                post.push(format!("(= (stepBody_{cid}_{fv} {x_vars}) {fc})"));
            }
            post.push(format!("(= {sum_r_post} 1)"));
            post.push(format!(
                "(= (+ (* {d} (stepBody_{cid}_{q} {x_vars})) {phase_post}) (+ (* {d} x{q}) {phase_x} 1))"
            ));
            for v in 0..width {
                if fixed_map[v].is_some() || v == q || ring.ring_vars.contains(&v) {
                    continue;
                }
                post.push(format!(
                    "(= (stepBody_{cid}_{v} {x_vars}) {})",
                    smt_add_const(&format!("x{v}"), extra_map[v])
                ));
            }
            conj.push(format!("(not {})", fmt_and(&post)));
            let _ = writeln!(
                s,
                "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
                fmt_and(&conj)
            );
        }
    }
}

/// Emit all SMT-LIB2 definitions and VCs for `ProofAxiom::HierarchicalItsSummary`.
pub(super) fn emit_smt2_hier_its(
    s: &mut String,
    region: &RegionIr,
    root_steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    cert: &HierItsSummaryCert,
) -> Option<()> {
    let width = region.width;
    let params = fmt_params(width);
    let x_vars = fmt_vars("x", width);
    let inv_body = smt_its_inv_body(&cert.its_cert)?;

    // Map each CompiledStep::Call in root_steps to its (cid, CallSummaryKind).
    let mut call_meta: Vec<Option<(usize, &CallSummaryKind)>> = vec![None; root_steps.len()];
    let mut cid = 0usize;
    for (si, step) in root_steps.iter().enumerate() {
        if matches!(step, CompiledStep::Call { .. }) {
            let entry = cert.call_summaries.get(cid)?;
            call_meta[si] = Some((cid, &entry.summary));
            cid += 1;
        }
    }

    // Emit stepBody_{cid}_{v} definitions for active calls.
    for (si, step) in root_steps.iter().enumerate() {
        if let CompiledStep::Call { body, .. } = step {
            let (call_id, summary) = call_meta[si]?;
            if !matches!(summary, CallSummaryKind::DeadCall { .. }) {
                emit_body_funs(s, call_id, body, width, &params);
            }
        }
    }
    let _ = writeln!(s, "(define-fun Inv ({params}) Bool\n  {inv_body}\n)\n");

    // VC1: Base / Prefix unrolling => Inv.
    let pfx = cert.prefix_steps;
    let _ = writeln!(s, "; VC1 (Base / Prefix): prefix_steps={pfx}\n(push 1)");
    if pfx == 0 {
        let init_args = (0..width)
            .map(|v| {
                initial
                    .get(v)
                    .map_or_else(|| "0".into(), Nat::to_decimal_string)
            })
            .collect::<Vec<_>>()
            .join(" ");
        let _ = writeln!(s, "(assert (not (Inv {init_args})))");
    } else {
        let mut trace = UnrollTrace::new(width);
        let _ = trace.unroll_passes(root_steps, initial, pfx).ok()?;
        for line in &trace.decls {
            let _ = writeln!(s, "{line}");
        }
        let mut goal: Vec<String> = (0..=pfx).map(|t| format!("(> p{t}_{sv} 0)")).collect();
        goal.extend(trace.call_checks);
        goal.push(format!("(Inv {})", fmt_vars(&format!("p{pfx}_"), width)));
        let _ = writeln!(s, "(assert (not {}))", fmt_and(&goal));
    }
    let _ = writeln!(s, "(check-sat) ; expected: unsat\n(pop 1)\n");

    // VC2_call_k: Exact 1-step CallSummary body soundness VCs.
    for (si, step) in root_steps.iter().enumerate() {
        if let CompiledStep::Call { guard, body, .. } = step {
            let (call_id, summary) = call_meta[si]?;
            emit_call_body_vc(s, call_id, width, *guard, body, summary);
        }
    }

    // VC3: Pass Inductive Step + Call-Site Preconditions.
    let nonneg: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    let _ = writeln!(
        s,
        "; VC3 (Compositional Inductive Step + Call-Site Preconditions)\n(push 1)"
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let mut step_decls = Vec::new();
    let mut step_asserts = Vec::new();
    let mut violations = Vec::new();
    let mut cur: Vec<String> = (0..width).map(|v| format!("x{v}")).collect();
    let mut next_tmp = 0usize;

    for (si, step) in root_steps.iter().enumerate() {
        match step {
            CompiledStep::Op { id, mod_vars, .. } => {
                if mod_vars.is_empty() {
                    continue;
                }
                let t = next_tmp;
                next_tmp += 1;
                let args = cur.join(" ");
                let mut eqs = Vec::with_capacity(mod_vars.len());
                for &v in mod_vars {
                    let sym = format!("m{t}_{v}");
                    step_decls.push(format!("(declare-const {sym} Int)"));
                    eqs.push(format!("(= {sym} (stepOp_{id}_{v} {args}))"));
                }
                step_asserts.push(fmt_and(&eqs));
                for &v in mod_vars {
                    cur[v] = format!("m{t}_{v}");
                }
            }
            CompiledStep::Call {
                timer,
                guard,
                counter,
                ..
            } => {
                let (call_id, summary) = call_meta[si]?;
                match summary {
                    CallSummaryKind::DeadCall { reason } => {
                        let zv = match reason {
                            DeadCallReason::TimerZero => *timer,
                            DeadCallReason::GuardZero { guard_var } => *guard_var,
                        };
                        violations.push(format!("(not (= {} 0))", cur[zv]));
                    }
                    CallSummaryKind::SingleStepCall { mode } => {
                        let t = next_tmp;
                        next_tmp += 1;
                        let args = cur.join(" ");
                        let active = match *guard {
                            Some(g) => format!("(and (> {} 0) (> {} 0))", cur[*timer], cur[g]),
                            None => format!("(> {} 0)", cur[*timer]),
                        };
                        let mut eqs = Vec::with_capacity(width);
                        for v in 0..width {
                            let sym = format!("c{t}_{v}");
                            step_decls.push(format!("(declare-const {sym} Int)"));
                            let body_v = format!("(stepBody_{call_id}_{v} {args})");
                            let fire_v = if v == *timer {
                                match mode {
                                    SingleStepMode::IdempotentBody => "0".to_owned(),
                                    SingleStepMode::GuardClearedInOne { .. } => {
                                        format!("(- {} 1)", cur[*timer])
                                    }
                                }
                            } else if *counter == Some(v) {
                                match mode {
                                    SingleStepMode::IdempotentBody => {
                                        format!("(+ {body_v} {})", cur[*timer])
                                    }
                                    SingleStepMode::GuardClearedInOne { .. } => {
                                        format!("(+ {body_v} 1)")
                                    }
                                }
                            } else {
                                body_v
                            };
                            eqs.push(format!("(= {sym} (ite {active} {fire_v} {}))", cur[v]));
                        }
                        step_asserts.push(fmt_and(&eqs));
                        for (v, slot) in cur.iter_mut().enumerate().take(width) {
                            *slot = format!("c{t}_{v}");
                        }
                    }
                    CallSummaryKind::AffineDrainCall(aff) => {
                        for &(fv, fc) in &aff.fixed_vars {
                            violations.push(format!("(not (= {} {fc}))", cur[fv]));
                        }
                        let mut delta_map = vec![0i64; width];
                        for &(v, d) in &aff.deltas {
                            delta_map[v] = d;
                        }
                        let guard_drains = guard.is_some_and(|g| delta_map[g] == -1);
                        let t = next_tmp;
                        next_tmp += 1;
                        let done_sym = format!("done{t}");
                        step_decls.push(format!("(declare-const {done_sym} Int)"));
                        if guard_drains {
                            let gv = guard.unwrap();
                            step_asserts.push(format!(
                                "(= {done_sym} (ite (<= {} {}) {} {}))",
                                cur[*timer], cur[gv], cur[*timer], cur[gv]
                            ));
                        } else if let Some(gv) = *guard {
                            step_asserts.push(format!(
                                "(= {done_sym} (ite (> {} 0) {} 0))",
                                cur[gv], cur[*timer]
                            ));
                        } else {
                            step_asserts.push(format!("(= {done_sym} {})", cur[*timer]));
                        }
                        let mut eqs = Vec::with_capacity(width);
                        for v in 0..width {
                            let sym = format!("c{t}_{v}");
                            step_decls.push(format!("(declare-const {sym} Int)"));
                            let rhs = if v == *timer {
                                format!("(- {} {done_sym})", cur[*timer])
                            } else if *counter == Some(v) {
                                format!("(+ {} {done_sym})", cur[v])
                            } else {
                                smt_add_scaled(&cur[v], &done_sym, delta_map[v])
                            };
                            eqs.push(format!("(= {sym} {rhs})"));
                        }
                        step_asserts.push(fmt_and(&eqs));
                        for (v, slot) in cur.iter_mut().enumerate().take(width) {
                            *slot = format!("c{t}_{v}");
                        }
                    }
                    CallSummaryKind::DivModCall(dm) => {
                        let (d, q, r, comp) = (
                            dm.divisor,
                            dm.quotient_var,
                            dm.remainder_var,
                            dm.complement_var,
                        );
                        for &(fv, fc) in &dm.fixed_vars {
                            violations.push(format!("(not (= {} {fc}))", cur[fv]));
                        }
                        violations.push(format!(
                            "(not (= (+ {} {}) {}))",
                            cur[r],
                            cur[comp],
                            d - 1
                        ));
                        let mut fixed_map = vec![None; width];
                        for &(v, c) in &dm.fixed_vars {
                            fixed_map[v] = Some(c);
                        }
                        let mut extra_map = vec![0i64; width];
                        for &(v, ed) in &dm.extra_deltas {
                            extra_map[v] = ed;
                        }
                        let t = next_tmp;
                        next_tmp += 1;
                        let mut rel = Vec::new();
                        let mut id_rel = Vec::new();
                        for (v, cur_v) in cur.iter().enumerate().take(width) {
                            let sym = format!("c{t}_{v}");
                            step_decls.push(format!("(declare-const {sym} Int)"));
                            step_asserts.push(format!("(>= {sym} 0)"));
                            id_rel.push(format!("(= {sym} {cur_v})"));
                        }
                        for &(fv, fc) in &dm.fixed_vars {
                            rel.push(format!("(= c{t}_{fv} {fc})"));
                        }
                        rel.push(format!("(= (+ c{t}_{r} c{t}_{comp}) {})", d - 1));
                        rel.push(format!(
                            "(= (+ (* {d} c{t}_{q}) c{t}_{r}) (+ (* {d} {}) {} {}))",
                            cur[q], cur[r], cur[*timer]
                        ));
                        rel.push(format!("(= c{t}_{timer} 0)"));
                        for v in 0..width {
                            if fixed_map[v].is_some()
                                || v == q
                                || v == r
                                || v == comp
                                || v == *timer
                            {
                                continue;
                            }
                            if *counter == Some(v) {
                                rel.push(format!("(= c{t}_{v} (+ {} {}))", cur[v], cur[*timer]));
                            } else {
                                rel.push(format!(
                                    "(= c{t}_{v} {})",
                                    smt_add_scaled(&cur[v], &cur[*timer], extra_map[v])
                                ));
                            }
                        }
                        if let Some(gv) = *guard {
                            step_asserts.push(format!(
                                "(ite (> {} 0) {} {})",
                                cur[gv],
                                fmt_and(&rel),
                                fmt_and(&id_rel)
                            ));
                        } else {
                            step_asserts.push(fmt_and(&rel));
                        }
                        for (v, slot) in cur.iter_mut().enumerate().take(width) {
                            *slot = format!("c{t}_{v}");
                        }
                    }
                    CallSummaryKind::OneHotRingDivMod(ring) => {
                        let d = ring.ring_vars.len();
                        let q = ring.quotient_var;
                        for &(fv, fc) in &ring.fixed_vars {
                            violations.push(format!("(not (= {} {fc}))", cur[fv]));
                        }
                        let sum_cur = format!(
                            "(+ {})",
                            ring.ring_vars
                                .iter()
                                .map(|&v| cur[v].clone())
                                .collect::<Vec<_>>()
                                .join(" ")
                        );
                        violations.push(format!("(not (= {sum_cur} 1))"));
                        let mut fixed_map = vec![None; width];
                        for &(v, c) in &ring.fixed_vars {
                            fixed_map[v] = Some(c);
                        }
                        let mut extra_map = vec![0i64; width];
                        for &(v, ed) in &ring.extra_deltas {
                            extra_map[v] = ed;
                        }
                        let t = next_tmp;
                        next_tmp += 1;
                        let mut rel = Vec::new();
                        let mut id_rel = Vec::new();
                        for (v, cur_v) in cur.iter().enumerate().take(width) {
                            let sym = format!("c{t}_{v}");
                            step_decls.push(format!("(declare-const {sym} Int)"));
                            step_asserts.push(format!("(>= {sym} 0)"));
                            id_rel.push(format!("(= {sym} {cur_v})"));
                        }
                        for &(fv, fc) in &ring.fixed_vars {
                            rel.push(format!("(= c{t}_{fv} {fc})"));
                        }
                        let sum_next = format!(
                            "(+ {})",
                            ring.ring_vars
                                .iter()
                                .map(|&v| format!("c{t}_{v}"))
                                .collect::<Vec<_>>()
                                .join(" ")
                        );
                        rel.push(format!("(= {sum_next} 1)"));
                        let ph_cur = smt_ring_phase(&ring.ring_vars, |v| cur[v].clone());
                        let ph_next = smt_ring_phase(&ring.ring_vars, |v| format!("c{t}_{v}"));
                        rel.push(format!(
                            "(= (+ (* {d} c{t}_{q}) {ph_next}) (+ (* {d} {}) {ph_cur} {}))",
                            cur[q], cur[*timer]
                        ));
                        rel.push(format!("(= c{t}_{timer} 0)"));
                        for v in 0..width {
                            if fixed_map[v].is_some()
                                || v == q
                                || ring.ring_vars.contains(&v)
                                || v == *timer
                            {
                                continue;
                            }
                            if *counter == Some(v) {
                                rel.push(format!("(= c{t}_{v} (+ {} {}))", cur[v], cur[*timer]));
                            } else {
                                rel.push(format!(
                                    "(= c{t}_{v} {})",
                                    smt_add_scaled(&cur[v], &cur[*timer], extra_map[v])
                                ));
                            }
                        }
                        if let Some(gv) = *guard {
                            step_asserts.push(format!(
                                "(ite (> {} 0) {} {})",
                                cur[gv],
                                fmt_and(&rel),
                                fmt_and(&id_rel)
                            ));
                        } else {
                            step_asserts.push(fmt_and(&rel));
                        }
                        for (v, slot) in cur.iter_mut().enumerate().take(width) {
                            *slot = format!("c{t}_{v}");
                        }
                    }
                }
            }
        }
    }

    for decl in &step_decls {
        let _ = writeln!(s, "{decl}");
    }
    let mut step_conj = nonneg.clone();
    step_conj.push(format!("(Inv {x_vars})"));
    step_conj.extend(step_asserts);
    violations.push(format!("(not (Inv {}))", cur.join(" ")));
    step_conj.push(fmt_or(&violations));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
        fmt_and(&step_conj)
    );

    // VC4: Safety Inv(x) /\ x >= 0 => x_sv > 0.
    let _ = writeln!(s, "; VC4 (Safety): Inv(x) => x{sv} > 0\n(push 1)");
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let mut safe_conj = nonneg;
    safe_conj.push(format!("(Inv {x_vars})"));
    safe_conj.push(format!("(<= x{sv} 0)"));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)",
        fmt_and(&safe_conj)
    );
    Some(())
}
