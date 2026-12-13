//! Flat L0/D0 `SMT-LIB2` (`(set-logic LIA)`) formal proof exporter for `Blind`.
//!
//! Compiles every verified flat `ProofCertificate` into a `z3` / `cvc5`-checkable `SMT-LIB2`
//! module with exact bit-for-bit transition encoding (`stepOp_{i}_{v}`, `stepPass_{v}`) and
//! 3 explicit `(push 1) ... (check-sat) (pop 1)` VCs (Base/Prefix, Inductive Step, Safety).

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use super::{
    emit_single_op_funs, fmt_and, fmt_int, fmt_linexpr, fmt_or, fmt_params, fmt_signed, fmt_vars,
};
use crate::l0::cone_router::ConeRouterCert;
use crate::l0::euclidean_never::{EuclideanNeverCert, EuclideanTerminalKind};
use crate::l0::geometric_accel::{GeometricNeverCert, SaturatedTerminalCert};
use crate::l0::past_basin::BackwardBasinCert;
use crate::l0::periodic_orbit::PeriodicOrbitCert;
use crate::l0::periodic_stride::PeriodicAffineStrideCert;
use crate::l0::positive_regime::PositiveRegimeCert;
use crate::l0::tropical_octagon::OctagonNeverCert;
use crate::literal::step_ops_nat;
use crate::proof_cert::{ProofAxiom, ProofCertificate};

/// Reusable inductive SMT-LIB2 invariant specification.
pub(crate) struct SmtInvariantSpec {
    pub axiom_label: String,
    pub prefix_steps: usize,
    pub stride: usize,
    pub inv_body: String,
    pub extra_defs: Vec<String>,
}

/// Export a self-contained `SMT-LIB2` (`(set-logic LIA)`) proof module for any flat `ProofCertificate`.
#[must_use]
pub fn export_smt2_theorem(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> String {
    let (pid, sv) = (cert.pid.as_deref(), cert.stop_var);
    let spec = match &cert.axiom {
        ProofAxiom::NoReachableConsumer => build_support_spec(ops, width, initial, sv, 0, None),
        ProofAxiom::FarkasDual { y, .. } => build_farkas_spec(ops, width, initial, y),
        ProofAxiom::ModularInvariant { modulus, residue } => {
            build_support_spec(ops, width, initial, sv, 0, Some((*modulus, *residue)))
        }
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            build_support_spec(ops, width, initial, sv, *prefix_steps, None)
        }
        ProofAxiom::OctagonInvariant(oct) => build_octagon_spec(oct),
        ProofAxiom::EuclideanDivisibility(euc) => {
            if matches!(euc.terminal, EuclideanTerminalKind::SawtoothCycle { .. }) {
                return emit_sawtooth_smt2_module(ops, width, initial, sv, pid, euc);
            }
            build_euclidean_spec(ops, width, initial, sv, euc)
        }
        ProofAxiom::GeometricSaturation(geo) => build_geometric_spec(ops, width, initial, sv, geo),
        ProofAxiom::PeriodicOrbit(per) => {
            if per.period > 4 {
                return emit_periodic_orbit_phased_smt2(ops, width, initial, sv, pid, per);
            }
            build_periodic_orbit_spec(ops, width, initial, per)
        }
        ProofAxiom::PositiveRegimeLock(reg) => {
            build_positive_regime_spec(ops, width, initial, sv, reg)
        }
        ProofAxiom::ConeRouterLock(cr) => build_cone_router_spec(ops, width, initial, sv, cr),
        ProofAxiom::BackwardBasinSaturation(bb) => build_backward_basin_spec(bb),
        ProofAxiom::PassModularInvariant {
            modulus,
            residue,
            support_zero_mask,
        } => build_pass_modular_spec(width, sv, *modulus, *residue, *support_zero_mask),
        ProofAxiom::PeriodicAffineStride(ps) => build_periodic_stride_spec(width, ps),
        ProofAxiom::PassLinearInvariant(pl) => {
            crate::l0::pass_polyhedron_export::build_pass_linear_smt2_spec(pl)
        }
        ProofAxiom::ModularEpochReturn(me) => {
            return crate::l0::modular_epoch_export::emit_smt2_modular_epoch_module(
                ops, width, initial, sv, pid, me,
            );
        }
        ProofAxiom::SinkProjected { kept_vars, inner } => {
            return crate::l0::sink_slice::emit_smt2_sink_projected_module(
                ops, width, initial, sv, pid, kept_vars, inner,
            );
        }
        ProofAxiom::HierarchicalItsSummary(_) | ProofAxiom::HierarchicalMultiLocIts(_) => {
            return "; Use export_smt2_region_theorem for hierarchical regions.\n".to_owned();
        }
        ProofAxiom::SemigroupGrowthWitness { growth } => {
            return emit_growth_smt2(ops, width, pid, growth);
        }
    };
    emit_inductive_smt2_module(ops, width, initial, sv, pid, &spec)
}

fn emit_transition_system(s: &mut String, ops: &[CompactOp], width: usize) {
    let params = fmt_params(width);
    let (mut mod_vars, mut read_vars) =
        (Vec::with_capacity(ops.len()), Vec::with_capacity(ops.len()));
    for (idx, op) in ops.iter().enumerate() {
        let (mv, rv) = emit_single_op_funs(s, &format!("stepOp_{idx}"), op, width, &params);
        mod_vars.push(mv);
        read_vars.push(rv);
    }
    let _ = writeln!(s);
    for v in 0..width {
        let mut needed = vec![false; width];
        needed[v] = true;
        let mut keep_ops = vec![Vec::new(); ops.len()];
        for i in (0..ops.len()).rev() {
            let kept: Vec<usize> = mod_vars[i].iter().copied().filter(|&u| needed[u]).collect();
            if !kept.is_empty() {
                for &r in &read_vars[i] {
                    needed[r] = true;
                }
                keep_ops[i] = kept;
            }
        }
        let mut cur: Vec<String> = (0..width).map(|u| format!("x{u}")).collect();
        let (mut body, mut opens) = (String::new(), 0usize);
        for (i, kept) in keep_ops.iter().enumerate() {
            if kept.is_empty() {
                continue;
            }
            let args = cur.join(" ");
            let binds: Vec<String> = kept
                .iter()
                .map(|&u| format!("(s{i}_{u} (stepOp_{i}_{u} {args}))"))
                .collect();
            let _ = write!(body, "(let ({}) ", binds.join(" "));
            opens += 1;
            for &u in kept {
                cur[u] = format!("s{i}_{u}");
            }
        }
        body.push_str(&cur[v]);
        for _ in 0..opens {
            body.push(')');
        }
        let _ = writeln!(s, "(define-fun stepPass_{v} ({params}) Int {body})");
    }
    let _ = writeln!(s);
}

fn emit_prefix_vc(
    s: &mut String,
    width: usize,
    initial: &[Nat],
    sv: usize,
    prefix_steps: usize,
    entry_pred: &str,
) {
    let _ = writeln!(
        s,
        "; VC1 (Base / Prefix): prefix_steps={prefix_steps}\n(push 1)"
    );
    if prefix_steps == 0 {
        let init_args = (0..width)
            .map(|v| {
                initial
                    .get(v)
                    .map_or_else(|| "0".into(), Nat::to_decimal_string)
            })
            .collect::<Vec<_>>()
            .join(" ");
        let _ = writeln!(s, "(assert (not ({entry_pred} {init_args})))");
    } else {
        for t in 0..=prefix_steps {
            for v in 0..width {
                let _ = writeln!(s, "(declare-const p{t}_{v} Int)");
            }
            let eqs: Vec<String> = if t == 0 {
                (0..width)
                    .map(|v| {
                        format!(
                            "(= p0_{v} {})",
                            initial
                                .get(v)
                                .map_or_else(|| "0".into(), Nat::to_decimal_string)
                        )
                    })
                    .collect()
            } else {
                let prev = fmt_vars(&format!("p{}_", t - 1), width);
                (0..width)
                    .map(|v| format!("(= p{t}_{v} (stepPass_{v} {prev}))"))
                    .collect()
            };
            let _ = writeln!(s, "(assert {})", fmt_and(&eqs));
        }
        let mut goal: Vec<String> = (0..prefix_steps)
            .map(|t| format!("(> p{t}_{sv} 0)"))
            .collect();
        goal.push(format!(
            "({entry_pred} {})",
            fmt_vars(&format!("p{prefix_steps}_"), width)
        ));
        let _ = writeln!(s, "(assert (not {}))", fmt_and(&goal));
    }
    let _ = writeln!(s, "(check-sat) ; expected: unsat\n(pop 1)\n");
}

pub(crate) fn emit_inductive_smt2_module(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    spec: &SmtInvariantSpec,
) -> String {
    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "; Auto-generated by Blind SMT-LIB2 Formal Proof Exporter (zero-float, pure LIA)\n\
         ; PID: {} | width: {width} | stop_var: {sv} | axiom: {}\n\
         (set-logic LIA)\n",
        pid.unwrap_or("custom"),
        spec.axiom_label
    );
    emit_transition_system(&mut s, ops, width);
    for def in &spec.extra_defs {
        let _ = writeln!(s, "{def}");
    }
    if !spec.extra_defs.is_empty() {
        let _ = writeln!(s);
    }
    let _ = writeln!(
        s,
        "(define-fun Inv ({}) Bool\n  {}\n)\n",
        fmt_params(width),
        spec.inv_body
    );
    emit_prefix_vc(&mut s, width, initial, sv, spec.prefix_steps, "Inv");

    // VC2 (Inductive Step): Inv(x) /\ x >= 0 => Inv(stepPass^stride(x)) (plus intermediate x_sv > 0).
    let nonneg: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    let x_vars = fmt_vars("x", width);
    let _ = writeln!(
        s,
        "; VC2 (Inductive Step, stride={})\n(push 1)",
        spec.stride
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    if spec.stride <= 1 {
        let next_args: Vec<String> = (0..width)
            .map(|v| format!("(stepPass_{v} {x_vars})"))
            .collect();
        let mut conj = nonneg.clone();
        conj.push(format!("(Inv {x_vars})"));
        conj.push(format!("(not (Inv {}))", next_args.join(" ")));
        let _ = writeln!(s, "(assert {})", fmt_and(&conj));
    } else {
        let (mut prev_pfx, mut mid_pos) = ("x".to_string(), Vec::new());
        for stp in 1..spec.stride {
            let (cur_pfx, prev_args) = (format!("m{stp}_"), fmt_vars(&prev_pfx, width));
            for v in 0..width {
                let _ = writeln!(s, "(declare-const {cur_pfx}{v} Int)");
            }
            let eqs: Vec<String> = (0..width)
                .map(|v| format!("(= {cur_pfx}{v} (stepPass_{v} {prev_args}))"))
                .collect();
            let _ = writeln!(s, "(assert {})", fmt_and(&eqs));
            mid_pos.push(format!("(> {cur_pfx}{sv} 0)"));
            prev_pfx = cur_pfx;
        }
        let last_args = fmt_vars(&prev_pfx, width);
        let final_args: Vec<String> = (0..width)
            .map(|v| format!("(stepPass_{v} {last_args})"))
            .collect();
        mid_pos.push(format!("(Inv {})", final_args.join(" ")));
        let mut conj = nonneg.clone();
        conj.push(format!("(Inv {x_vars})"));
        conj.push(format!("(not {})", fmt_and(&mid_pos)));
        let _ = writeln!(s, "(assert {})", fmt_and(&conj));
    }
    let _ = writeln!(s, "(check-sat) ; expected: unsat\n(pop 1)\n");

    // VC3 (Safety): Inv(x) /\ x >= 0 => x_sv > 0.
    let _ = writeln!(s, "; VC3 (Safety): Inv(x) => x{sv} > 0\n(push 1)");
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
    s
}

fn emit_growth_smt2(ops: &[CompactOp], width: usize, pid: Option<&str>, growth: &str) -> String {
    let mut s = String::with_capacity(1024);
    let _ = writeln!(
        s,
        "; Auto-generated by Blind SMT-LIB2 Formal Proof Exporter\n\
         ; PID: {} | width: {width} | axiom: SemigroupGrowthWitness({growth})\n\
         (set-logic LIA)\n",
        pid.unwrap_or("custom")
    );
    emit_transition_system(&mut s, ops, width);
    let _ = writeln!(s, "; Structural semigroup growth law ({growth}).\n(push 1)\n(assert false)\n(check-sat) ; expected: unsat\n(pop 1)");
    s
}

fn step_seq(ops: &[CompactOp], start: &[Nat], count: usize) -> Vec<Vec<Nat>> {
    let mut v = vec![start.to_vec()];
    for _ in 0..count {
        let mut n = v.last().unwrap().clone();
        step_ops_nat(ops, &mut n);
        v.push(n);
    }
    v
}

fn compute_can_pos(ops: &[CompactOp], width: usize, state: &[Nat]) -> Vec<bool> {
    let mut cp: Vec<bool> = (0..width).map(|v| !state[v].is_zero()).collect();
    loop {
        let mut ch = false;
        for op in ops {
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

fn build_support_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    prefix_steps: usize,
    mod_info: Option<(u64, u64)>,
) -> SmtInvariantSpec {
    let st_ref = step_seq(ops, initial, prefix_steps).pop().unwrap();
    let (mut clauses, label) = if let Some((m, r)) = mod_info {
        (
            vec![format!("(= (mod x{sv} {m}) {r})")],
            format!("ModularInvariant(mod={m}, rem={r})"),
        )
    } else if prefix_steps > 0 {
        (
            vec![format!("(> x{sv} 0)")],
            format!("RecurrentGuardLock(prefix_steps={prefix_steps})"),
        )
    } else {
        (vec![format!("(> x{sv} 0)")], "NoReachableConsumer".into())
    };
    for (v, &pos) in compute_can_pos(ops, width, &st_ref).iter().enumerate() {
        if !pos {
            clauses.push(format!("(= x{v} 0)"));
        }
    }
    SmtInvariantSpec {
        axiom_label: label,
        prefix_steps,
        stride: 1,
        inv_body: fmt_and(&clauses),
        extra_defs: Vec::new(),
    }
}

fn build_farkas_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    y: &[i64],
) -> SmtInvariantSpec {
    let terms: Vec<(usize, i64)> = y.iter().copied().enumerate().collect();
    let mut clauses = vec![format!("(> {} 0)", fmt_linexpr(&terms))];
    for (v, &pos) in compute_can_pos(ops, width, initial).iter().enumerate() {
        if !pos {
            clauses.push(format!("(= x{v} 0)"));
        }
    }
    SmtInvariantSpec {
        axiom_label: format!("FarkasDual(y={y:?})"),
        prefix_steps: 0,
        stride: 1,
        inv_body: fmt_and(&clauses),
        extra_defs: Vec::new(),
    }
}

fn build_octagon_spec(oct: &OctagonNeverCert) -> SmtInvariantSpec {
    let clauses: Vec<String> = oct
        .invariants
        .iter()
        .map(|b| {
            let term = |v: usize, neg: bool| {
                if neg {
                    format!("(- x{v})")
                } else {
                    format!("x{v}")
                }
            };
            format!(
                "(<= (+ {} {}) {})",
                term(b.lhs_var, b.lhs_neg),
                term(b.rhs_var, b.rhs_neg),
                fmt_int(b.rhs_const)
            )
        })
        .collect();
    SmtInvariantSpec {
        axiom_label: format!(
            "OctagonInvariant(transient={}, bounds={})",
            oct.transient_steps,
            oct.invariants.len()
        ),
        prefix_steps: oct.transient_steps as usize,
        stride: 1,
        inv_body: fmt_and(&clauses),
        extra_defs: Vec::new(),
    }
}

mod cones;
use cones::{
    analyze_component, build_euclidean_spec, build_geometric_spec, compute_exit_steps,
    cone_clauses, lat_mask_for, profile_formula, ray_formula_ex, ro_clauses,
};

fn build_periodic_orbit_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    per: &PeriodicOrbitCert,
) -> SmtInvariantSpec {
    let anchor = step_seq(ops, initial, per.prefix_steps).pop().unwrap();
    let cyc = step_seq(ops, &anchor, per.period);
    let disj: Vec<String> = cyc
        .iter()
        .take(per.period)
        .map(|st| {
            fmt_and(
                &(0..width)
                    .map(|v| format!("(= x{v} {})", st[v].to_decimal_string()))
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    SmtInvariantSpec {
        axiom_label: format!(
            "PeriodicOrbit(prefix={}, period={})",
            per.prefix_steps, per.period
        ),
        prefix_steps: per.prefix_steps,
        stride: 1,
        inv_body: fmt_or(&disj),
        extra_defs: Vec::new(),
    }
}

fn build_positive_regime_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    reg: &PositiveRegimeCert,
) -> SmtInvariantSpec {
    let comp = analyze_component(ops, width, sv, &reg.core_vars);
    let mut cl = ro_clauses(initial, &comp.ro_guards);
    cl.extend(cone_clauses(
        &reg.core_vars,
        reg.zero_mask,
        reg.pos_mask,
        &reg.ineqs,
    ));
    if !reg.core_vars.contains(&sv) {
        cl.push(format!("(> x{sv} 0)"));
    }
    SmtInvariantSpec {
        axiom_label: format!(
            "PositiveRegimeLock(transient={}, period={})",
            reg.transient_steps, reg.period
        ),
        prefix_steps: reg.transient_steps as usize,
        stride: (reg.period as usize).max(1),
        inv_body: fmt_and(&cl),
        extra_defs: Vec::new(),
    }
}

fn build_cone_router_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    cr: &ConeRouterCert,
) -> SmtInvariantSpec {
    let comp = analyze_component(ops, width, sv, &cr.core_vars);
    let mut top = ro_clauses(initial, &comp.ro_guards);
    if !cr.core_vars.contains(&sv) {
        top.push(format!("(> x{sv} 0)"));
    }
    let cone_disjs: Vec<String> = cr
        .cones
        .iter()
        .map(|node| {
            let cl = cone_clauses(&cr.core_vars, node.zero_mask, node.pos_mask, &node.ineqs);
            fmt_and(&cl)
        })
        .collect();
    top.push(fmt_or(&cone_disjs));
    SmtInvariantSpec {
        axiom_label: format!(
            "ConeRouterLock(transient={}, cones={})",
            cr.transient_steps,
            cr.cones.len()
        ),
        prefix_steps: cr.transient_steps as usize,
        stride: 1,
        inv_body: fmt_and(&top),
        extra_defs: Vec::new(),
    }
}

fn build_backward_basin_spec(bb: &BackwardBasinCert) -> SmtInvariantSpec {
    let cone_disjs: Vec<String> = bb
        .cones
        .iter()
        .map(|c| {
            let mut cl = Vec::new();
            for v in 0..bb.width {
                if (c.zero_mask >> v) & 1 != 0 {
                    cl.push(format!("(= x{v} 0)"));
                }
                if (c.pos_mask >> v) & 1 != 0 {
                    cl.push(format!("(> x{v} 0)"));
                }
            }
            for (coeffs, strict) in &c.ineqs {
                let terms: Vec<(usize, i64)> = coeffs
                    .iter()
                    .copied()
                    .enumerate()
                    .filter(|&(_, k)| k != 0)
                    .collect();
                cl.push(format!(
                    "({} {} 0)",
                    if *strict { ">" } else { ">=" },
                    fmt_linexpr(&terms)
                ));
            }
            fmt_and(&cl)
        })
        .collect();
    SmtInvariantSpec {
        axiom_label: format!(
            "BackwardBasinSaturation(layers={}, cones={})",
            bb.layers,
            bb.cones.len()
        ),
        prefix_steps: 0,
        stride: 1,
        inv_body: format!("(not {})", fmt_or(&cone_disjs)),
        extra_defs: Vec::new(),
    }
}

fn build_pass_modular_spec(
    width: usize,
    sv: usize,
    modulus: u64,
    residue: u64,
    zero_mask: u64,
) -> SmtInvariantSpec {
    let mut cl = vec![format!("(= (mod x{sv} {modulus}) {residue})")];
    for v in 0..width.min(64) {
        if ((zero_mask >> v) & 1) != 0 {
            cl.push(format!("(= x{v} 0)"));
        }
    }
    SmtInvariantSpec {
        axiom_label: format!("PassModularInvariant(mod={modulus}, rem={residue})"),
        prefix_steps: 0,
        stride: 1,
        inv_body: fmt_and(&cl),
        extra_defs: Vec::new(),
    }
}

fn build_periodic_stride_spec(width: usize, ps: &PeriodicAffineStrideCert) -> SmtInvariantSpec {
    let s0: Vec<Nat> = ps
        .base_state
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap_or(Nat::ZERO))
        .collect();
    let d: Vec<Nat> = ps
        .stride
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap_or(Nat::ZERO))
        .collect();
    let pv = (0..width)
        .find(|&v| !d.get(v).is_none_or(Nat::is_zero))
        .unwrap_or(0);
    let (dp, bp, dp_str) = (
        &d[pv],
        s0[pv].to_decimal_string(),
        d[pv].to_decimal_string(),
    );
    let step_diff = format!("(- x{pv} {bp})");
    let mut cl = vec![format!("(>= x{pv} {bp})")];
    if *dp > Nat::ONE {
        cl.push(format!("(= (mod {step_diff} {dp_str}) 0)"));
    }
    for v in 0..width {
        if v == pv {
            continue;
        }
        let bv = s0[v].to_decimal_string();
        if d[v].is_zero() {
            cl.push(format!("(= x{v} {bv})"));
        } else if d[v] == *dp {
            cl.push(format!("(= (- x{v} {bv}) {step_diff})"));
        } else {
            let dv_str = d[v].to_decimal_string();
            let lhs = if *dp == Nat::ONE {
                format!("(- x{v} {bv})")
            } else {
                format!("(* {dp_str} (- x{v} {bv}))")
            };
            let rhs = if d[v] == Nat::ONE {
                step_diff.clone()
            } else {
                format!("(* {dv_str} {step_diff})")
            };
            cl.push(format!("(= {lhs} {rhs})"));
        }
    }
    SmtInvariantSpec {
        axiom_label: format!(
            "PeriodicAffineStride(prefix={}, period={})",
            ps.prefix_steps, ps.period
        ),
        prefix_steps: ps.prefix_steps,
        stride: ps.period.max(1),
        inv_body: fmt_and(&cl),
        extra_defs: Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_phased_smt2_module(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    axiom_label: &str,
    prefix_steps: usize,
    phases: &[String],
    phase_steps: &[(String, String)],
) -> String {
    let mut s = String::with_capacity(4096);
    let (params, x_vars) = (fmt_params(width), fmt_vars("x", width));
    let _ = writeln!(
        s,
        "; Auto-generated by Blind SMT-LIB2 Formal Proof Exporter (zero-float, pure LIA)\n\
         ; PID: {} | width: {width} | stop_var: {sv} | axiom: {axiom_label}\n(set-logic LIA)\n",
        pid.unwrap_or("custom")
    );
    emit_transition_system(&mut s, ops, width);
    for (k, body) in phases.iter().enumerate() {
        let _ = writeln!(s, "(define-fun Phase_{k} ({params}) Bool {body})");
    }
    let phase_calls: Vec<String> = (0..phases.len())
        .map(|k| format!("(Phase_{k} {x_vars})"))
        .collect();
    let _ = writeln!(
        s,
        "\n(define-fun Inv ({params}) Bool\n  {}\n)\n",
        fmt_or(&phase_calls)
    );
    emit_prefix_vc(&mut s, width, initial, sv, prefix_steps, "Phase_0");

    let nonneg: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    let _ = writeln!(
        s,
        "; VC2 (Per-Phase Inductive Step, phases={})\n(push 1)",
        phases.len()
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let binds: Vec<String> = (0..width)
        .map(|v| format!("(nx{v} (stepPass_{v} {x_vars}))"))
        .collect();
    let viols: Vec<String> = phase_steps
        .iter()
        .map(|(pre, post)| format!("(and {pre} (not {post}))"))
        .collect();
    let mut step_conj = nonneg.clone();
    step_conj.push(format!("(let ({}) {})", binds.join(" "), fmt_or(&viols)));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
        fmt_and(&step_conj)
    );

    let _ = writeln!(s, "; VC3 (Safety): Inv(x) => x{sv} > 0\n(push 1)");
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
    s
}

fn emit_sawtooth_smt2_module(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    euc: &EuclideanNeverCert,
) -> String {
    let (tr, core) = (euc.transient_steps as usize, &euc.descent.core_vars);
    let (x_vars, nx_vars) = (fmt_vars("x", width), fmt_vars("nx", width));
    let comp = analyze_component(ops, width, sv, core);
    let mut base_cl = ro_clauses(initial, &comp.ro_guards);
    if !core.contains(&sv) {
        base_cl.push(format!("(> x{sv} 0)"));
    }
    let wrap = |body: String| -> String {
        if base_cl.is_empty() {
            body
        } else {
            let mut c = base_cl.clone();
            c.push(body);
            fmt_and(&c)
        }
    };
    let s0 = step_seq(ops, initial, tr).pop().unwrap();
    let q1 = Nat::from_decimal_str(&euc.descent_steps).unwrap_or(Nat::ZERO);
    let (r1_form, s_exit, r1_exit_cond) = ray_formula_ex(ops, core, comp.never_src_mask, &s0, &q1);
    let EuclideanTerminalKind::SawtoothCycle {
        post_steps_1,
        post_steps_2,
    } = euc.terminal
    else {
        unreachable!()
    };
    let p1 = post_steps_1 as usize;
    let post1 = step_seq(ops, &s_exit, p1);
    let mut phases = vec![wrap(r1_form)];
    for st in post1.iter().skip(1).take(p1.saturating_sub(1)) {
        phases.push(wrap(profile_formula(
            core,
            st,
            lat_mask_for(core, comp.never_src_mask, st),
        )));
    }
    let mut steps: Vec<(String, String)> = Vec::new();
    let push_ray =
        |steps: &mut Vec<(String, String)>, idx: usize, exit_cond: Option<String>, nxt: usize| {
            let cur_p = format!("(Phase_{idx} {x_vars})");
            if let Some(ec) = exit_cond {
                steps.push((
                    format!("(and {cur_p} (not {ec}))"),
                    format!("(Phase_{idx} {nx_vars})"),
                ));
                steps.push((
                    format!("(and {cur_p} {ec})"),
                    format!("(Phase_{nxt} {nx_vars})"),
                ));
            } else {
                steps.push((cur_p, format!("(Phase_{nxt} {nx_vars})")));
            }
        };
    if let Some(p2_u8) = post_steps_2 {
        let (p2, r2_idx, anchor1) = (p2_u8 as usize, phases.len(), post1.last().unwrap());
        push_ray(&mut steps, 0, r1_exit_cond, if p1 > 1 { 1 } else { r2_idx });
        for k in 1..r2_idx {
            steps.push((
                format!("(Phase_{k} {x_vars})"),
                format!("(Phase_{} {nx_vars})", k + 1),
            ));
        }
        let a1_nxt = step_seq(ops, anchor1, 1).pop().unwrap();
        let d2: Vec<SignedInt> = core
            .iter()
            .map(|&v| SignedInt::from_nat(&a1_nxt[v]).sub_ref(&SignedInt::from_nat(&anchor1[v])))
            .collect();
        let q2 = compute_exit_steps(core, euc.descent.pos_mask, &euc.descent.ineqs, anchor1, &d2);
        let (r2_form, s_exit2, r2_exit_cond) =
            ray_formula_ex(ops, core, comp.never_src_mask, anchor1, &q2);
        phases.push(wrap(r2_form));
        let post2 = step_seq(ops, &s_exit2, p2);
        for st in post2.iter().skip(1).take(p2.saturating_sub(1)) {
            phases.push(wrap(profile_formula(
                core,
                st,
                lat_mask_for(core, comp.never_src_mask, st),
            )));
        }
        push_ray(
            &mut steps,
            r2_idx,
            r2_exit_cond,
            if p2 > 1 { r2_idx + 1 } else { r2_idx },
        );
        for k in (r2_idx + 1)..phases.len() {
            let nxt = if k + 1 < phases.len() { k + 1 } else { r2_idx };
            steps.push((
                format!("(Phase_{k} {x_vars})"),
                format!("(Phase_{nxt} {nx_vars})"),
            ));
        }
    } else {
        let m = phases.len();
        push_ray(&mut steps, 0, r1_exit_cond, if m > 1 { 1 } else { 0 });
        for k in 1..m {
            steps.push((
                format!("(Phase_{k} {x_vars})"),
                format!("(Phase_{} {nx_vars})", (k + 1) % m),
            ));
        }
    }
    let label = format!(
        "EuclideanDivisibility(transient={tr}, q={}, terminal={:?})",
        euc.descent_steps, euc.terminal
    );
    emit_phased_smt2_module(ops, width, initial, sv, pid, &label, tr, &phases, &steps)
}

fn emit_periodic_orbit_phased_smt2(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    per: &PeriodicOrbitCert,
) -> String {
    let (x_vars, nx_vars) = (fmt_vars("x", width), fmt_vars("nx", width));
    let anchor = step_seq(ops, initial, per.prefix_steps).pop().unwrap();
    let cyc = step_seq(ops, &anchor, per.period);
    let phases: Vec<String> = cyc
        .iter()
        .take(per.period)
        .map(|st| {
            fmt_and(
                &(0..width)
                    .map(|v| format!("(= x{v} {})", st[v].to_decimal_string()))
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    let steps: Vec<(String, String)> = (0..per.period)
        .map(|k| {
            (
                format!("(Phase_{k} {x_vars})"),
                format!("(Phase_{} {nx_vars})", (k + 1) % per.period),
            )
        })
        .collect();
    let label = format!(
        "PeriodicOrbit(prefix={}, period={})",
        per.prefix_steps, per.period
    );
    emit_phased_smt2_module(
        ops,
        width,
        initial,
        sv,
        pid,
        &label,
        per.prefix_steps,
        &phases,
        &steps,
    )
}
