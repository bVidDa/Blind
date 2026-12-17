//! Hierarchical (`depth >= 1` `CALL` region) pure-`LIA` `SMT-LIB2` formal proof exporter.
//!
//! Emits complete, self-contained `(set-logic LIA)` modules verified `unsat` by `z3` / `cvc5`
//! for all 3 hierarchical non-termination axioms:
//! 1. `NoReachableConsumer`: exact monotone support invariance across every reachable `FlatBlock`
//!    op and every `CallNode` (timer/guard/body), proving dead calls cannot enter and live calls +
//!    body ops preserve `Inv`.
//! 2. `PeriodicOrbit`: exact bit-for-bit finite unrolling of `prefix + period` hierarchical passes
//!    (expanding each `CallNode` to its exact observed iteration count) with 3 explicit VCs:
//!    (VC1) `x_sv > 0` at every pass `0..=prefix+period`, (VC2) exact loop closure
//!    `state_{prefix+period} = state_{prefix}`, (VC3) every `CallNode` iteration count matches
//!    its exact entry, continuation, and `budget`/`guard` termination condition.
//! 3. `RecurrentGuardLock`: exact unrolling of `prefix_steps` hierarchical passes (proving
//!    `x_sv > 0` on `0..=prefix_steps`, exact `CallNode` termination, and `Inv` entry) plus
//!    hierarchical support-closure invariance thereafter.

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr, RegionItem};
use core::fmt::Write;

use super::common::{emit_single_op_funs, fmt_and, fmt_or, fmt_params, fmt_vars};
use crate::hierarchy::hier_prove::{region_has_reachable_consumer, region_support_closure};
use crate::l0::periodic_orbit::PeriodicOrbitCert;
use crate::literal::exec_op_nat;
use crate::proof_cert::{ProofAxiom, ProofCertificate};

const MAX_SMT2_UNROLL_EVENTS: usize = 8_192;

pub(super) enum CompiledStep {
    Op {
        id: usize,
        op: CompactOp,
        mod_vars: Vec<usize>,
    },
    Call {
        timer: usize,
        guard: Option<usize>,
        counter: Option<usize>,
        body: Vec<CompiledStep>,
    },
}

struct Compiler {
    next_op: usize,
    width: usize,
}

impl Compiler {
    fn compile(&mut self, region: &RegionIr, map: &[u32]) -> Vec<CompiledStep> {
        let mut out = Vec::new();
        for item in &region.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    for op in ops {
                        let mapped = op.remap(map);
                        let mut mv: Vec<usize> = mapped
                            .src_slice()
                            .iter()
                            .chain(mapped.target_slice())
                            .map(|&u| u as usize)
                            .filter(|&u| u < self.width)
                            .collect();
                        mv.sort_unstable();
                        mv.dedup();
                        let id = self.next_op;
                        self.next_op += 1;
                        out.push(CompiledStep::Op {
                            id,
                            op: mapped,
                            mod_vars: mv,
                        });
                    }
                }
                RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent,
                } => {
                    let sub_map: Vec<u32> =
                        local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                    let body = self.compile(child, &sub_map);
                    out.push(CompiledStep::Call {
                        timer: map[*timer as usize] as usize,
                        guard: guard.map(|g| map[g as usize] as usize),
                        counter: counter.map(|c| map[c as usize] as usize),
                        body,
                    });
                }
            }
        }
        out
    }
}

fn emit_all_op_funs(s: &mut String, steps: &[CompiledStep], width: usize, params: &str) {
    for step in steps {
        match step {
            CompiledStep::Op { id, op, .. } => {
                let _ = emit_single_op_funs(s, &format!("stepOp_{id}"), op, width, params);
            }
            CompiledStep::Call { body, .. } => emit_all_op_funs(s, body, width, params),
        }
    }
}

fn build_support_inv_body(sv: usize, can_pos: &[bool]) -> String {
    let mut cl = vec![format!("(> x{sv} 0)")];
    for (v, &pos) in can_pos.iter().enumerate() {
        if !pos {
            cl.push(format!("(= x{v} 0)"));
        }
    }
    fmt_and(&cl)
}

fn collect_hier_step_obligations(
    steps: &[CompiledStep],
    width: usize,
    can_pos: &[bool],
    x_vars: &str,
    out_disj: &mut Vec<String>,
) {
    for step in steps {
        match step {
            CompiledStep::Op { id, mod_vars, .. } => {
                let next_args: Vec<String> = (0..width)
                    .map(|v| {
                        if mod_vars.contains(&v) {
                            format!("(stepOp_{id}_{v} {x_vars})")
                        } else {
                            format!("x{v}")
                        }
                    })
                    .collect();
                out_disj.push(format!("(not (Inv {}))", next_args.join(" ")));
            }
            CompiledStep::Call {
                timer,
                guard,
                counter,
                body,
            } => {
                let reachable = can_pos[*timer] && guard.is_none_or(|g| can_pos[g]);
                if reachable {
                    collect_hier_step_obligations(body, width, can_pos, x_vars, out_disj);
                    // Post-call timer decrement & optional counter increment for any `done >= 0`.
                    let post_args: Vec<String> = (0..width)
                        .map(|v| {
                            if v == *timer {
                                format!("(ite (>= x{timer} done) (- x{timer} done) 0)")
                            } else if *counter == Some(v) {
                                format!("(+ x{v} done)")
                            } else {
                                format!("x{v}")
                            }
                        })
                        .collect();
                    out_disj.push(format!("(not (Inv {}))", post_args.join(" ")));
                } else {
                    // Unreachable CALL must be provably unenterable under Inv(x).
                    let enterable = match *guard {
                        Some(g) => format!("(and (> x{timer} 0) (> x{g} 0))"),
                        None => format!("(> x{timer} 0)"),
                    };
                    out_disj.push(enterable);
                }
            }
        }
    }
}

pub(super) struct UnrollTrace {
    pub(super) width: usize,
    pub(super) decls: Vec<String>,
    pub(super) call_checks: Vec<String>,
    next_tmp: usize,
    events: usize,
}

impl UnrollTrace {
    pub(super) fn new(width: usize) -> Self {
        Self {
            width,
            decls: Vec::new(),
            call_checks: Vec::new(),
            next_tmp: 0,
            events: 0,
        }
    }

    fn push_init(&mut self, initial: &[Nat]) -> Vec<String> {
        let mut eqs = Vec::with_capacity(self.width);
        let mut syms = Vec::with_capacity(self.width);
        for v in 0..self.width {
            let sym = format!("p0_{v}");
            self.decls.push(format!("(declare-const {sym} Int)"));
            let val = initial
                .get(v)
                .map_or_else(|| "0".into(), Nat::to_decimal_string);
            eqs.push(format!("(= {sym} {val})"));
            syms.push(sym);
        }
        self.decls.push(format!("(assert {})", fmt_and(&eqs)));
        syms
    }

    fn unroll_steps(
        &mut self,
        steps: &[CompiledStep],
        state: &mut [Nat],
        cur: &mut [String],
    ) -> Result<(), ()> {
        for step in steps {
            match step {
                CompiledStep::Op { id, op, mod_vars } => {
                    self.events += 1;
                    if self.events > MAX_SMT2_UNROLL_EVENTS {
                        return Err(());
                    }
                    exec_op_nat(op, state);
                    if mod_vars.is_empty() {
                        continue;
                    }
                    let t = self.next_tmp;
                    self.next_tmp += 1;
                    let args = cur.join(" ");
                    let mut eqs = Vec::with_capacity(mod_vars.len());
                    for &v in mod_vars {
                        let sym = format!("m{t}_{v}");
                        self.decls.push(format!("(declare-const {sym} Int)"));
                        eqs.push(format!("(= {sym} (stepOp_{id}_{v} {args}))"));
                    }
                    self.decls.push(format!("(assert {})", fmt_and(&eqs)));
                    for &v in mod_vars {
                        cur[v] = format!("m{t}_{v}");
                    }
                }
                CompiledStep::Call {
                    timer,
                    guard,
                    counter,
                    body,
                } => {
                    self.events += 1;
                    if self.events > MAX_SMT2_UNROLL_EVENTS {
                        return Err(());
                    }
                    let budget = state[*timer].clone();
                    let entry_timer_sym = cur[*timer].clone();
                    let entry_guard_sym = guard.map(|g| cur[g].clone());
                    let guard_ok = guard.is_none_or(|g| !state[g].is_zero());

                    if budget.is_zero() || !guard_ok {
                        let skip_cond = match entry_guard_sym {
                            Some(eg) => format!("(or (= {entry_timer_sym} 0) (= {eg} 0))"),
                            None => format!("(= {entry_timer_sym} 0)"),
                        };
                        self.call_checks.push(skip_cond);
                        continue;
                    }

                    // Entry condition satisfied.
                    self.call_checks.push(format!("(> {entry_timer_sym} 0)"));
                    if let Some(eg) = entry_guard_sym {
                        self.call_checks.push(format!("(> {eg} 0)"));
                    }

                    let mut done = 0u64;
                    loop {
                        self.unroll_steps(body, state, cur)?;
                        done += 1;
                        let cont = Nat::from_u64(done) < budget
                            && guard.is_none_or(|g| !state[g].is_zero());
                        if cont {
                            self.call_checks
                                .push(format!("(< {done} {entry_timer_sym})"));
                            if let Some(g) = *guard {
                                self.call_checks.push(format!("(> {} 0)", cur[g]));
                            }
                        } else {
                            let term_cond = match *guard {
                                Some(g) => {
                                    format!("(or (= {entry_timer_sym} {done}) (= {} 0))", cur[g])
                                }
                                None => format!("(= {entry_timer_sym} {done})"),
                            };
                            self.call_checks.push(term_cond);
                            break;
                        }
                    }

                    let done_nat = Nat::from_u64(done);
                    state[*timer].sub_assign_ref(&done_nat);
                    if let Some(c) = *counter {
                        state[c].add_assign_owned(&done_nat);
                    }
                    let t = self.next_tmp;
                    self.next_tmp += 1;
                    let t_sym = format!("m{t}_{timer}");
                    self.decls.push(format!("(declare-const {t_sym} Int)"));
                    let cur_t = &cur[*timer];
                    let mut eqs = vec![format!(
                        "(= {t_sym} (ite (>= {cur_t} {done}) (- {cur_t} {done}) 0))"
                    )];
                    if let Some(c) = *counter {
                        let c_sym = format!("m{t}_{c}");
                        self.decls.push(format!("(declare-const {c_sym} Int)"));
                        eqs.push(format!("(= {c_sym} (+ {} {done}))", cur[c]));
                    }
                    self.decls.push(format!("(assert {})", fmt_and(&eqs)));
                    cur[*timer] = t_sym;
                    if let Some(c) = *counter {
                        cur[c] = format!("m{t}_{c}");
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn unroll_passes(
        &mut self,
        steps: &[CompiledStep],
        initial: &[Nat],
        total_passes: usize,
    ) -> Result<Vec<Nat>, ()> {
        let mut state = initial.to_vec();
        let mut cur = self.push_init(initial);
        for p in 1..=total_passes {
            self.unroll_steps(steps, &mut state, &mut cur)?;
            let mut eqs = Vec::with_capacity(self.width);
            for (v, cur_sym) in cur.iter_mut().enumerate() {
                let p_sym = format!("p{p}_{v}");
                self.decls.push(format!("(declare-const {p_sym} Int)"));
                eqs.push(format!("(= {p_sym} {cur_sym})"));
                *cur_sym = p_sym;
            }
            self.decls.push(format!("(assert {})", fmt_and(&eqs)));
        }
        Ok(state)
    }
}

fn emit_hier_support_vcs(
    s: &mut String,
    region: &RegionIr,
    steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    prefix_steps: usize,
) -> Option<()> {
    let width = region.width;
    let mut trace = UnrollTrace::new(width);
    let st_ref = if prefix_steps > 0 {
        trace.unroll_passes(steps, initial, prefix_steps).ok()?
    } else {
        initial.to_vec()
    };
    if st_ref[sv].is_zero() {
        return None;
    }
    let can_pos = region_support_closure(region, &st_ref);
    if region_has_reachable_consumer(region, &can_pos, sv) {
        return None;
    }
    let inv_body = build_support_inv_body(sv, &can_pos);
    let _ = writeln!(
        s,
        "(define-fun Inv ({}) Bool\n  {inv_body}\n)\n",
        fmt_params(width)
    );

    // VC1: Base or exact prefix unrolling + CallNode soundness + Inv entry.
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
        let _ = writeln!(s, "(assert (not (Inv {init_args})))");
    } else {
        for line in &trace.decls {
            let _ = writeln!(s, "{line}");
        }
        let mut goal: Vec<String> = (0..=prefix_steps)
            .map(|t| format!("(> p{t}_{sv} 0)"))
            .collect();
        goal.extend(trace.call_checks);
        goal.push(format!(
            "(Inv {})",
            fmt_vars(&format!("p{prefix_steps}_"), width)
        ));
        let _ = writeln!(s, "(assert (not {}))", fmt_and(&goal));
    }
    let _ = writeln!(s, "(check-sat) ; expected: unsat\n(pop 1)\n");

    // VC2: Hierarchical inductive step across all reachable ops and all CALL nodes.
    let nonneg: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    let x_vars = fmt_vars("x", width);
    let mut disj = Vec::new();
    collect_hier_step_obligations(steps, width, &can_pos, &x_vars, &mut disj);
    let _ = writeln!(
        s,
        "; VC2 (Hierarchical Inductive Step across Ops & CallNodes)\n(push 1)"
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let _ = writeln!(s, "(declare-const done Int)");
    let mut conj = nonneg.clone();
    conj.push("(>= done 0)".into());
    conj.push(format!("(Inv {x_vars})"));
    conj.push(fmt_or(&disj));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
        fmt_and(&conj)
    );

    // VC3: Safety Inv(x) /\ x >= 0 => x_sv > 0.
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
    Some(())
}

fn emit_hier_periodic_orbit_vcs(
    s: &mut String,
    width: usize,
    steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    po: &PeriodicOrbitCert,
) -> Option<()> {
    let total = po.prefix_steps.checked_add(po.period)?;
    if po.period == 0 {
        return None;
    }
    let mut trace = UnrollTrace::new(width);
    let _end = trace.unroll_passes(steps, initial, total).ok()?;

    let _ = writeln!(
        s,
        "; Exact hierarchical unrolling of prefix ({}) + period ({}) = {total} passes",
        po.prefix_steps, po.period
    );
    for line in &trace.decls {
        let _ = writeln!(s, "{line}");
    }
    let _ = writeln!(s);

    // VC1: Safety x_sv >= 1 across every pass 0..=prefix+period.
    let pos_all: Vec<String> = (0..=total).map(|t| format!("(>= p{t}_{sv} 1)")).collect();
    let _ = writeln!(
        s,
        "; VC1 (Trajectory Safety): x{sv} >= 1 at every pass 0..={total}\n\
         (push 1)\n(assert (not {}))\n(check-sat) ; expected: unsat\n(pop 1)\n",
        fmt_and(&pos_all)
    );

    // VC2: Exact loop closure state_{prefix + period} = state_{prefix}.
    let eqs: Vec<String> = (0..width)
        .map(|v| format!("(= p{total}_{v} p{}_{v})", po.prefix_steps))
        .collect();
    let _ = writeln!(
        s,
        "; VC2 (Loop Closure): state_{total} = state_{}\n\
         (push 1)\n(assert (not {}))\n(check-sat) ; expected: unsat\n(pop 1)\n",
        po.prefix_steps,
        fmt_and(&eqs)
    );

    // VC3: Every CallNode iteration count matches its exact budget/guard termination condition.
    let _ = writeln!(
        s,
        "; VC3 (CallNode Exact Budget/Guard Termination): {} checks\n\
         (push 1)\n(assert (not {}))\n(check-sat) ; expected: unsat\n(pop 1)",
        trace.call_checks.len(),
        fmt_and(&trace.call_checks)
    );
    Some(())
}

/// Export a complete, self-contained `(set-logic LIA)` SMT-LIB2 proof script for ANY `RegionIr`
/// (flat L0/D0 OR hierarchical `depth >= 1` `CALL` region).
#[must_use]
pub fn export_smt2_region_theorem(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Option<String> {
    if let Some(ops) = region.flat_ops() {
        return Some(super::export_smt2_theorem(ops, region.width, initial, cert));
    }
    if region.width == 0 || initial.len() != region.width || cert.stop_var >= region.width {
        return None;
    }
    if let ProofAxiom::HierSinkProjected { kept_vars, inner } = &cert.axiom {
        let proj = crate::hierarchy::hier_slice::validate_and_project_hier_slice(
            region,
            initial,
            cert.stop_var,
            kept_vars,
        )
        .ok()?;
        let inner_cert = crate::hierarchy::hier_slice::make_inner_region_cert(&proj, inner);
        let inner_smt =
            export_smt2_region_theorem(&proj.slice.sliced_ir, &proj.initial, &inner_cert)?;
        return Some(format!(
            "; HierSinkProjected kept_vars={kept_vars:?} (width {} -> {}, depth {} -> {})\n{inner_smt}",
            region.width, proj.slice.sliced_ir.width, region.depth, proj.slice.sliced_ir.depth
        ));
    }
    if let ProofAxiom::HierBackwardBasin(hbb) = &cert.axiom {
        if !crate::l0::hier_past_basin::verify_hier_backward_basin_cert(region, initial, hbb) {
            return None;
        }
        if let crate::l0::hier_past_basin::HierBackwardBasinKind::StutteringFlatBasin {
            flat_cert,
            ..
        } = &hbb.kind
        {
            let flat = crate::hierarchy::l1_flatten::flatten_l1_to_l0(region)?;
            let flat_init = flat.map_initial(initial)?;
            let flat_sv = *flat.orig_to_flat.get(hbb.stop_var)?;
            let flat_pcert = ProofCertificate {
                pid: flat.pid_dec.clone(),
                width: flat.flat_width,
                stop_var: flat_sv,
                initial: flat_init.iter().map(Nat::to_decimal_string).collect(),
                ops_count: flat.flat_ops.len(),
                axiom: ProofAxiom::BackwardBasinSaturation(flat_cert.clone()),
            };
            let smt = super::export_smt2_theorem(
                &flat.flat_ops,
                flat.flat_width,
                &flat_init,
                &flat_pcert,
            );
            return Some(format!(
                "; HierBackwardBasin (StutteringFlatBasin orig_sv={} -> flat_sv={flat_sv})\n{smt}",
                hbb.stop_var
            ));
        }
        return None;
    }
    let sv = cert.stop_var;
    let axiom_label = match &cert.axiom {
        ProofAxiom::NoReachableConsumer => "NoReachableConsumer".to_string(),
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            format!("RecurrentGuardLock(prefix_steps={prefix_steps})")
        }
        ProofAxiom::PeriodicOrbit(po) => {
            format!(
                "PeriodicOrbit(prefix={}, period={})",
                po.prefix_steps, po.period
            )
        }
        ProofAxiom::HierarchicalItsSummary(hi) => {
            format!(
                "HierarchicalItsSummary(prefix={}, calls={})",
                hi.prefix_steps,
                hi.call_summaries.len()
            )
        }
        ProofAxiom::HierarchicalMultiLocIts(hml) => {
            format!("HierarchicalMultiLocIts(prefix={})", hml.prefix_steps)
        }
        _ => return None,
    };

    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let mut comp = Compiler {
        next_op: 0,
        width: region.width,
    };
    let root_steps = comp.compile(region, &id_map);

    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "; Auto-generated by Blind Hierarchical SMT-LIB2 Formal Proof Exporter (zero-float, pure LIA)\n\
         ; PID: {} | width: {} | depth: {} | stop_var: {sv} | axiom: {axiom_label}\n\
         (set-logic LIA)\n",
        cert.pid.as_deref().unwrap_or("custom"),
        region.width,
        region.depth
    );
    let params = fmt_params(region.width);
    emit_all_op_funs(&mut s, &root_steps, region.width, &params);
    let _ = writeln!(s);

    match &cert.axiom {
        ProofAxiom::NoReachableConsumer => {
            emit_hier_support_vcs(&mut s, region, &root_steps, initial, sv, 0)?;
        }
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            emit_hier_support_vcs(&mut s, region, &root_steps, initial, sv, *prefix_steps)?;
        }
        ProofAxiom::PeriodicOrbit(po) => {
            emit_hier_periodic_orbit_vcs(&mut s, region.width, &root_steps, initial, sv, po)?;
        }
        ProofAxiom::HierarchicalItsSummary(hi) => {
            super::hier_its::emit_smt2_hier_its(&mut s, region, &root_steps, initial, sv, hi)?;
        }
        ProofAxiom::HierarchicalMultiLocIts(hml) => {
            super::hier_multiloc::emit_smt2_hier_multiloc(
                &mut s,
                region,
                &root_steps,
                initial,
                sv,
                hml,
            )?;
        }
        _ => return None,
    }
    Some(s)
}
