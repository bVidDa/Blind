//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof compiler for hierarchical
//! (`depth >= 1`) `RegionIr` programs containing nested `CALL` loops.
//!
//! Each `CallNode` is compiled bottom-up in root coordinates into:
//! - `def stepBody_k (st : State) : State`
//! - `def runCall_k : Nat -> State -> State` (or guarded `Nat -> Nat -> State -> State × Nat`)
//! - `def stepCall_k (st : State) : State`
//!
//! Emits constructive inductive proofs (`omega`, `decide`, `induction`, `split`, `rw`) of
//! `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0`.

use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use core::fmt::Write;

use super::common::{
    and_omega, emit_check_prefix_pos_def, emit_check_prefix_pos_sound, emit_init_state,
    emit_op_split_leaves, emit_prefix_pos_full, emit_runsteps_ind, emit_runsteps_lemmas,
    emit_state_struct, emit_step_op_def, emit_step_pass_and_run_steps,
};
use crate::hierarchy::hier_prove::region_support_closure;
use crate::l0::periodic_orbit::PeriodicOrbitCert;
use crate::literal::eval_region_literal;
use crate::proof_cert::{ProofAxiom, ProofCertificate};

pub(super) enum CompiledStep {
    Op {
        id: usize,
        op: CompactOp,
    },
    Call {
        id: usize,
        timer: usize,
        guard: Option<usize>,
        counter: Option<usize>,
        body: Vec<CompiledStep>,
    },
}

struct CompilerState {
    next_op: usize,
    next_call: usize,
}

impl CompilerState {
    fn compile_region(&mut self, region: &RegionIr, map: &[u32]) -> Vec<CompiledStep> {
        let mut out = Vec::new();
        for item in &region.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    for op in ops {
                        let id = self.next_op;
                        self.next_op += 1;
                        out.push(CompiledStep::Op {
                            id,
                            op: op.remap(map),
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
                    let body = self.compile_region(child, &sub_map);
                    let id = self.next_call;
                    self.next_call += 1;
                    out.push(CompiledStep::Call {
                        id,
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

fn step_fn_name(step: &CompiledStep) -> String {
    match step {
        CompiledStep::Op { id, .. } => format!("stepOp_{id}"),
        CompiledStep::Call { id, .. } => format!("stepCall_{id}"),
    }
}

fn compose_steps(steps: &[CompiledStep], init_expr: &str) -> String {
    steps.iter().fold(init_expr.to_string(), |acc, stp| {
        format!("{} ({acc})", step_fn_name(stp))
    })
}

fn emit_step_defs(s: &mut String, width: usize, steps: &[CompiledStep]) {
    for step in steps {
        match step {
            CompiledStep::Op { id, op } => {
                emit_step_op_def(s, &format!("stepOp_{id}"), width, op);
            }
            CompiledStep::Call {
                id,
                timer,
                guard,
                counter,
                body,
            } => {
                emit_step_defs(s, width, body);
                let body_expr = compose_steps(body, "st");
                let _ = writeln!(
                    s,
                    "\ndef stepBody_{id} (st : State) : State := {body_expr}\n"
                );
                if let Some(gv) = *guard {
                    let _ = writeln!(s, "def runCall_{id} : Nat -> Nat -> State -> (State × Nat)");
                    let _ = writeln!(s, "  | 0, done, st => (st, done)");
                    let _ = writeln!(s, "  | n + 1, done, st =>");
                    let _ = writeln!(s, "    if st.x{gv} > 0 then");
                    let _ = writeln!(s, "      runCall_{id} n (done + 1) (stepBody_{id} st)");
                    let _ = writeln!(s, "    else");
                    let _ = writeln!(s, "      (st, done)\n");
                    let upd = match *counter {
                        Some(cv) => format!(
                            "{{ res.1 with x{timer} := res.1.x{timer} - res.2, x{cv} := res.1.x{cv} + res.2 }}"
                        ),
                        None => format!("{{ res.1 with x{timer} := res.1.x{timer} - res.2 }}"),
                    };
                    let _ = writeln!(s, "def stepCall_{id} (st : State) : State :=");
                    let _ = writeln!(s, "  if st.x{timer} > 0 then");
                    let _ = writeln!(s, "    if st.x{gv} > 0 then");
                    let _ = writeln!(s, "      let res := runCall_{id} st.x{timer} 0 st");
                    let _ = writeln!(s, "      {upd}");
                    let _ = writeln!(s, "    else st");
                    let _ = writeln!(s, "  else st\n");
                } else {
                    let _ = writeln!(s, "def runCall_{id} : Nat -> State -> State");
                    let _ = writeln!(s, "  | 0, st => st");
                    let _ = writeln!(s, "  | n + 1, st => runCall_{id} n (stepBody_{id} st)\n");
                    let upd = match *counter {
                        Some(cv) => format!(
                            "{{ st' with x{timer} := st'.x{timer} - st.x{timer}, x{cv} := st'.x{cv} + st.x{timer} }}"
                        ),
                        None => format!("{{ st' with x{timer} := st'.x{timer} - st.x{timer} }}"),
                    };
                    let _ = writeln!(s, "def stepCall_{id} (st : State) : State :=");
                    let _ = writeln!(s, "  if st.x{timer} > 0 then");
                    let _ = writeln!(s, "    let st' := runCall_{id} st.x{timer} st");
                    let _ = writeln!(s, "    {upd}");
                    let _ = writeln!(s, "  else st\n");
                }
            }
        }
    }
}

fn emit_prefix_pos_defs(s: &mut String, sv: usize) {
    emit_check_prefix_pos_def(s, sv);
    emit_check_prefix_pos_sound(s, sv);
}

pub(super) fn emit_prefix_pos(s: &mut String, sv: usize, p_expr: &str) {
    emit_prefix_pos_full(s, sv, p_expr);
}

fn emit_step_inv_lemmas(
    s: &mut String,
    steps: &[CompiledStep],
    can_pos: &[bool],
    pred: &str,
    pfx: &str,
    n_clauses: usize,
) {
    let leaf = format!("simp only [{pred}] at *; {}", and_omega(n_clauses));
    let conj = and_omega(n_clauses);
    for step in steps {
        match step {
            CompiledStep::Op { id, op } => {
                let _ = writeln!(s, "theorem {pfx}_stepOp_{id} (st : State) (h : {pred} st) : {pred} (stepOp_{id} st) := by");
                let _ = writeln!(s, "  unfold stepOp_{id}");
                emit_op_split_leaves(s, op, None, 2, &leaf);
                let _ = writeln!(s);
            }
            CompiledStep::Call {
                id,
                timer,
                guard,
                body,
                ..
            } => {
                let reachable = can_pos[*timer] && guard.is_none_or(|g| can_pos[g]);
                if reachable {
                    emit_step_inv_lemmas(s, body, can_pos, pred, pfx, n_clauses);
                    let chain = body.iter().fold("h".to_string(), |acc, stp| {
                        format!("{pfx}_{} _ ({acc})", step_fn_name(stp))
                    });
                    let _ = writeln!(s, "theorem {pfx}_stepBody_{id} (st : State) (h : {pred} st) : {pred} (stepBody_{id} st) := by");
                    let _ = writeln!(s, "  unfold stepBody_{id}");
                    let _ = writeln!(s, "  exact {chain}\n");
                    if guard.is_some() {
                        let _ = writeln!(s, "theorem {pfx}_runCall_{id} (n done : Nat) (st : State) (h : {pred} st) :");
                        let _ = writeln!(s, "    {pred} (runCall_{id} n done st).1 := by");
                        let _ = writeln!(s, "  induction n generalizing done st with");
                        let _ = writeln!(s, "  | zero => exact h");
                        let _ = writeln!(s, "  | succ m ih =>");
                        let _ = writeln!(s, "    simp only [runCall_{id}]");
                        let _ = writeln!(s, "    split");
                        let _ = writeln!(s, "    · exact ih (done + 1) (stepBody_{id} st) ({pfx}_stepBody_{id} st h)");
                        let _ = writeln!(s, "    · exact h\n");
                        let _ = writeln!(s, "theorem {pfx}_stepCall_{id} (st : State) (h : {pred} st) : {pred} (stepCall_{id} st) := by");
                        let _ = writeln!(s, "  unfold stepCall_{id}");
                        let _ = writeln!(s, "  split");
                        let _ = writeln!(s, "  · split");
                        let _ =
                            writeln!(s, "    · have hr := {pfx}_runCall_{id} st.x{timer} 0 st h");
                        let _ = writeln!(s, "      dsimp only");
                        let _ = writeln!(s, "      simp only [{pred}] at hr ⊢");
                        let _ = writeln!(s, "      {conj}");
                        let _ = writeln!(s, "    · exact h");
                        let _ = writeln!(s, "  · exact h\n");
                    } else {
                        let _ = writeln!(
                            s,
                            "theorem {pfx}_runCall_{id} (n : Nat) (st : State) (h : {pred} st) :"
                        );
                        let _ = writeln!(s, "    {pred} (runCall_{id} n st) := by");
                        let _ = writeln!(s, "  induction n generalizing st with");
                        let _ = writeln!(s, "  | zero => exact h");
                        let _ = writeln!(s, "  | succ m ih => exact ih (stepBody_{id} st) ({pfx}_stepBody_{id} st h)\n");
                        let _ = writeln!(s, "theorem {pfx}_stepCall_{id} (st : State) (h : {pred} st) : {pred} (stepCall_{id} st) := by");
                        let _ = writeln!(s, "  unfold stepCall_{id}");
                        let _ = writeln!(s, "  split");
                        let _ = writeln!(s, "  · have hr := {pfx}_runCall_{id} st.x{timer} st h");
                        let _ = writeln!(s, "    dsimp only");
                        let _ = writeln!(s, "    simp only [{pred}] at hr ⊢");
                        let _ = writeln!(s, "    {conj}");
                        let _ = writeln!(s, "  · exact h\n");
                    }
                } else if !can_pos[*timer] {
                    let _ = writeln!(s, "theorem {pfx}_stepCall_{id} (st : State) (h : {pred} st) : {pred} (stepCall_{id} st) := by");
                    let _ = writeln!(s, "  unfold stepCall_{id}");
                    let _ = writeln!(s, "  split");
                    let _ = writeln!(s, "  · simp only [{pred}] at h; omega");
                    let _ = writeln!(s, "  · exact h\n");
                } else {
                    let _ = writeln!(s, "theorem {pfx}_stepCall_{id} (st : State) (h : {pred} st) : {pred} (stepCall_{id} st) := by");
                    let _ = writeln!(s, "  unfold stepCall_{id}");
                    let _ = writeln!(s, "  split");
                    let _ = writeln!(s, "  · split");
                    let _ = writeln!(s, "    · simp only [{pred}] at h; omega");
                    let _ = writeln!(s, "    · exact h");
                    let _ = writeln!(s, "  · exact h\n");
                }
            }
        }
    }
}

fn step_region_n(region: &RegionIr, initial: &[Nat], count: usize) -> Vec<Nat> {
    if count == 0 {
        return initial.to_vec();
    }
    let bgt = BitBudget::default();
    eval_region_literal(region, initial, &Nat::from_u64(count as u64), None, &bgt)
        .map_or_else(|_| initial.to_vec(), |r| r.values)
}

fn emit_hier_support(
    s: &mut String,
    region: &RegionIr,
    root_steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    prefix_steps: usize,
) {
    let st_ref = step_region_n(region, initial, prefix_steps);
    let can_pos = region_support_closure(region, &st_ref);
    let zeros: Vec<usize> = (0..region.width).filter(|&v| !can_pos[v]).collect();
    let (pred, pfx, init_thm) = if prefix_steps > 0 {
        let _ = writeln!(s, "def lockStep : Nat := {prefix_steps}\n");
        emit_prefix_pos(s, sv, "lockStep");
        ("lockInv", "lockInv", "lock_init")
    } else {
        ("supportInv", "supportInv", "init_inv")
    };
    let mut cl = vec![format!("st.x{sv} > 0")];
    cl.extend(zeros.iter().map(|&v| format!("st.x{v} = 0")));
    let _ = writeln!(
        s,
        "def {pred} (st : State) : Prop :=\n  {}\n",
        cl.join(" ∧ ")
    );
    if prefix_steps > 0 {
        let _ = writeln!(
            s,
            "theorem {init_thm} : {pred} (runSteps lockStep initState) := by"
        );
        let _ = writeln!(s, "  unfold {pred}");
        let _ = writeln!(s, "  decide\n");
    } else {
        let _ = writeln!(s, "theorem {init_thm} : {pred} initState := by");
        let _ = writeln!(s, "  simp only [{pred}, initState]");
        let _ = writeln!(s, "  {}\n", and_omega(cl.len()));
    }
    emit_step_inv_lemmas(s, root_steps, &can_pos, pred, pfx, cl.len());
    let pass_chain = root_steps.iter().fold("h".to_string(), |acc, stp| {
        format!("{pfx}_{} _ ({acc})", step_fn_name(stp))
    });
    let _ = writeln!(
        s,
        "theorem {pfx}_stepPass (st : State) (h : {pred} st) : {pred} (stepPass st) := by"
    );
    let _ = writeln!(s, "  unfold stepPass");
    let _ = writeln!(s, "  exact {pass_chain}\n");
    emit_runsteps_ind(s, pfx, pred);
    let _ = writeln!(
        s,
        "theorem {pfx}_implies_pos (st : State) (h : {pred} st) : st.x{sv} > 0 := by"
    );
    let _ = writeln!(s, "  simp only [{pred}] at h; omega\n");
    if prefix_steps == 0 {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :="
        );
        let _ = writeln!(
            s,
            "  {pfx}_implies_pos _ ({pfx}_runSteps t initState {init_thm})"
        );
    } else {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by"
        );
        let _ = writeln!(s, "  by_cases h : t < lockStep");
        let _ = writeln!(s, "  · exact prefix_pos t h");
        let _ = writeln!(s, "  · have ht : t = lockStep + (t - lockStep) := by omega");
        let _ = writeln!(s, "    rw [ht, runSteps_add]");
        let _ = writeln!(
            s,
            "    exact {pfx}_implies_pos _ ({pfx}_runSteps (t - lockStep) (runSteps lockStep initState) {init_thm})"
        );
    }
}

fn emit_hier_periodic_orbit(
    s: &mut String,
    region: &RegionIr,
    initial: &[Nat],
    sv: usize,
    po: &PeriodicOrbitCert,
) {
    let (pfx, per) = (po.prefix_steps, po.period);
    let anchor_ref = if pfx == 0 {
        let _ = writeln!(s, "def orbitPeriod : Nat := {per}\n");
        emit_prefix_pos_defs(s, sv);
        "initState"
    } else {
        let anchor = step_region_n(region, initial, pfx);
        let flds: Vec<String> = (0..region.width)
            .map(|v| format!("x{v} := {}", anchor[v].to_decimal_string()))
            .collect();
        let _ = writeln!(s, "def prefixSteps : Nat := {pfx}");
        let _ = writeln!(s, "def orbitPeriod : Nat := {per}");
        let _ = writeln!(s, "def anchorState : State := {{ {} }}\n", flds.join(", "));
        emit_prefix_pos(s, sv, "prefixSteps");
        let _ = writeln!(
            s,
            "theorem anchor_eq : runSteps prefixSteps initState = anchorState := by"
        );
        let _ = writeln!(s, "  decide\n");
        "anchorState"
    };
    let _ = writeln!(
        s,
        "theorem anchor_cycle : runSteps orbitPeriod {anchor_ref} = {anchor_ref} := by"
    );
    let _ = writeln!(s, "  decide\n");
    let _ = writeln!(s, "theorem anchor_iter (q : Nat) : runSteps (orbitPeriod * q) {anchor_ref} = {anchor_ref} := by");
    let _ = writeln!(s, "  induction q with");
    let _ = writeln!(s, "  | zero =>");
    let _ = writeln!(s, "    rw [Nat.mul_zero]; rfl");
    let _ = writeln!(s, "  | succ m ih =>");
    let _ = writeln!(
        s,
        "    rw [Nat.mul_succ, Nat.add_comm, runSteps_add, anchor_cycle]"
    );
    let _ = writeln!(s, "    exact ih\n");
    let _ = writeln!(s, "theorem cycle_pos (r : Nat) (hr : r < orbitPeriod) : (runSteps r {anchor_ref}).x{sv} > 0 :=");
    let _ = writeln!(
        s,
        "  checkPrefixPos_sound orbitPeriod {anchor_ref} (by decide) r hr\n"
    );
    let _ = writeln!(
        s,
        "theorem tail_pos (d : Nat) : (runSteps d {anchor_ref}).x{sv} > 0 := by"
    );
    let _ = writeln!(
        s,
        "  have hpos : 0 < orbitPeriod := by unfold orbitPeriod; omega"
    );
    let _ = writeln!(s, "  have hdiv : d = orbitPeriod * (d / orbitPeriod) + d % orbitPeriod := (Nat.div_add_mod d orbitPeriod).symm");
    let _ = writeln!(s, "  rw [hdiv, runSteps_add, anchor_iter]");
    let _ = writeln!(
        s,
        "  exact cycle_pos (d % orbitPeriod) (Nat.mod_lt d hpos)\n"
    );
    if pfx == 0 {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :="
        );
        let _ = writeln!(s, "  tail_pos t");
    } else {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by"
        );
        let _ = writeln!(s, "  by_cases h : t < prefixSteps");
        let _ = writeln!(s, "  · exact prefix_pos t h");
        let _ = writeln!(
            s,
            "  · have ht : t = prefixSteps + (t - prefixSteps) := by omega"
        );
        let _ = writeln!(s, "    rw [ht, runSteps_add, anchor_eq]");
        let _ = writeln!(s, "    exact tail_pos (t - prefixSteps)");
    }
}

/// Fallibly export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof
/// module for ANY `RegionIr` (flat L0/D0 or hierarchical `depth >= 1` `CALL` region).
///
/// Returns `Err` if the certificate axiom has no Lean 4 hierarchical exporter or emission fails
/// (never emitting a silent empty namespace).
pub fn try_export_lean4_region_theorem(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Result<String, String> {
    if let Some(ops) = region.flat_ops() {
        return super::try_export_lean4_theorem(ops, region.width, initial, cert);
    }
    if let ProofAxiom::HierBackwardBasin(hbb) = &cert.axiom {
        return crate::proof_cert::emit_lean4_hier_backward_basin(
            region,
            initial,
            hbb,
            "never_zero",
        )
        .ok_or_else(|| {
            "failed to emit Lean 4 proof for ProofAxiom::HierBackwardBasin".to_string()
        });
    }
    if !matches!(
        cert.axiom,
        ProofAxiom::NoReachableConsumer
            | ProofAxiom::RecurrentGuardLock { .. }
            | ProofAxiom::PeriodicOrbit(_)
            | ProofAxiom::HierarchicalItsSummary(_)
            | ProofAxiom::HierarchicalMultiLocIts(_)
            | ProofAxiom::HierSinkProjected { .. }
    ) {
        return Err(format!(
            "unsupported hierarchical Lean 4 export for axiom {:?}",
            cert.axiom
        ));
    }
    let mut s = String::with_capacity(4096);
    let pid_label = cert.pid.as_deref().unwrap_or("custom");
    let sv = cert.stop_var;
    let _ = writeln!(s, "-- Auto-generated by Blind Hierarchical Lean 4 Core Proof Compiler (zero-float, zero-Mathlib)");
    let _ = writeln!(
        s,
        "-- PID: {pid_label} | width: {} | depth: {} | stop_var: {sv} | cert: {:?}",
        region.width, region.depth, cert.axiom
    );
    let _ = writeln!(s, "namespace BlindCert\n");
    emit_state_struct(&mut s, region.width);
    emit_init_state(&mut s, region.width, initial);

    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let mut comp = CompilerState {
        next_op: 0,
        next_call: 0,
    };
    let root_steps = comp.compile_region(region, &id_map);
    emit_step_defs(&mut s, region.width, &root_steps);

    let pass_expr = compose_steps(&root_steps, "st");
    let _ = writeln!(s);
    emit_step_pass_and_run_steps(&mut s, &pass_expr);
    emit_runsteps_lemmas(&mut s);

    match &cert.axiom {
        ProofAxiom::NoReachableConsumer => {
            emit_hier_support(&mut s, region, &root_steps, initial, sv, 0);
        }
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            emit_hier_support(&mut s, region, &root_steps, initial, sv, *prefix_steps);
        }
        ProofAxiom::PeriodicOrbit(po) => {
            emit_hier_periodic_orbit(&mut s, region, initial, sv, po);
        }
        ProofAxiom::HierarchicalItsSummary(hier_its) => {
            super::hier_its::emit_hier_its_lean4(
                &mut s,
                region,
                &root_steps,
                initial,
                sv,
                hier_its,
            );
        }
        ProofAxiom::HierarchicalMultiLocIts(hier_ml) => {
            super::hier_multiloc::emit_hier_multiloc_lean4(
                &mut s,
                region,
                &root_steps,
                initial,
                sv,
                hier_ml,
            );
        }
        ProofAxiom::HierSinkProjected { kept_vars, inner } => {
            super::hier_slice::emit_hier_sink_projected_lean4(
                &mut s,
                region,
                &root_steps,
                initial,
                sv,
                kept_vars,
                inner,
            );
        }
        _ => unreachable!(),
    }

    let _ = writeln!(s, "\nend BlindCert");
    Ok(s)
}

/// Export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof module
/// for ANY `RegionIr` (flat L0/D0 or hierarchical `depth >= 1` `CALL` region).
///
/// Panics if `cert.axiom` cannot be exported; prefer [`try_export_lean4_region_theorem`].
#[must_use]
pub fn export_lean4_region_theorem(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> String {
    try_export_lean4_region_theorem(region, initial, cert).unwrap_or_else(|e| panic!("{e}"))
}
