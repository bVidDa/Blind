//! Cascading constant-guard projection (`ProofAxiom::ConstGuardProjected`) across flat L0/D0 axioms.
//!
//! Identifies variables whose initial sign is invariant across all live operations:
//! - `pos_guards`: `initial[g] > 0` and `g` is never consumed as a source by any live op, so
//!   `st.x_g > 0` forever and `g` can be stripped from every live op's guard list.
//! - `zero_guards`: `initial[z] == 0` and `z` is never written as a target by any live op, so
//!   `st.x_z == 0` forever and any op guarded by `z` never fires and can be dropped.
//!
//! Eliminating dead ops can expose additional constant guards in cascade. The simplified program
//! has strictly fewer ops or strictly fewer guard checks while satisfying
//! `constInv st -> stepPass st = subStepPass st` identically.

use blind_bigint::Nat;
use blind_ir::CompactOp;
use core::fmt::Write;
use smallvec::SmallVec;

use crate::lean4_export::common::{
    and_omega, dedup_guards, emit_op_split_leaves, emit_runsteps_ind,
};
use crate::proof_cert::{
    prove_never_certificate, verify_proof_certificate, ProofAxiom, ProofCertificate, ProofError,
};
use crate::smt2_export::common::{emit_transition_system_prefixed, fmt_and, fmt_params, fmt_vars};

/// Result of validating and simplifying a program using constant guards.
#[derive(Clone, Debug)]
pub struct ConstGuardSimplified {
    pub ops: Vec<CompactOp>,
    pub op_map: Vec<Option<usize>>,
}

fn is_sorted_in_bounds(xs: &[usize], width: usize) -> bool {
    xs.iter().all(|&v| v < width) && xs.windows(2).all(|w| w[0] < w[1])
}

/// Independently validate `(pos_guards, zero_guards)` and return the simplified flat sub-program.
pub fn validate_and_simplify_const_guards(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    pos_guards: &[usize],
    zero_guards: &[usize],
) -> Result<ConstGuardSimplified, ProofError> {
    if width == 0 || initial.len() != width || stop_var >= width {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    if (pos_guards.is_empty() && zero_guards.is_empty())
        || !is_sorted_in_bounds(pos_guards, width)
        || !is_sorted_in_bounds(zero_guards, width)
    {
        return Err(ProofError::InvalidConstGuardCertificate);
    }
    let mut is_pos = vec![false; width];
    let mut is_zero = vec![false; width];
    for &g in pos_guards {
        if initial[g].is_zero() {
            return Err(ProofError::InvalidConstGuardCertificate);
        }
        is_pos[g] = true;
    }
    for &z in zero_guards {
        if is_pos[z] || !initial[z].is_zero() {
            return Err(ProofError::InvalidConstGuardCertificate);
        }
        is_zero[z] = true;
    }

    let mut sub_ops = Vec::with_capacity(ops.len());
    let mut op_map = Vec::with_capacity(ops.len());
    let mut simplified_any = false;

    for op in ops {
        if op.guard_slice().iter().any(|&g| is_zero[g as usize]) {
            op_map.push(None);
            simplified_any = true;
            continue;
        }
        // Live op: must not consume any `pos_guard` or write to any `zero_guard`.
        if op.src_slice().iter().any(|&s| is_pos[s as usize])
            || op.target_slice().iter().any(|&t| is_zero[t as usize])
        {
            return Err(ProofError::InvalidConstGuardCertificate);
        }
        let mut kept_guards: SmallVec<[u32; 2]> = SmallVec::new();
        for &g in op.guard_slice() {
            if is_pos[g as usize] {
                simplified_any = true;
            } else {
                kept_guards.push(g);
            }
        }
        op_map.push(Some(sub_ops.len()));
        sub_ops.push(CompactOp::from_slices(
            op.src_slice(),
            &kept_guards,
            op.target_slice(),
        ));
    }

    if !simplified_any {
        return Err(ProofError::InvalidConstGuardCertificate);
    }
    Ok(ConstGuardSimplified {
        ops: sub_ops,
        op_map,
    })
}

/// Discover cascading `(pos_guards, zero_guards)` and attempt to prove the simplified sub-program.
#[must_use]
pub fn try_prove_never_const_guard(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ProofAxiom> {
    if width == 0 || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let mut live = vec![true; ops.len()];
    let mut is_pos = vec![false; width];
    let mut is_zero = vec![false; width];

    loop {
        let mut is_src = vec![false; width];
        let mut is_tgt = vec![false; width];
        let mut is_grd = vec![false; width];
        for (i, op) in ops.iter().enumerate() {
            if !live[i] {
                continue;
            }
            for &s in op.src_slice() {
                is_src[s as usize] = true;
            }
            for &t in op.target_slice() {
                is_tgt[t as usize] = true;
            }
            for &g in op.guard_slice() {
                let gu = g as usize;
                if !is_pos[gu] && !is_zero[gu] {
                    is_grd[gu] = true;
                }
            }
        }
        let mut changed = false;
        for v in 0..width {
            if !is_grd[v] {
                continue;
            }
            if initial[v].is_zero() && !is_tgt[v] && !is_zero[v] {
                is_zero[v] = true;
                changed = true;
            } else if !initial[v].is_zero() && !is_src[v] && !is_pos[v] {
                is_pos[v] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
        for (i, op) in ops.iter().enumerate() {
            if live[i] && op.guard_slice().iter().any(|&g| is_zero[g as usize]) {
                live[i] = false;
            }
        }
    }

    let pos_guards: Vec<usize> = (0..width).filter(|&v| is_pos[v]).collect();
    let zero_guards: Vec<usize> = (0..width).filter(|&v| is_zero[v]).collect();
    let simp = validate_and_simplify_const_guards(
        ops,
        width,
        initial,
        stop_var,
        &pos_guards,
        &zero_guards,
    )
    .ok()?;

    let inner_cert = prove_never_certificate(&simp.ops, width, initial, stop_var, None)?;
    if matches!(inner_cert.axiom, ProofAxiom::SemigroupGrowthWitness { .. }) {
        return None;
    }
    Some(ProofAxiom::ConstGuardProjected {
        pos_guards,
        zero_guards,
        inner: Box::new(inner_cert.axiom),
    })
}

/// Independently micro-verify a `ProofAxiom::ConstGuardProjected` certificate.
pub fn verify_const_guard_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    pos_guards: &[usize],
    zero_guards: &[usize],
    inner: &ProofAxiom,
) -> Result<(), ProofError> {
    if matches!(
        inner,
        ProofAxiom::SemigroupGrowthWitness { .. }
            | ProofAxiom::HierarchicalItsSummary(_)
            | ProofAxiom::HierarchicalMultiLocIts(_)
            | ProofAxiom::HierSinkProjected { .. }
            | ProofAxiom::HierBackwardBasin(_)
    ) {
        return Err(ProofError::InvalidConstGuardCertificate);
    }
    let simp =
        validate_and_simplify_const_guards(ops, width, initial, stop_var, pos_guards, zero_guards)?;
    let inner_cert = make_inner_cert(&simp, width, initial, stop_var, inner);
    verify_proof_certificate(&simp.ops, width, initial, &inner_cert)
        .map_err(|_| ProofError::InvalidConstGuardCertificate)
}

fn make_inner_cert(
    simp: &ConstGuardSimplified,
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    inner: &ProofAxiom,
) -> ProofCertificate {
    ProofCertificate {
        pid: None,
        width,
        stop_var,
        initial: initial.iter().map(Nat::to_decimal_string).collect(),
        ops_count: simp.ops.len(),
        axiom: inner.clone(),
    }
}

fn emit_dead_op_lift(
    s: &mut String,
    guards: &[usize],
    zero_guards: &[usize],
    idx: usize,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    let g = guards[idx];
    if zero_guards.contains(&g) {
        let _ = writeln!(
            s,
            "{ind}have hg{idx} : ¬ (st.x{g} > 0) := by omega\n{ind}simp only [hg{idx}, ite_false]"
        );
        return;
    }
    let _ = writeln!(s, "{ind}by_cases hg{idx} : st.x{g} > 0");
    let _ = writeln!(s, "{ind}· simp only [hg{idx}, ite_true]");
    emit_dead_op_lift(s, guards, zero_guards, idx + 1, ind_n + 2);
    let _ = writeln!(s, "{ind}· simp only [hg{idx}, ite_false]");
}

fn emit_live_op_lift(
    s: &mut String,
    guards: &[usize],
    pos_guards: &[usize],
    delta: Option<(usize, usize)>,
    idx: usize,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == guards.len() {
        if let Some((a, b)) = delta {
            let _ = writeln!(
                s,
                "{ind}by_cases hd : st.x{a} <= st.x{b}\n{ind}· simp only [hd, ite_true]\n{ind}· simp only [hd, ite_false]"
            );
        }
        return;
    }
    let g = guards[idx];
    if pos_guards.contains(&g) {
        let _ = writeln!(
            s,
            "{ind}have hg{idx} : st.x{g} > 0 := by omega\n{ind}simp only [hg{idx}, ite_true]"
        );
        emit_live_op_lift(s, guards, pos_guards, delta, idx + 1, ind_n);
    } else {
        let _ = writeln!(s, "{ind}by_cases hg{idx} : st.x{g} > 0");
        let _ = writeln!(s, "{ind}· simp only [hg{idx}, ite_true]");
        emit_live_op_lift(s, guards, pos_guards, delta, idx + 1, ind_n + 2);
        let _ = writeln!(s, "{ind}· simp only [hg{idx}, ite_false]");
    }
}

/// Emit the zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 proof body for `ConstGuardProjected`.
#[must_use]
pub fn emit_lean4_const_guard_body(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pos_guards: &[usize],
    zero_guards: &[usize],
    inner: &ProofAxiom,
) -> String {
    let simp = validate_and_simplify_const_guards(ops, width, initial, sv, pos_guards, zero_guards)
        .expect("verified const guard projection");
    let inner_lean = crate::lean4_export::export_lean4_theorem(
        &simp.ops,
        width,
        initial,
        &make_inner_cert(&simp, width, initial, sv, inner),
    );
    let mut sub_body = inner_lean.replacen("namespace BlindCert", "namespace CgSub", 1);
    if let Some(pos) = sub_body.rfind("end BlindCert") {
        sub_body.replace_range(pos..pos + "end BlindCert".len(), "end CgSub");
    }
    let mut s = String::with_capacity(sub_body.len() + 3072);
    s.push_str(&sub_body);

    let lift_fields: Vec<String> = (0..width).map(|v| format!("x{v} := st.x{v}")).collect();
    let _ = writeln!(
        s,
        "\ndef liftState (st : State) : CgSub.State :=\n  {{ {} }}\n\n\
         theorem lift_init : liftState initState = CgSub.initState := rfl\n",
        lift_fields.join(", ")
    );

    let mut inv_cl: Vec<String> = pos_guards.iter().map(|&g| format!("st.x{g} > 0")).collect();
    inv_cl.extend(zero_guards.iter().map(|&z| format!("st.x{z} = 0")));
    let n_cl = inv_cl.len();
    let _ = writeln!(
        s,
        "def constInv (st : State) : Prop :=\n  {}\n\n\
         theorem constInv_init : constInv initState := by\n  simp only [constInv, initState]\n  {}\n",
        inv_cl.join(" ∧ "),
        and_omega(n_cl)
    );

    let leaf = format!(
        "simp only [constInv] at *; (try dsimp only); {}",
        and_omega(n_cl)
    );
    for (i, op) in ops.iter().enumerate() {
        let _ = writeln!(
            s,
            "theorem constInv_stepOp{i} (st : State) (h : constInv st) : constInv (stepOp{i} st) := by\n  unfold stepOp{i}"
        );
        emit_op_split_leaves(s_mut(&mut s), op, None, 2, &leaf);
        let _ = writeln!(s);

        let guards = dedup_guards(op);
        let delta = (op.nsrc == 2 && op.sources[0] != op.sources[1])
            .then_some((op.sources[0] as usize, op.sources[1] as usize));
        match simp.op_map[i] {
            None => {
                let _ = writeln!(
                    s,
                    "theorem lift_stepOp{i} (st : State) (h : constInv st) : liftState (stepOp{i} st) = liftState st := by\n  unfold stepOp{i} liftState\n  simp only [constInv] at h\n  try dsimp only"
                );
                emit_dead_op_lift(&mut s, &guards, zero_guards, 0, 2);
                let _ = writeln!(s);
            }
            Some(j) => {
                if guards.is_empty() && delta.is_none() {
                    let _ = writeln!(
                        s,
                        "theorem lift_stepOp{i} (st : State) (_h : constInv st) : liftState (stepOp{i} st) = CgSub.stepOp{j} (liftState st) := rfl\n"
                    );
                } else if guards.iter().any(|g| pos_guards.contains(g)) {
                    let _ = writeln!(
                        s,
                        "theorem lift_stepOp{i} (st : State) (h : constInv st) : liftState (stepOp{i} st) = CgSub.stepOp{j} (liftState st) := by\n  unfold stepOp{i} CgSub.stepOp{j} liftState\n  simp only [constInv] at h\n  try dsimp only"
                    );
                    emit_live_op_lift(&mut s, &guards, pos_guards, delta, 0, 2);
                    let _ = writeln!(s);
                } else {
                    let _ = writeln!(
                        s,
                        "theorem lift_stepOp{i} (st : State) (_h : constInv st) : liftState (stepOp{i} st) = CgSub.stepOp{j} (liftState st) := by\n  unfold stepOp{i} CgSub.stepOp{j} liftState\n  try dsimp only"
                    );
                    emit_live_op_lift(&mut s, &guards, pos_guards, delta, 0, 2);
                    let _ = writeln!(s);
                }
            }
        }
    }

    let step_body = if ops.is_empty() {
        "exact h".into()
    } else {
        format!(
            "unfold stepPass\n  exact {}",
            (0..ops.len()).fold("h".to_string(), |a, i| format!(
                "constInv_stepOp{i} _ ({a})"
            ))
        )
    };
    let _ = writeln!(
        s,
        "theorem constInv_stepPass (st : State) (h : constInv st) : constInv (stepPass st) := by\n  {step_body}\n"
    );
    emit_runsteps_ind(&mut s, "constInv", "constInv");

    if ops.is_empty() {
        let _ = writeln!(
            s,
            "theorem lift_stepPass (st : State) (_h : constInv st) : liftState (stepPass st) = CgSub.stepPass (liftState st) := rfl\n"
        );
    } else {
        let _ = writeln!(
            s,
            "theorem lift_stepPass (st : State) (h : constInv st) : liftState (stepPass st) = CgSub.stepPass (liftState st) := by\n  unfold stepPass CgSub.stepPass\n  have hc0 := h"
        );
        let mut cur = "st".to_string();
        for i in 0..(ops.len() - 1) {
            let _ = writeln!(s, "  have hc{} := constInv_stepOp{i} ({cur}) hc{i}", i + 1);
            cur = format!("stepOp{i} ({cur})");
        }
        let rws: Vec<String> = (0..ops.len())
            .rev()
            .map(|i| format!("lift_stepOp{i} _ hc{i}"))
            .collect();
        let _ = writeln!(s, "  rw [{}]\n", rws.join(", "));
    }

    let _ = writeln!(
        s,
        "theorem lift_runSteps (t : Nat) (st : State) (h : constInv st) :\n    \
           liftState (runSteps t st) = CgSub.runSteps t (liftState st) := by\n  \
           induction t generalizing st with\n  | zero => rfl\n  | succ n ih =>\n    \
             simp only [runSteps, CgSub.runSteps]\n    \
             rw [ih (stepPass st) (constInv_stepPass st h), lift_stepPass st h]\n\n\
         theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  \
           have hsub : (CgSub.runSteps t CgSub.initState).x{sv} > 0 := CgSub.never_zero t\n  \
           have hlift : liftState (runSteps t initState) = CgSub.runSteps t CgSub.initState := by\n    \
             rw [lift_runSteps t initState constInv_init, lift_init]\n  \
           have hfield : (liftState (runSteps t initState)).x{sv} = (runSteps t initState).x{sv} := rfl\n  \
           rw [← hfield, hlift]\n  exact hsub"
    );
    s
}

#[inline]
fn s_mut(s: &mut String) -> &mut String {
    s
}

/// Emit a self-contained pure-`(set-logic LIA)` SMT-LIB2 proof module for `ConstGuardProjected`.
#[allow(clippy::too_many_arguments)]
#[must_use]
pub fn emit_smt2_const_guard_module(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    pos_guards: &[usize],
    zero_guards: &[usize],
    inner: &ProofAxiom,
) -> String {
    let simp = validate_and_simplify_const_guards(ops, width, initial, sv, pos_guards, zero_guards)
        .expect("verified const guard projection");
    let inner_smt = crate::smt2_export::export_smt2_theorem(
        &simp.ops,
        width,
        initial,
        &make_inner_cert(&simp, width, initial, sv, inner),
    );
    let mut s = String::with_capacity(inner_smt.len() + 4096);
    let _ = writeln!(
        s,
        "; Auto-generated by Blind SMT-LIB2 Formal Proof Exporter (zero-float, pure LIA)\n\
         ; PID: {} | width: {width} | stop_var: {sv} | axiom: ConstGuardProjected(pos={pos_guards:?}, zero={zero_guards:?})\n(set-logic LIA)\n",
        pid.unwrap_or("custom")
    );
    let pfx = format!("cg{width}");
    emit_transition_system_prefixed(&mut s, ops, width, &format!("{pfx}_"));
    for line in inner_smt.lines() {
        if line.trim() != "(set-logic LIA)" {
            let _ = writeln!(s, "{line}");
        }
    }
    let mut inv_cl: Vec<String> = pos_guards.iter().map(|&g| format!("(> x{g} 0)")).collect();
    inv_cl.extend(zero_guards.iter().map(|&z| format!("(= x{z} 0)")));
    let _ = writeln!(
        s,
        "\n(define-fun ConstInv ({}) Bool\n  {}\n)",
        fmt_params(width),
        fmt_and(&inv_cl)
    );
    let init_args = (0..width)
        .map(|v| initial[v].to_decimal_string())
        .collect::<Vec<_>>()
        .join(" ");
    let _ = writeln!(
        s,
        "\n; VC_const_guard_init: ConstInv(init)\n(push 1)\n(assert (not (ConstInv {init_args})))\n(check-sat) ; expected: unsat\n(pop 1)"
    );
    let _ = writeln!(
        s,
        "\n; VC_const_guard_commutation: ConstInv(x) => ConstInv({pfx}_stepPass(x)) /\\ {pfx}_stepPass(x) == stepPass(x)\n(push 1)"
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let x_args = fmt_vars("x", width);
    let nx_args: Vec<String> = (0..width)
        .map(|v| format!("({pfx}_stepPass_{v} {x_args})"))
        .collect();
    let mut post = vec![format!("(ConstInv {})", nx_args.join(" "))];
    for v in 0..width {
        post.push(format!(
            "(= ({pfx}_stepPass_{v} {x_args}) (stepPass_{v} {x_args}))"
        ));
    }
    let mut conj: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    conj.push(format!("(ConstInv {x_args})"));
    conj.push(format!("(not {})", fmt_and(&post)));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)",
        fmt_and(&conj)
    );
    s
}
