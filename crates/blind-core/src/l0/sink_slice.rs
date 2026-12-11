//! General backward sink-slicing (`ProofAxiom::SinkProjected`) across all flat L0/D0 axioms.
//!
//! Computes the exact backward dependency cone `dep[0..width]` of `stop_var`: variables never read
//! as a source or guard of an op touching `dep` are pure write-only sinks. Dropping them yields a
//! strictly smaller sub-program satisfying `proj(stepPass(s)) = subStepPass(proj(s))` identically.

use blind_bigint::Nat;
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::proof_cert::{
    prove_never_certificate, verify_proof_certificate, ProofAxiom, ProofCertificate, ProofError,
};

/// Result of validating and projecting a program onto `kept_vars`.
#[derive(Clone, Debug)]
pub struct ProjectedProgram {
    pub ops: Vec<CompactOp>,
    pub width: usize,
    pub initial: Vec<Nat>,
    pub stop_var: usize,
    pub op_map: Vec<Option<usize>>,
}

/// Compute the minimal sorted backward dependency cone of `stop_var` in `ops`.
#[must_use]
pub fn backward_dep_cone(ops: &[CompactOp], width: usize, stop_var: usize) -> Vec<usize> {
    if width == 0 || stop_var >= width {
        return Vec::new();
    }
    let mut dep = vec![false; width];
    dep[stop_var] = true;
    loop {
        let mut changed = false;
        for op in ops {
            let touches = op
                .src_slice()
                .iter()
                .any(|&v| (v as usize) < width && dep[v as usize])
                || op
                    .target_slice()
                    .iter()
                    .any(|&v| (v as usize) < width && dep[v as usize]);
            if touches {
                for &v in op.src_slice().iter().chain(op.guard_slice()) {
                    if (v as usize) < width && !dep[v as usize] {
                        dep[v as usize] = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    (0..width).filter(|&v| dep[v]).collect()
}

/// Independently validate `kept_vars` (strictly sorted, non-empty, `< width`, contains `stop_var`,
/// backward-closed under `ops`) and return the projected sub-program.
pub fn validate_and_project_sink_slice(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    kept_vars: &[usize],
) -> Result<ProjectedProgram, ProofError> {
    if width == 0 || initial.len() != width || stop_var >= width {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    if kept_vars.is_empty()
        || kept_vars.len() >= width
        || kept_vars.iter().any(|&v| v >= width)
        || !kept_vars.windows(2).all(|w| w[0] < w[1])
    {
        return Err(ProofError::InvalidSinkSliceCertificate);
    }
    let sub_sv = kept_vars
        .binary_search(&stop_var)
        .map_err(|_| ProofError::InvalidSinkSliceCertificate)?;
    let mut remap: Vec<Option<u32>> = vec![None; width];
    for (ni, &ov) in kept_vars.iter().enumerate() {
        remap[ov] = Some(ni as u32);
    }
    if backward_dep_cone(ops, width, stop_var)
        .iter()
        .any(|&v| remap[v].is_none())
    {
        return Err(ProofError::InvalidSinkSliceCertificate);
    }
    let (mut sub_ops, mut op_map) = (Vec::with_capacity(ops.len()), Vec::with_capacity(ops.len()));
    for op in ops {
        let touches = op
            .src_slice()
            .iter()
            .any(|&v| remap.get(v as usize).copied().flatten().is_some())
            || op
                .target_slice()
                .iter()
                .any(|&v| remap.get(v as usize).copied().flatten().is_some());
        if !touches {
            op_map.push(None);
            continue;
        }
        let (mut sv_a, mut gv_a, mut tv_a, mut nt) = ([0u32; 2], [0u32; 2], [0u32; 2], 0usize);
        for (i, &s) in op.src_slice().iter().enumerate() {
            sv_a[i] = remap
                .get(s as usize)
                .copied()
                .flatten()
                .ok_or(ProofError::InvalidSinkSliceCertificate)?;
        }
        for (i, &g) in op.guard_slice().iter().enumerate() {
            gv_a[i] = remap
                .get(g as usize)
                .copied()
                .flatten()
                .ok_or(ProofError::InvalidSinkSliceCertificate)?;
        }
        for &t in op.target_slice() {
            if let Some(nt_v) = remap.get(t as usize).copied().flatten() {
                tv_a[nt] = nt_v;
                nt += 1;
            }
        }
        op_map.push(Some(sub_ops.len()));
        sub_ops.push(CompactOp::from_slices(
            &sv_a[..op.nsrc as usize],
            &gv_a[..op.nguard as usize],
            &tv_a[..nt],
        ));
    }
    Ok(ProjectedProgram {
        ops: sub_ops,
        width: kept_vars.len(),
        initial: kept_vars.iter().map(|&v| initial[v].clone()).collect(),
        stop_var: sub_sv,
        op_map,
    })
}

/// Attempt to prove non-termination by projecting out write-only sinks and proving the sub-program.
#[must_use]
pub fn try_prove_never_sink_sliced(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ProofAxiom> {
    let kept_vars = backward_dep_cone(ops, width, stop_var);
    if kept_vars.is_empty() || kept_vars.len() >= width {
        return None;
    }
    let proj = validate_and_project_sink_slice(ops, width, initial, stop_var, &kept_vars).ok()?;
    let inner_cert =
        prove_never_certificate(&proj.ops, proj.width, &proj.initial, proj.stop_var, None)?;
    if matches!(inner_cert.axiom, ProofAxiom::SemigroupGrowthWitness { .. }) {
        return None;
    }
    Some(ProofAxiom::SinkProjected {
        kept_vars,
        inner: Box::new(inner_cert.axiom),
    })
}

/// Independently micro-verify a `ProofAxiom::SinkProjected` certificate.
pub fn verify_sink_slice_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    kept_vars: &[usize],
    inner: &ProofAxiom,
) -> Result<(), ProofError> {
    if matches!(inner, ProofAxiom::SemigroupGrowthWitness { .. }) {
        return Err(ProofError::InvalidSinkSliceCertificate);
    }
    let proj = validate_and_project_sink_slice(ops, width, initial, stop_var, kept_vars)?;
    let inner_cert = make_inner_cert(&proj, inner);
    verify_proof_certificate(&proj.ops, proj.width, &proj.initial, &inner_cert)
        .map_err(|_| ProofError::InvalidSinkSliceCertificate)
}

fn make_inner_cert(proj: &ProjectedProgram, inner: &ProofAxiom) -> ProofCertificate {
    ProofCertificate {
        pid: None,
        width: proj.width,
        stop_var: proj.stop_var,
        initial: proj.initial.iter().map(Nat::to_decimal_string).collect(),
        ops_count: proj.ops.len(),
        axiom: inner.clone(),
    }
}

fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::new();
    for &g in op.guard_slice() {
        if !out.contains(&(g as usize)) {
            out.push(g as usize);
        }
    }
    out
}

fn emit_proj_op_cases(
    s: &mut String,
    conds: &[(String, String)],
    idx: usize,
    hyps: &mut Vec<String>,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == conds.len() {
        let _ = writeln!(s, "{ind}simp only [{}]", hyps.join(", "));
        return;
    }
    let (hname, prop) = &conds[idx];
    let _ = writeln!(s, "{ind}by_cases {hname} : {prop}\n{ind}·");
    hyps.push(format!("if_pos {hname}"));
    emit_proj_op_cases(s, conds, idx + 1, hyps, ind_n + 2);
    hyps.pop();
    let _ = writeln!(s, "{ind}·");
    hyps.push(format!("if_neg {hname}"));
    if hname.starts_with("hg") {
        let _ = writeln!(s, "{ind}  simp only [{}]", hyps.join(", "));
    } else {
        emit_proj_op_cases(s, conds, idx + 1, hyps, ind_n + 2);
    }
    hyps.pop();
}

/// Emit the zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 proof body for `SinkProjected`.
#[must_use]
pub fn emit_lean4_sink_projected_body(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    kept_vars: &[usize],
    inner: &ProofAxiom,
) -> String {
    let proj = validate_and_project_sink_slice(ops, width, initial, sv, kept_vars)
        .expect("verified sink slice");
    let inner_lean = crate::lean4_export::export_lean4_theorem(
        &proj.ops,
        proj.width,
        &proj.initial,
        &make_inner_cert(&proj, inner),
    );
    let mut sub_body = inner_lean.replacen("namespace BlindCert", "namespace Sub", 1);
    if let Some(pos) = sub_body.rfind("end BlindCert") {
        sub_body.replace_range(pos..pos + "end BlindCert".len(), "end Sub");
    }
    let mut s = String::with_capacity(sub_body.len() + 2048);
    s.push_str(&sub_body);
    let pf: Vec<String> = kept_vars
        .iter()
        .enumerate()
        .map(|(j, &ov)| format!("x{j} := st.x{ov}"))
        .collect();
    let _ = writeln!(s, "\ndef projState (st : State) : Sub.State :=\n  {{ {} }}\n\ntheorem proj_init : projState initState = Sub.initState := rfl\n", pf.join(", "));
    for (i, op) in ops.iter().enumerate() {
        let mut conds: Vec<(String, String)> = dedup_guards(op)
            .iter()
            .enumerate()
            .map(|(gi, &g)| (format!("hg{gi}"), format!("st.x{g} > 0")))
            .collect();
        if op.nsrc == 2 && op.sources[0] != op.sources[1] {
            conds.push((
                "hd".into(),
                format!("st.x{} <= st.x{}", op.sources[0], op.sources[1]),
            ));
        }
        let (rhs, usub) = match proj.op_map[i] {
            Some(j) => (
                format!("Sub.stepOp{j} (projState st)"),
                format!(" Sub.stepOp{j}"),
            ),
            None => ("projState st".into(), String::new()),
        };
        if conds.is_empty() {
            let _ = writeln!(
                s,
                "theorem proj_stepOp{i} (st : State) : projState (stepOp{i} st) = {rhs} := rfl\n"
            );
        } else {
            let _ = writeln!(s, "theorem proj_stepOp{i} (st : State) : projState (stepOp{i} st) = {rhs} := by\n  unfold stepOp{i}{usub} projState\n  try dsimp only");
            emit_proj_op_cases(&mut s, &conds, 0, &mut Vec::new(), 2);
            let _ = writeln!(s);
        }
    }
    if ops.is_empty() {
        let _ = writeln!(s, "theorem proj_stepPass (st : State) : projState (stepPass st) = Sub.stepPass (projState st) := rfl\n");
    } else {
        let rws: Vec<String> = (0..ops.len())
            .rev()
            .map(|i| format!("proj_stepOp{i}"))
            .collect();
        let _ = writeln!(s, "theorem proj_stepPass (st : State) : projState (stepPass st) = Sub.stepPass (projState st) := by\n  unfold stepPass Sub.stepPass\n  rw [{}]\n", rws.join(", "));
    }
    let sub_sv = proj.stop_var;
    let _ = writeln!(
        s,
        "theorem proj_runSteps (t : Nat) (st : State) :\n    projState (runSteps t st) = Sub.runSteps t (projState st) := by\n  \
         induction t generalizing st with\n  | zero => rfl\n  | succ n ih =>\n    simp only [runSteps, Sub.runSteps]\n    rw [ih (stepPass st), proj_stepPass st]\n\n\
         theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  \
           have hsub : (Sub.runSteps t Sub.initState).x{sub_sv} > 0 := Sub.never_zero t\n  \
           have hproj : projState (runSteps t initState) = Sub.runSteps t Sub.initState := by\n    rw [proj_runSteps t initState, proj_init]\n  \
           have hfield : (projState (runSteps t initState)).x{sub_sv} = (runSteps t initState).x{sv} := rfl\n  \
           rw [← hfield, hproj]\n  exact hsub"
    );
    s
}

/// Emit a self-contained pure-`(set-logic LIA)` SMT-LIB2 proof module for `SinkProjected`,
/// combining the inner projected VCs with an explicit universal commutation VC.
#[must_use]
pub fn emit_smt2_sink_projected_module(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    kept_vars: &[usize],
    inner: &ProofAxiom,
) -> String {
    let proj = validate_and_project_sink_slice(ops, width, initial, sv, kept_vars)
        .expect("verified sink slice");
    let inner_smt = crate::smt2_export::export_smt2_theorem(
        &proj.ops,
        proj.width,
        &proj.initial,
        &make_inner_cert(&proj, inner),
    );
    let mut s = String::with_capacity(inner_smt.len() + 4096);
    let _ = writeln!(
        s,
        "; Auto-generated by Blind SMT-LIB2 Formal Proof Exporter (zero-float, pure LIA)\n\
         ; PID: {} | width: {width} | stop_var: {sv} | axiom: SinkProjected(kept_vars={kept_vars:?})\n(set-logic LIA)\n",
        pid.unwrap_or("custom")
    );
    let (params, pfx) = (
        (0..width)
            .map(|v| format!("(x{v} Int)"))
            .collect::<Vec<_>>()
            .join(" "),
        format!("full{width}"),
    );
    for (idx, op) in ops.iter().enumerate() {
        let guards = dedup_guards(op);
        let mut mults = vec![0usize; width];
        for &t in op.target_slice() {
            if (t as usize) < width {
                mults[t as usize] += 1;
            }
        }
        let gcond = (!guards.is_empty()).then(|| {
            let gs: Vec<String> = guards.iter().map(|&g| format!("(> x{g} 0)")).collect();
            if gs.len() == 1 {
                gs[0].clone()
            } else {
                format!("(and {})", gs.join(" "))
            }
        });
        let sc = |v: usize, m: usize| match m {
            0 => "0".into(),
            1 => format!("x{v}"),
            k => format!("(* {k} x{v})"),
        };
        let add = |d: usize, r: usize, m: usize| match m {
            0 => format!("x{d}"),
            1 => format!("(+ x{d} x{r})"),
            k => format!("(+ x{d} (* {k} x{r}))"),
        };
        for v in 0..width {
            let fire = if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let src = op.sources[0] as usize;
                if v == src {
                    sc(src, mults[src])
                } else {
                    add(v, src, mults[v])
                }
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let br = |sm: usize, bg: usize| {
                    if v == sm {
                        sc(sm, mults[sm])
                    } else if v == bg {
                        match mults[bg] {
                            0 => format!("(- x{bg} x{sm})"),
                            1 => format!("x{bg}"),
                            m => add(bg, sm, m - 1),
                        }
                    } else {
                        add(v, sm, mults[v])
                    }
                };
                format!("(ite (>= x{a} x{b}) {} {})", br(b, a), br(a, b))
            };
            let body = gcond
                .as_ref()
                .map_or(fire.clone(), |gc| format!("(ite {gc} {fire} x{v})"));
            let _ = writeln!(
                s,
                "(define-fun {pfx}_stepOp_{idx}_{v} ({params}) Int {body})"
            );
        }
    }
    let _ = writeln!(s);
    for v in 0..width {
        let (mut cur, mut body) = (
            (0..width).map(|u| format!("x{u}")).collect::<Vec<_>>(),
            String::new(),
        );
        for i in 0..ops.len() {
            let args = cur.join(" ");
            let binds: Vec<String> = (0..width)
                .map(|u| format!("(s{i}_{u} ({pfx}_stepOp_{i}_{u} {args}))"))
                .collect();
            let _ = write!(body, "(let ({}) ", binds.join(" "));
            for (u, slot) in cur.iter_mut().enumerate() {
                *slot = format!("s{i}_{u}");
            }
        }
        let _ = writeln!(
            s,
            "(define-fun {pfx}_stepPass_{v} ({params}) Int {body}{}{})",
            cur[v],
            ")".repeat(ops.len())
        );
    }
    let _ = writeln!(s);
    for line in inner_smt.lines() {
        if line.trim() != "(set-logic LIA)" {
            let _ = writeln!(s, "{line}");
        }
    }
    let _ = writeln!(
        s,
        "\n; VC_sink_commutation: proj({pfx}_stepPass(x)) == stepPass(proj(x))\n(push 1)"
    );
    for v in 0..width {
        let _ = writeln!(s, "(declare-const x{v} Int)");
    }
    let full_args = (0..width)
        .map(|v| format!("x{v}"))
        .collect::<Vec<_>>()
        .join(" ");
    let sub_args = kept_vars
        .iter()
        .map(|&v| format!("x{v}"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut conj: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();
    let eqs: Vec<String> = kept_vars
        .iter()
        .enumerate()
        .map(|(j, &ov)| format!("(= ({pfx}_stepPass_{ov} {full_args}) (stepPass_{j} {sub_args}))"))
        .collect();
    conj.push(format!(
        "(not {})",
        if eqs.len() == 1 {
            eqs[0].clone()
        } else {
            format!("(and {})", eqs.join(" "))
        }
    ));
    let _ = writeln!(
        s,
        "(assert (and {}))\n(check-sat) ; expected: unsat\n(pop 1)",
        conj.join(" ")
    );
    s
}
