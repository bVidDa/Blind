//! Lean 4 core (zero-`axiom`, zero-`sorry`, zero-Mathlib) and pure-`LIA` SMT-LIB2
//! formal proof exporters for Axiom 16 (`PassLinearInvariantCert`).

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::pass_polyhedron::{parse_signed_dec, PassLinearIneq, PassLinearInvariantCert};
use crate::smt2_export::{emit_inductive_smt2_module, SmtInvariantSpec};

#[derive(Clone, Copy)]
enum OpBranch {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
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

fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() {
        if (t as usize) < width {
            m[t as usize] += 1;
        }
    }
    m
}

fn op_branch_eq_prop(op: &CompactOp, width: usize, prev: &str, next: &str, br: OpBranch) -> String {
    let mults = target_mults(op, width);
    let sc = |v: usize, m: usize| match m {
        0 => "0".into(),
        1 => format!("{prev}.x{v}"),
        k => format!("{k} * {prev}.x{v}"),
    };
    let add = |d: usize, s: usize, m: usize| match m {
        0 => format!("{prev}.x{d}"),
        1 => format!("{prev}.x{d} + {prev}.x{s}"),
        k => format!("{prev}.x{d} + {k} * {prev}.x{s}"),
    };
    let mut up = Vec::new();
    match br {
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
                    up.push((v, format!("{prev}.x{bg} - {prev}.x{sm}")));
                } else if v == bg && m >= 2 {
                    up.push((v, add(bg, sm, m - 1)));
                } else if v != sm && v != bg && m > 0 {
                    up.push((v, add(v, sm, m)));
                }
            }
        }
    }
    (0..width)
        .map(|v| {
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

fn and_tac(n: usize, single: &str, elem: &str) -> String {
    match n {
        0 => "trivial".into(),
        1 => single.into(),
        k => format!("exact ⟨{}⟩", vec![elem; k].join(", ")),
    }
}

/// Format `coeffs · st >= rhs` over `Nat` with ZERO subtraction (no `Nat` underflow).
fn fmt_lean4_nat_ineq(st: &str, ineq: &PassLinearIneq) -> String {
    let rhs_s = parse_signed_dec(&ineq.rhs).unwrap_or(SignedInt::ZERO);
    let (mut lhs_t, mut rhs_t) = (Vec::new(), Vec::new());
    for (v, &c) in ineq.coeffs.iter().enumerate() {
        if c > 0 {
            lhs_t.push(if c == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{c} * {st}.x{v}")
            });
        } else if c < 0 {
            let m = c.unsigned_abs();
            rhs_t.push(if m == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{m} * {st}.x{v}")
            });
        }
    }
    if rhs_s.is_negative() {
        lhs_t.push(
            rhs_s
                .neg_ref()
                .to_nat()
                .unwrap_or(Nat::ZERO)
                .to_decimal_string(),
        );
    } else if rhs_s.is_positive() {
        rhs_t.push(rhs_s.to_nat().unwrap_or(Nat::ZERO).to_decimal_string());
    }
    let lhs = if lhs_t.is_empty() {
        "0".into()
    } else {
        lhs_t.join(" + ")
    };
    let rhs = if rhs_t.is_empty() {
        "0".into()
    } else {
        rhs_t.join(" + ")
    };
    format!("{lhs} >= {rhs}")
}

fn apply_sym(
    exprs: &[Vec<SignedInt>],
    sm: usize,
    bg: Option<usize>,
    tgts: &[u32],
) -> Vec<Vec<SignedInt>> {
    let mut nx = exprs.to_vec();
    let amt = core::mem::replace(&mut nx[sm], vec![SignedInt::ZERO; exprs.len()]);
    if let Some(b) = bg {
        for (d, a) in nx[b].iter_mut().zip(&amt) {
            *d = d.sub_ref(a);
        }
    }
    for &t in tgts {
        for (d, a) in nx[t as usize].iter_mut().zip(&amt) {
            *d = d.add_ref(a);
        }
    }
    nx
}

#[allow(clippy::too_many_arguments)]
fn emit_lean4_step_branch(
    s: &mut String,
    ops: &[CompactOp],
    width: usize,
    idx: usize,
    gp: usize,
    exprs: &[Vec<SignedInt>],
    n_ineqs: usize,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == ops.len() {
        let _ = writeln!(
            s,
            "{ind}simp only [Inv]\n{ind}{}",
            and_tac(n_ineqs, "omega", "by omega")
        );
        return;
    }
    let (op, guards) = (&ops[idx], dedup_guards(&ops[idx]));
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
    let finish = |s: &mut String, pad: &str, br: OpBranch, nx: &[Vec<SignedInt>], ni: usize| {
        let eqs = op_branch_eq_prop(op, width, &prev, &next, br);
        let _ = writeln!(s, "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}", and_tac(width, "rfl", "rfl"));
        emit_lean4_step_branch(s, ops, width, idx + 1, 0, nx, n_ineqs, ni);
    };
    if gp < guards.len() {
        let all_np = exprs[guards[gp]].iter().all(|x| !x.is_positive());
        let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
        if all_np {
            let _ = writeln!(s, "{ind}  omega");
        } else {
            emit_lean4_step_branch(s, ops, width, idx, gp + 1, exprs, n_ineqs, ind_n + 2);
        }
        let _ = writeln!(s, "{ind}·");
        finish(
            s,
            &format!("{ind}  "),
            OpBranch::Unchanged,
            exprs,
            ind_n + 2,
        );
        return;
    }
    if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        let s0 = op.sources[0] as usize;
        finish(
            s,
            &ind,
            OpBranch::FireOne(s0),
            &apply_sym(exprs, s0, None, op.target_slice()),
            ind_n,
        );
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let ba_nonneg = exprs[b]
            .iter()
            .zip(&exprs[a])
            .all(|(x, y)| !x.sub_ref(y).is_negative());
        let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
        finish(
            s,
            &format!("{ind}  "),
            OpBranch::FireDelta(a, b),
            &apply_sym(exprs, a, Some(b), op.target_slice()),
            ind_n + 2,
        );
        let _ = writeln!(s, "{ind}·");
        if ba_nonneg {
            let _ = writeln!(s, "{ind}  omega");
        } else {
            finish(
                s,
                &format!("{ind}  "),
                OpBranch::FireDelta(b, a),
                &apply_sym(exprs, b, Some(a), op.target_slice()),
                ind_n + 2,
            );
        }
    }
}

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
        let _ = writeln!(
            s,
            "def prefixSteps : Nat := {tr}\n\n\
             def checkPrefixPos : Nat -> State -> Bool\n  \
               | 0, _ => true\n  \
               | n + 1, st => if st.x{sv} > 0 then checkPrefixPos n (stepPass st) else false\n\n\
             theorem checkPrefixPos_sound (k : Nat) (st : State) (h : checkPrefixPos k st = true)\n    \
                 (t : Nat) (ht : t < k) : (runSteps t st).x{sv} > 0 := by\n  \
               induction k generalizing st t with\n  | zero => omega\n  | succ m ih =>\n    \
                 simp only [checkPrefixPos] at h\n    split at h\n    \
                 · cases t with\n      | zero => assumption\n      | succ t' => exact ih (stepPass st) h t' (by omega)\n    \
                 · cases h\n\n\
             theorem prefix_pos (t : Nat) (ht : t < prefixSteps) : (runSteps t initState).x{sv} > 0 :=\n  \
               checkPrefixPos_sound prefixSteps initState (by decide) t ht\n"
        );
    }
    let clauses: Vec<String> = cert
        .inequalities
        .iter()
        .map(|i| fmt_lean4_nat_ineq("st", i))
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
            and_tac(n_ineqs, "omega", "by omega")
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
    emit_lean4_step_branch(&mut s, ops, width, 0, 0, &init_e, n_ineqs, 2);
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
    let parts: Vec<String> = ineq
        .coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c != 0)
        .map(|(v, &c)| match c {
            1 => format!("x{v}"),
            -1 => format!("(- x{v})"),
            k if k > 0 => format!("(* {k} x{v})"),
            k => format!("(* (- {}) x{v})", k.unsigned_abs()),
        })
        .collect();
    let lhs = match parts.len() {
        0 => "0".into(),
        1 => parts[0].clone(),
        _ => format!("(+ {})", parts.join(" ")),
    };
    let rhs = ineq
        .rhs
        .strip_prefix('-')
        .map_or_else(|| ineq.rhs.clone(), |r| format!("(- {r})"));
    format!("(>= {lhs} {rhs})")
}

pub(crate) fn build_pass_linear_smt2_spec(cert: &PassLinearInvariantCert) -> SmtInvariantSpec {
    let clauses: Vec<String> = cert.inequalities.iter().map(fmt_smt2_ineq).collect();
    let inv_body = match clauses.len() {
        0 => "true".into(),
        1 => clauses[0].clone(),
        _ => format!("(and {})", clauses.join(" ")),
    };
    SmtInvariantSpec {
        axiom_label: format!(
            "PassLinearInvariant(prefix={}, ineqs={}, active_branches={})",
            cert.prefix_steps,
            cert.inequalities.len(),
            cert.active_branches
        ),
        prefix_steps: cert.prefix_steps,
        stride: 1,
        inv_body,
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
