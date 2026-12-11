//! Extended zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof emitters.
//!
//! Currently provides `emit_periodic_stride` for `ProofAxiom::PeriodicAffineStride`
//! (unified Axioms 13 & 14: `NegativeRegimeLock` `p = 1` and `MultiPhaseQuasiAffine` `p >= 1`).

use blind_bigint::Nat;
use blind_ir::CompactOp;
use core::fmt::Write;

use super::{dedup_guards, LeanCtx};
use crate::l0::periodic_stride::{
    trace_stride_states, DeltaBranch, PeriodicAffineStrideCert, StrideOpChoice,
};

fn fmt_affine_field(a: &Nat, b: &Nat, always_k_term: bool) -> String {
    let a_s = a.to_decimal_string();
    let b_s = b.to_decimal_string();
    if always_k_term {
        format!("{a_s} + k * {b_s}")
    } else if b.is_zero() {
        a_s
    } else if a.is_zero() {
        format!("k * {b_s}")
    } else {
        format!("{a_s} + k * {b_s}")
    }
}

fn fmt_state_lit(a: &[Nat], b: &[Nat], always_k_term: bool) -> String {
    let fields: Vec<String> = a
        .iter()
        .zip(b)
        .enumerate()
        .map(|(v, (av, bv))| format!("x{v} := {}", fmt_affine_field(av, bv, always_k_term)))
        .collect();
    format!("{{ {} }}", fields.join(", "))
}

fn emit_guard_zero_proof(
    s: &mut String,
    guards: &[usize],
    zero_g: usize,
    indent: usize,
    unchanged_leaf: &str,
) {
    let z_pos = guards
        .iter()
        .position(|&g| g == zero_g)
        .expect("verified GuardZero guard must appear in dedup_guards");
    fn rec(s: &mut String, gp: usize, z_pos: usize, ind_n: usize, unchanged_leaf: &str) {
        let ind = " ".repeat(ind_n);
        let _ = writeln!(s, "{ind}split");
        if gp == z_pos {
            let _ = writeln!(s, "{ind}· (try dsimp only at *) <;> omega");
            let _ = writeln!(s, "{ind}· {unchanged_leaf}");
        } else {
            let _ = writeln!(s, "{ind}·");
            rec(s, gp + 1, z_pos, ind_n + 2, unchanged_leaf);
            let _ = writeln!(s, "{ind}· {unchanged_leaf}");
        }
    }
    rec(s, 0, z_pos, indent, unchanged_leaf);
}

fn emit_fire_proof(
    s: &mut String,
    guards_len: usize,
    delta_branch: Option<(DeltaBranch, bool)>,
    indent: usize,
    eq_leaf: &str,
) {
    fn rec(
        s: &mut String,
        rg: usize,
        delta: Option<(DeltaBranch, bool)>,
        ind_n: usize,
        eq_leaf: &str,
    ) {
        let ind = " ".repeat(ind_n);
        if rg > 0 {
            let _ = writeln!(s, "{ind}split");
            let _ = writeln!(s, "{ind}·");
            rec(s, rg - 1, delta, ind_n + 2, eq_leaf);
            let _ = writeln!(s, "{ind}· (try dsimp only at *) <;> omega");
        } else if let Some((br, strict_gt)) = delta {
            let _ = writeln!(s, "{ind}split");
            match br {
                DeltaBranch::LeftLeRight => {
                    let _ = writeln!(s, "{ind}· {eq_leaf}");
                    let _ = writeln!(s, "{ind}· (try dsimp only at *) <;> omega");
                }
                DeltaBranch::RightLeLeft => {
                    if strict_gt {
                        let _ = writeln!(s, "{ind}· (try dsimp only at *) <;> omega");
                    } else {
                        let _ = writeln!(s, "{ind}· {eq_leaf}");
                    }
                    let _ = writeln!(s, "{ind}· {eq_leaf}");
                }
            }
        } else {
            let _ = writeln!(s, "{ind}{eq_leaf}");
        }
    }
    rec(s, guards_len, delta_branch, indent, eq_leaf);
}

#[allow(clippy::too_many_arguments)]
fn emit_op_step_have(
    s: &mut String,
    op: &CompactOp,
    op_idx: usize,
    total_ops: usize,
    choice: StrideOpChoice,
    before: &(Vec<Nat>, Vec<Nat>),
    after: &(Vec<Nat>, Vec<Nat>),
    src_expr: &str,
    src_def: &str,
    dst_expr: &str,
    dst_def: &str,
    eq_leaf: &str,
) {
    let is_first = op_idx == 0;
    let is_last = op_idx + 1 == total_ops;
    let lhs_arg = if is_first {
        format!("({src_expr})")
    } else {
        fmt_state_lit(&before.0, &before.1, false)
    };
    let rhs_expr = if is_last {
        dst_expr.to_string()
    } else {
        fmt_state_lit(&after.0, &after.1, false)
    };
    let mut unfolds = vec![format!("stepOp{op_idx}")];
    if is_first {
        unfolds.push(src_def.to_string());
    }
    if is_last && !unfolds.iter().any(|u| u == dst_def) {
        unfolds.push(dst_def.to_string());
    }
    let _ = writeln!(
        s,
        "  have h{op_idx} : stepOp{op_idx} {lhs_arg} = {rhs_expr} := by\n    unfold {}",
        unfolds.join(" ")
    );
    let guards = dedup_guards(op);
    match choice {
        StrideOpChoice::GuardZero { guard_idx } => {
            let zero_g = op.guard_slice()[guard_idx] as usize;
            let unchanged = if !is_first && !is_last {
                "rfl"
            } else {
                eq_leaf
            };
            emit_guard_zero_proof(s, &guards, zero_g, 4, unchanged);
        }
        StrideOpChoice::FireLinear => {
            emit_fire_proof(s, guards.len(), None, 4, eq_leaf);
        }
        StrideOpChoice::FireDelta(br) => {
            let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
            let strict_gt = br == DeltaBranch::RightLeLeft && before.0[u] > before.0[v];
            emit_fire_proof(s, guards.len(), Some((br, strict_gt)), 4, eq_leaf);
        }
    }
    let _ = writeln!(s, "  rw [h{op_idx}]");
}

/// Emit a complete zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 proof of
/// `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0` for `PeriodicAffineStride`.
pub(super) fn emit_periodic_stride(
    ctx: &LeanCtx<'_>,
    s: &mut String,
    cert: &PeriodicAffineStrideCert,
) {
    let (pfx, per, sv, w) = (cert.prefix_steps, cert.period, ctx.sv, ctx.width);
    let s0: Vec<Nat> = cert
        .base_state
        .iter()
        .map(|x| Nat::from_decimal_str(x).unwrap_or(Nat::ZERO))
        .collect();
    let d: Vec<Nat> = cert
        .stride
        .iter()
        .map(|x| Nat::from_decimal_str(x).unwrap_or(Nat::ZERO))
        .collect();
    let pass_states = trace_stride_states(ctx.ops, w, &s0, &d, &cert.choices)
        .expect("verified PeriodicAffineStrideCert must trace cleanly");

    // 1. State extensionality helper & affine stride definitions.
    let field_params: Vec<String> = (0..w)
        .map(|v| format!("(h{v} : a.x{v} = b.x{v})"))
        .collect();
    let rw_list: Vec<String> = (0..w).map(|v| format!("h{v}")).collect();
    let _ = writeln!(
        s,
        "theorem State.eq_of_fields {{a b : State}} {} : a = b := by\n  cases a; cases b; dsimp only at *; rw [{}]\n",
        field_params.join(" "),
        rw_list.join(", ")
    );
    let _ = writeln!(
        s,
        "def stridePrefix : Nat := {pfx}\ndef stridePeriod : Nat := {per}\n\ndef strideState (k : Nat) : State :=\n  {}\n",
        fmt_state_lit(&s0, &d, true)
    );
    for (r, states) in pass_states.iter().enumerate().skip(1) {
        let _ = writeln!(
            s,
            "def phaseState{r} (k : Nat) : State :=\n  {}\n",
            fmt_state_lit(&states[0].0, &states[0].1, false)
        );
    }

    // 2. Prefix positivity (when prefix > 0) and exact base-state equality.
    if pfx > 0 {
        ctx.emit_prefix_pos(s, "stridePrefix");
        let _ = writeln!(
            s,
            "theorem stride_base : runSteps stridePrefix initState = strideState 0 := by\n  decide\n"
        );
    } else {
        let _ = writeln!(
            s,
            "theorem stride_base : initState = strideState 0 := by\n  decide\n"
        );
    }

    // 3. Per-pass affine transition lemmas `stride_pass_0 .. stride_pass_{p-1}`.
    let eq_leaf = format!(
        "exact State.eq_of_fields {}",
        vec!["(by (try dsimp only at *) <;> omega)"; w].join(" ")
    );
    for r in 0..per {
        let (src_expr, src_def) = if r == 0 {
            ("strideState k".to_string(), "strideState".to_string())
        } else {
            (format!("phaseState{r} k"), format!("phaseState{r}"))
        };
        let (dst_expr, dst_def) = if r + 1 == per {
            ("strideState (k + 1)".to_string(), "strideState".to_string())
        } else {
            (
                format!("phaseState{} k", r + 1),
                format!("phaseState{}", r + 1),
            )
        };
        let _ = writeln!(
            s,
            "theorem stride_pass_{r} (k : Nat) : stepPass ({src_expr}) = {dst_expr} := by\n  unfold stepPass"
        );
        for (i, op) in ctx.ops.iter().enumerate() {
            emit_op_step_have(
                s,
                op,
                i,
                ctx.ops.len(),
                cert.choices[r][i],
                &pass_states[r][i],
                &pass_states[r][i + 1],
                &src_expr,
                &src_def,
                &dst_expr,
                &dst_def,
                &eq_leaf,
            );
        }
        let _ = writeln!(s);
    }

    // 4. Period step & inductive iteration `runSteps (p * q) (strideState 0) = strideState q`.
    let pass_rws: Vec<String> = (0..per).map(|r| format!("stride_pass_{r} k")).collect();
    let _ = writeln!(
        s,
        "theorem stride_step (k : Nat) : runSteps stridePeriod (strideState k) = strideState (k + 1) := by\n  unfold stridePeriod\n  simp only [runSteps]\n  rw [{}]\n",
        pass_rws.join(", ")
    );
    let _ = writeln!(
        s,
        "theorem stride_iter (q : Nat) : runSteps (stridePeriod * q) (strideState 0) = strideState q := by\n  induction q with\n  | zero =>\n    rw [Nat.mul_zero]; rfl\n  | succ m ih =>\n    rw [Nat.mul_succ, runSteps_add, ih, stride_step m]\n"
    );

    // 5. Phase-remainder positivity & final `theorem never_zero`.
    let _ = writeln!(
        s,
        "theorem stride_rem_pos (k r : Nat) (hr : r < stridePeriod) :\n    (runSteps r (strideState k)).x{sv} > 0 := by\n  unfold stridePeriod at hr\n  match r, hr with"
    );
    for r in 0..per {
        if r == 0 {
            let _ = writeln!(
                s,
                "  | 0, _ =>\n    simp only [runSteps, strideState]\n    omega"
            );
        } else {
            let rws: Vec<String> = (0..r).map(|j| format!("stride_pass_{j} k")).collect();
            let _ = writeln!(
                s,
                "  | {r}, _ =>\n    simp only [runSteps]\n    rw [{}]\n    simp only [phaseState{r}]\n    omega",
                rws.join(", ")
            );
        }
    }
    let _ = writeln!(s, "  | _ + {per}, hr => omega\n");

    let _ = writeln!(
        s,
        "theorem stride_tail_pos (d : Nat) : (runSteps d (strideState 0)).x{sv} > 0 := by\n  have hpos : 0 < stridePeriod := by unfold stridePeriod; omega\n  have hdiv : d = stridePeriod * (d / stridePeriod) + d % stridePeriod :=\n    (Nat.div_add_mod d stridePeriod).symm\n  rw [hdiv, runSteps_add, stride_iter]\n  exact stride_rem_pos (d / stridePeriod) (d % stridePeriod) (Nat.mod_lt d hpos)\n"
    );

    if pfx == 0 {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  rw [stride_base]\n  exact stride_tail_pos t"
        );
    } else {
        let _ = writeln!(
            s,
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  by_cases h : t < stridePrefix\n  · exact prefix_pos t h\n  · have ht : t = stridePrefix + (t - stridePrefix) := by omega\n    rw [ht, runSteps_add, stride_base]\n    exact stride_tail_pos (t - stridePrefix)"
        );
    }
}
