//! Standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 proof compiler for
//! `ProofAxiom::HierarchicalMultiLocIts(HierMultiLocCert)` (Wave 54B).
//!
//! Emits a per-location inductive invariant `MLInv (loc : Nat) (st : State) : Prop` inside
//! `namespace BlindCert` matching the lowered `MultiLocIts` CFG (`Outer = 0`, `InCall_k`,
//! `Post_k`), proves initiation and exact `RegionIr` (`stepOp` / `stepBody` / `runCall` /
//! `stepCall` / `stepPass`) inductiveness, and proves `theorem never_zero (t : Nat)`.

use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr};
use blind_its::{ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard, MultiLocCert};
use core::fmt::Write;

use super::fmt_int_linexpr;
use super::hier::{emit_prefix_pos, CompiledStep};
use super::hier_its::{emit_body_preserves_var, emit_op_split_seq};
use crate::hierarchy::multiloc_prove::HierMultiLocCert;
use crate::literal::eval_region_literal;

fn fmt_int_const(v: i64) -> String {
    if v >= 0 {
        format!("({v} : Int)")
    } else {
        format!("(-{} : Int)", v.unsigned_abs())
    }
}

fn fmt_lin(st: &str, coeffs: &[i64], constant: i64) -> String {
    let terms: Vec<(usize, i64)> = coeffs.iter().copied().enumerate().collect();
    let base = fmt_int_linexpr(st, &terms);
    if constant == 0 {
        base
    } else if base == "(0 : Int)" {
        fmt_int_const(constant)
    } else {
        format!("{base} + {}", fmt_int_const(constant))
    }
}

fn lean_ineq(st: &str, iq: &ItsLinIneq) -> String {
    format!(
        "{} <= {}",
        fmt_lin(st, &iq.coeffs, 0),
        fmt_int_const(iq.rhs)
    )
}

fn lean_mod(st: &str, mg: &ItsModGuard) -> String {
    format!(
        "({}) % {} = {}",
        fmt_lin(st, &mg.coeffs, 0),
        fmt_int_const(mg.modulus),
        fmt_int_const(mg.residue)
    )
}

fn join_prop(parts: Vec<String>, op: &str, empty: &str) -> String {
    if parts.is_empty() {
        empty.to_owned()
    } else {
        parts
            .into_iter()
            .map(|p| format!("({p})"))
            .collect::<Vec<_>>()
            .join(op)
    }
}

fn lean_conj(st: &str, conj: &ItsConjunction) -> String {
    let mut parts: Vec<String> = conj.ineqs.iter().map(|iq| lean_ineq(st, iq)).collect();
    parts.extend(conj.mods.iter().map(|mg| lean_mod(st, mg)));
    join_prop(parts, " ∧ ", "True")
}

fn lean_inv_bodies(cert: &MultiLocCert) -> Vec<String> {
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { per_loc_inv } => {
            per_loc_inv.iter().map(|c| lean_conj("st", c)).collect()
        }
        MultiLocCert::PerLocOctagon { per_loc_bounds } => per_loc_bounds
            .iter()
            .map(|b| {
                join_prop(
                    b.iter().map(|iq| lean_ineq("st", iq)).collect(),
                    " ∧ ",
                    "True",
                )
            })
            .collect(),
        MultiLocCert::PerLocModular {
            modulus,
            per_loc_expr,
            per_loc_residues,
        } => {
            let m_s = fmt_int_const(*modulus);
            per_loc_expr
                .iter()
                .zip(per_loc_residues.iter())
                .map(|(expr, res): (&ItsLinExpr, &Vec<i64>)| {
                    let e_s = fmt_lin("st", &expr.coeffs, expr.constant);
                    let disj = res
                        .iter()
                        .map(|&r| format!("({e_s}) % {m_s} = {}", fmt_int_const(r)))
                        .collect();
                    join_prop(disj, " ∨ ", "False")
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

fn close_goal_tac(
    cert: &MultiLocCert,
    from_loc: Option<usize>,
    to_loc: usize,
    extra: &str,
) -> String {
    let simp = if extra.is_empty() {
        "MLInv".to_owned()
    } else {
        format!("MLInv, {extra}")
    };
    let MultiLocCert::PerLocModular {
        per_loc_residues, ..
    } = cert
    else {
        return format!(
            "(try simp only [{simp}] at *); all_goals (repeat' apply And.intro); all_goals (first | trivial | omega)"
        );
    };
    let from_len = from_loc
        .and_then(|l| per_loc_residues.get(l))
        .map_or(1, Vec::len);
    let to_len = per_loc_residues.get(to_loc).map_or(0, Vec::len);
    let mut out = format!("(try simp only [{simp}] at *); ");
    if from_loc.is_some() && from_len == 0 {
        out.push_str("all_goals exact False.elim hi");
        return out;
    }
    if from_loc.is_some() && from_len > 1 {
        let _ = write!(
            out,
            "all_goals (rcases hi with {}); ",
            vec!["hi"; from_len].join(" | ")
        );
    }
    out.push_str(if to_len <= 1 {
        "all_goals omega"
    } else {
        "all_goals (apply Decidable.byContradiction; intro hnot; simp only [not_or] at hnot; omega)"
    });
    out
}

fn close_safe_tac(cert: &MultiLocCert) -> String {
    let MultiLocCert::PerLocModular {
        per_loc_residues, ..
    } = cert
    else {
        return "(try simp only [MLInv] at hi); omega".to_owned();
    };
    match per_loc_residues.first().map_or(0, Vec::len) {
        0 => "(try simp only [MLInv] at hi); exact False.elim hi".to_owned(),
        1 => "(try simp only [MLInv] at hi); omega".to_owned(),
        n => format!(
            "(try simp only [MLInv] at hi); rcases hi with {}; all_goals omega",
            vec!["hi"; n].join(" | ")
        ),
    }
}

fn emit_gen_and_split(s: &mut String, ops: &[(usize, CompactOp)], width: usize, leaf: &str) {
    if ops.is_empty() {
        let _ = writeln!(s, "  {leaf}\n");
        return;
    }
    for (i, &(oid, _)) in ops.iter().enumerate() {
        let prev = if i == 0 {
            "st".to_owned()
        } else {
            format!("s{i}")
        };
        let _ = writeln!(s, "  generalize h{i} : stepOp_{oid} {prev} = s{}", i + 1);
    }
    emit_op_split_seq(s, ops, width, "s", "h", "st", 0, 0, leaf, 2);
    let _ = writeln!(s);
}

struct CallEmitInfo<'a> {
    id: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body_steps: &'a [CompiledStep],
    body_ops: Vec<(usize, CompactOp)>,
    post_ops: Vec<(usize, CompactOp)>,
}

fn partition_root_steps(
    root_steps: &[CompiledStep],
) -> (Vec<(usize, CompactOp)>, Vec<CallEmitInfo<'_>>) {
    let (mut pre_ops, mut calls) = (Vec::new(), Vec::<CallEmitInfo<'_>>::new());
    for step in root_steps {
        match step {
            CompiledStep::Op { id, op } => {
                if let Some(last) = calls.last_mut() {
                    last.post_ops.push((*id, *op));
                } else {
                    pre_ops.push((*id, *op));
                }
            }
            CompiledStep::Call {
                id,
                timer,
                guard,
                counter,
                body,
            } => {
                let body_ops = body
                    .iter()
                    .filter_map(|b| match b {
                        CompiledStep::Op { id: oid, op } => Some((*oid, *op)),
                        CompiledStep::Call { .. } => None,
                    })
                    .collect();
                calls.push(CallEmitInfo {
                    id: *id,
                    timer: *timer,
                    guard: *guard,
                    counter: *counter,
                    body_steps: body,
                    body_ops,
                    post_ops: Vec::new(),
                });
            }
        }
    }
    (pre_ops, calls)
}

/// Emit the complete Lean 4.36.0 proof body inside `namespace BlindCert` for
/// `ProofAxiom::HierarchicalMultiLocIts`.
pub(super) fn emit_hier_multiloc_lean4(
    s: &mut String,
    region: &RegionIr,
    root_steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    hml: &HierMultiLocCert,
) {
    let width = region.width;
    let inv_bodies = lean_inv_bodies(&hml.multiloc_cert);
    let (pre_ops, calls) = partition_root_steps(root_steps);
    if inv_bodies.len() != 1 + 2 * calls.len() || calls.is_empty() {
        return;
    }

    let _ = writeln!(
        s,
        "def MLInv (loc : Nat) (st : State) : Prop :=\n  match loc with"
    );
    for (loc, body) in inv_bodies.iter().enumerate() {
        let _ = writeln!(s, "  | {loc} => {body}");
    }
    let _ = writeln!(s, "  | _ => False\n");

    let emit_blk =
        |s: &mut String, name: &str, ops: &[(usize, CompactOp)], fl: usize, tl: usize| {
            let tgt = ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                format!("stepOp_{oid} ({acc})")
            });
            let leaf = close_goal_tac(&hml.multiloc_cert, Some(fl), tl, "");
            let _ = writeln!(
                s,
                "theorem {name} (st : State) (hi : MLInv {fl} st) : MLInv {tl} ({tgt}) := by"
            );
            emit_gen_and_split(s, ops, width, &leaf);
        };

    emit_blk(s, "ml_pre", &pre_ops, 0, 1);

    for (k, call) in calls.iter().enumerate() {
        let (cid, tv, in_loc, post_loc) = (call.id, call.timer, 1 + 2 * k, 2 + 2 * k);
        let next_loc = if k + 1 < calls.len() {
            1 + 2 * (k + 1)
        } else {
            0
        };
        let adj = format!("adjState_{cid}");
        let adj_f = match call.counter {
            Some(cv) => format!("x{tv} := st.x{tv} - done, x{cv} := st.x{cv} + done"),
            None => format!("x{tv} := st.x{tv} - done"),
        };
        let _ = writeln!(
            s,
            "def {adj} (st : State) (done : Nat) : State :=\n  {{ st with {adj_f} }}\n"
        );
        emit_body_preserves_var(s, cid, call.body_steps, tv);

        let exit_tac = close_goal_tac(&hml.multiloc_cert, Some(in_loc), post_loc, "");
        let _ = writeln!(
            s,
            "theorem ml_exit_timer_{cid} (st : State) (hi : MLInv {in_loc} st) (hz : st.x{tv} = 0) : MLInv {post_loc} st := by\n  {exit_tac}\n"
        );
        if let Some(gv) = call.guard {
            let _ = writeln!(
                s,
                "theorem ml_exit_guard_{cid} (st : State) (hi : MLInv {in_loc} st) (hz : st.x{gv} = 0) : MLInv {post_loc} st := by\n  {exit_tac}\n"
            );
        }

        let body_leaf = close_goal_tac(&hml.multiloc_cert, Some(in_loc), in_loc, &adj);
        let gp = call
            .guard
            .map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
        let _ = writeln!(
            s,
            "theorem ml_body_step_{cid} (st : State) (done : Nat) (hrem : done < st.x{tv}){gp} (hi : MLInv {in_loc} ({adj} st done)) : MLInv {in_loc} ({adj} (stepBody_{cid} st) (done + 1)) := by\n  unfold stepBody_{cid}"
        );
        emit_gen_and_split(s, &call.body_ops, width, &body_leaf);

        if call.guard.is_some() {
            let _ = writeln!(
                s,
                "theorem ml_runCall_{cid} (n done : Nat) (st : State) (hrem : done + n = st.x{tv}) (hi : MLInv {in_loc} ({adj} st done)) : MLInv {post_loc} ({adj} (runCall_{cid} n done st).1 (runCall_{cid} n done st).2) := by\n\
                 \x20 induction n generalizing done st with\n\
                 \x20 | zero => simp only [runCall_{cid}]; exact ml_exit_timer_{cid} ({adj} st done) hi (by simp only [{adj}]; omega)\n\
                 \x20 | succ m ih =>\n\
                 \x20   simp only [runCall_{cid}]; split\n\
                 \x20   · rename_i hg; have hstep := ml_body_step_{cid} st done (by omega) hg hi; have hpres := stepBody_{cid}_pres_{tv} st; exact ih (done + 1) (stepBody_{cid} st) (by omega) hstep\n\
                 \x20   · exact ml_exit_guard_{cid} ({adj} st done) hi (by simp only [{adj}]; omega)\n\n\
                 theorem ml_stepCall_{cid} (st : State) (hi : MLInv {in_loc} st) : MLInv {post_loc} (stepCall_{cid} st) := by\n\
                 \x20 unfold stepCall_{cid}; split\n\
                 \x20 · split\n\
                 \x20   · have h0 : {adj} st 0 = st := by cases st; simp [{adj}]\n\
                 \x20     have hres := ml_runCall_{cid} st.x{tv} 0 st (by omega) (by rw [h0]; exact hi); simpa [{adj}] using hres\n\
                 \x20   · exact ml_exit_guard_{cid} st hi (by omega)\n\
                 \x20 · exact ml_exit_timer_{cid} st hi (by omega)\n"
            );
        } else {
            let _ = writeln!(
                s,
                "theorem ml_runCall_{cid} (n done : Nat) (st : State) (hrem : done + n = st.x{tv}) (hi : MLInv {in_loc} ({adj} st done)) : MLInv {post_loc} ({adj} (runCall_{cid} n st) (done + n)) := by\n\
                 \x20 induction n generalizing done st with\n\
                 \x20 | zero => simp only [runCall_{cid}]; exact ml_exit_timer_{cid} ({adj} st (done + 0)) (by simpa [Nat.add_zero] using hi) (by simp only [{adj}]; omega)\n\
                 \x20 | succ m ih =>\n\
                 \x20   simp only [runCall_{cid}]; have hstep := ml_body_step_{cid} st done (by omega) hi; have hpres := stepBody_{cid}_pres_{tv} st\n\
                 \x20   have hres := ih (done + 1) (stepBody_{cid} st) (by omega) hstep; simpa [show done + 1 + m = done + (m + 1) by omega] using hres\n\n\
                 theorem ml_stepCall_{cid} (st : State) (hi : MLInv {in_loc} st) : MLInv {post_loc} (stepCall_{cid} st) := by\n\
                 \x20 unfold stepCall_{cid}; split\n\
                 \x20 · have h0 : {adj} st 0 = st := by cases st; simp [{adj}]\n\
                 \x20   have hres := ml_runCall_{cid} st.x{tv} 0 st (by omega) (by rw [h0]; exact hi); simpa [{adj}, Nat.zero_add] using hres\n\
                 \x20 · exact ml_exit_timer_{cid} st hi (by omega)\n"
            );
        }
        emit_blk(
            s,
            &format!("ml_post_{k}"),
            &call.post_ops,
            post_loc,
            next_loc,
        );
    }

    let chain = calls
        .iter()
        .enumerate()
        .fold("ml_pre st hi".to_owned(), |acc, (k, c)| {
            format!("ml_post_{k} _ (ml_stepCall_{} _ ({acc}))", c.id)
        });
    let _ = writeln!(
        s,
        "theorem ml_stepPass (st : State) (hi : MLInv 0 st) : MLInv 0 (stepPass st) := by\n  unfold stepPass; exact {chain}\n\n\
         theorem ml_runSteps (n : Nat) (st : State) (hi : MLInv 0 st) : MLInv 0 (runSteps n st) := by\n\
         \x20 induction n generalizing st with\n\
         \x20 | zero => exact hi\n\
         \x20 | succ m ih => exact ih (stepPass st) (ml_stepPass st hi)\n\n\
         theorem ml_safe (st : State) (hi : MLInv 0 st) : st.x{sv} > 0 := by\n  {}\n",
        close_safe_tac(&hml.multiloc_cert)
    );

    if hml.prefix_steps == 0 {
        let init_tac = close_goal_tac(&hml.multiloc_cert, None, 0, "initState");
        let _ = writeln!(s, "theorem ml_init : MLInv 0 initState := by\n  {init_tac}\n\ntheorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  ml_safe _ (ml_runSteps t initState ml_init)");
    } else {
        let p = hml.prefix_steps;
        let anchor = eval_region_literal(
            region,
            initial,
            &Nat::from_u64(p as u64),
            None,
            &BitBudget::default(),
        )
        .map_or_else(|_| initial.to_vec(), |r| r.values);
        let flds: Vec<String> = (0..width)
            .map(|v| format!("x{v} := {}", anchor[v].to_decimal_string()))
            .collect();
        let init_tac = close_goal_tac(&hml.multiloc_cert, None, 0, "anchorState");
        let _ = writeln!(
            s,
            "def prefixSteps : Nat := {p}\ndef anchorState : State := {{ {} }}\n",
            flds.join(", ")
        );
        emit_prefix_pos(s, sv, "prefixSteps");
        let _ = writeln!(
            s,
            "theorem anchor_eq : runSteps prefixSteps initState = anchorState := by\n  decide\n\n\
             theorem ml_init : MLInv 0 anchorState := by\n  {init_tac}\n\n\
             theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n\
             \x20 by_cases h : t < prefixSteps\n\
             \x20 · exact prefix_pos t h\n\
             \x20 · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n\
             \x20   rw [ht, runSteps_add, anchor_eq]; exact ml_safe _ (ml_runSteps (t - prefixSteps) anchorState ml_init)"
        );
    }
}
