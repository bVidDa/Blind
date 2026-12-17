//! Standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof compiler for
//! `ProofAxiom::HierarchicalMultiLocIts(HierMultiLocCert)` (L1 & tree-structured L2+ with
//! deterministic `FlatBlock` chunking and `stepCall_{inner}_comm_adj_{cid}` commutation lemmas).

use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr};
use blind_its::{ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard, MultiLocCert};
use core::fmt::Write;
use rustc_hash::FxHashSet;

use super::common::{fmt_int_const, fmt_int_linexpr};
use super::hier::{emit_prefix_pos, CompiledStep};
use super::hier_its::emit_op_split_seq;
use super::hier_multiloc_lemmas::{emit_body_pres_var_rec, emit_step_comm_adj};
use crate::hierarchy::multiloc_prove::lower::chunk_flat_ops_ranges;
use crate::hierarchy::multiloc_prove::HierMultiLocCert;
use crate::literal::eval_region_literal;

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

struct EmitTreeCall<'a> {
    id: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    in_loc: usize,
    post_loc: usize,
    body_steps: &'a [CompiledStep],
    pre_ops: Vec<(usize, CompactOp)>,
    inner_calls: Vec<EmitTreeCall<'a>>,
    post_ops: Vec<(usize, CompactOp)>,
}

fn build_emit_tree<'a>(
    steps: &'a [CompiledStep],
    call_count: &mut usize,
) -> (Vec<(usize, CompactOp)>, Vec<EmitTreeCall<'a>>) {
    let (mut pre_ops, mut calls) = (Vec::new(), Vec::<EmitTreeCall<'a>>::new());
    for step in steps {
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
                let in_loc = 1 + 2 * (*call_count);
                let post_loc = in_loc + 1;
                *call_count += 1;
                let (c_pre, c_inner) = build_emit_tree(body, call_count);
                calls.push(EmitTreeCall {
                    id: *id,
                    timer: *timer,
                    guard: *guard,
                    counter: *counter,
                    in_loc,
                    post_loc,
                    body_steps: body,
                    pre_ops: c_pre,
                    inner_calls: c_inner,
                    post_ops: Vec::new(),
                });
            }
        }
    }
    (pre_ops, calls)
}

struct EmitCtx<'a> {
    width: usize,
    cert: &'a MultiLocCert,
    next_loc: usize,
    pres_emitted: FxHashSet<(bool, usize, usize)>,
}

impl EmitCtx<'_> {
    #[allow(clippy::too_many_arguments)]
    fn emit_chunked_blk(
        &mut self,
        s: &mut String,
        name: &str,
        ops: &[(usize, CompactOp)],
        from_loc: usize,
        to_loc: usize,
        entry_hyps: &str,
        tail_dec: Option<(usize, &str)>,
    ) {
        let raw_ops: Vec<CompactOp> = ops.iter().map(|&(_, op)| op).collect();
        let ranges = chunk_flat_ops_ranges(&raw_ops);
        let n_chunks = ranges.len();
        let extra_def = tail_dec.map_or("", |(_, d)| d);
        let dec_wrap = |expr: String| match tail_dec {
            Some((_, d)) => format!("{d} ({expr})"),
            None => expr,
        };
        let tail_hyp = |has_entry: bool| match tail_dec {
            Some((tv, _)) if !has_entry => format!(" (htpos : st.x{tv} > 0)"),
            _ => String::new(),
        };

        if n_chunks == 1 {
            let tgt = ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                format!("stepOp_{oid} ({acc})")
            });
            let goal_st = dec_wrap(tgt);
            let hyps = if !entry_hyps.is_empty() {
                entry_hyps.to_owned()
            } else {
                tail_hyp(false)
            };
            let leaf = close_goal_tac(self.cert, Some(from_loc), to_loc, extra_def);
            let _ = writeln!(
                s,
                "theorem {name} (st : State){hyps} (hi : MLInv {from_loc} st) : MLInv {to_loc} ({goal_st}) := by"
            );
            emit_gen_and_split(s, ops, self.width, &leaf);
            return;
        }

        // Multi-chunk block: allocate intermediate locations matching `lower.rs` 1-to-1!
        let mut cur_from = from_loc;
        let mut chunk_names = Vec::with_capacity(n_chunks);
        for (ci, &(st_i, en_i)) in ranges.iter().enumerate() {
            let is_last = ci + 1 == n_chunks;
            let cur_to = if is_last {
                to_loc
            } else {
                let mid = self.next_loc;
                self.next_loc += 1;
                mid
            };
            let sub = &ops[st_i..en_i];
            let sub_tgt = sub.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                format!("stepOp_{oid} ({acc})")
            });
            let cname = format!("{name}_c{ci}");
            let (hyps, goal_st, ext) = if ci == 0 {
                (entry_hyps.to_owned(), sub_tgt, "")
            } else if is_last {
                (tail_hyp(false), dec_wrap(sub_tgt), extra_def)
            } else {
                (String::new(), sub_tgt, "")
            };
            let leaf = close_goal_tac(self.cert, Some(cur_from), cur_to, ext);
            let _ = writeln!(
                s,
                "theorem {cname} (st : State){hyps} (hi : MLInv {cur_from} st) : MLInv {cur_to} ({goal_st}) := by"
            );
            emit_gen_and_split(s, sub, self.width, &leaf);
            chunk_names.push((cname, st_i, en_i, is_last));
            cur_from = cur_to;
        }

        // Compose chunks into single theorem `{name}`!
        let full_tgt = ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
            format!("stepOp_{oid} ({acc})")
        });
        let goal_st = dec_wrap(full_tgt);
        let top_hyps = if !entry_hyps.is_empty() {
            entry_hyps.to_owned()
        } else {
            tail_hyp(false)
        };
        let _ = writeln!(
            s,
            "theorem {name} (st : State){top_hyps} (hi : MLInv {from_loc} st) : MLInv {to_loc} ({goal_st}) := by"
        );
        let mut cur_expr = "st".to_owned();
        let mut cur_h = "hi".to_owned();
        for (ci, (cname, st_i, en_i, is_last)) in chunk_names.iter().enumerate() {
            let next_expr = ops[*st_i..*en_i]
                .iter()
                .fold(cur_expr.clone(), |acc, &(oid, _)| {
                    format!("stepOp_{oid} ({acc})")
                });
            let arg_extra = if ci == 0 && !entry_hyps.is_empty() {
                if entry_hyps.contains("hg") {
                    " ht hg"
                } else {
                    " ht"
                }
            } else if *is_last && tail_dec.is_some() {
                " htp_last"
            } else {
                ""
            };
            if let Some((tv, _)) = tail_dec.filter(|_| *is_last) {
                let prws: Vec<String> = ops[..*st_i]
                    .iter()
                    .rev()
                    .map(|&(oid, _)| format!("ml_op_{oid}_pres_{tv}"))
                    .collect();
                if prws.is_empty() {
                    let _ = writeln!(s, "  have htp_last : ({cur_expr}).x{tv} > 0 := by omega");
                } else {
                    let _ = writeln!(
                        s,
                        "  have htp_last : ({cur_expr}).x{tv} > 0 := by rw [{}]; omega",
                        prws.join(", ")
                    );
                }
            }
            let _ = writeln!(
                s,
                "  have hc{ci} := {cname} ({cur_expr}){arg_extra} {cur_h}"
            );
            cur_expr = next_expr;
            cur_h = format!("hc{ci}");
        }
        let _ = writeln!(s, "  exact {cur_h}\n");
    }

    fn emit_call_node(
        &mut self,
        s: &mut String,
        node: &EmitTreeCall<'_>,
        next_loc: usize,
        parent_adj: Option<(usize, usize, Option<usize>)>, // (parent_cid, parent_tv, parent_cv)
    ) {
        let cid = node.id;
        let tv = node.timer;
        let (in_loc, post_loc) = (node.in_loc, node.post_loc);
        let adj = format!("adjState_{cid}");
        let dec = format!("decTimer_{cid}");
        let adj_f = match node.counter {
            Some(cv) => format!("x{tv} := st.x{tv} - done, x{cv} := st.x{cv} + done"),
            None => format!("x{tv} := st.x{tv} - done"),
        };
        let dec_f = match node.counter {
            Some(cv) => format!("x{tv} := st.x{tv} - 1, x{cv} := st.x{cv} + 1"),
            None => format!("x{tv} := st.x{tv} - 1"),
        };
        let _ = writeln!(
            s,
            "def {adj} (st : State) (done : Nat) : State :=\n  {{ st with {adj_f} }}\n\
             def {dec} (st : State) : State :=\n  {{ st with {dec_f} }}\n"
        );
        emit_body_pres_var_rec(s, cid, node.body_steps, tv, &mut self.pres_emitted);

        let entry_hyps = match node.guard {
            Some(gv) => format!(" (ht : st.x{tv} > 0) (hg : st.x{gv} > 0)"),
            None => format!(" (ht : st.x{tv} > 0)"),
        };

        if node.inner_calls.is_empty() {
            // Flat leaf CallNode body.
            let raw_body: Vec<CompactOp> = node.pre_ops.iter().map(|&(_, op)| op).collect();
            let ranges = chunk_flat_ops_ranges(&raw_body);
            if ranges.len() == 1 {
                let body_leaf = close_goal_tac(self.cert, Some(in_loc), in_loc, &adj);
                let gp = node
                    .guard
                    .map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
                let _ = writeln!(
                    s,
                    "theorem ml_body_step_{cid} (st : State) (done : Nat) (hrem : done < st.x{tv}){gp} (hi : MLInv {in_loc} ({adj} st done)) : MLInv {in_loc} ({adj} (stepBody_{cid} st) (done + 1)) := by\n  unfold stepBody_{cid}"
                );
                emit_gen_and_split(s, &node.pre_ops, self.width, &body_leaf);
            } else {
                // Chunked leaf body: emit chunked blk `in_loc -> in_loc` with `decTimer_{cid}` + comm lemmas!
                let mut comm_rws = Vec::new();
                for sub in node.body_steps {
                    comm_rws.push(emit_step_comm_adj(s, sub, cid));
                }
                self.emit_chunked_blk(
                    s,
                    &format!("ml_body_blk_{cid}"),
                    &node.pre_ops,
                    in_loc,
                    in_loc,
                    &entry_hyps,
                    Some((tv, dec.as_str())),
                );
                let gp = node
                    .guard
                    .map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
                let call_args = if node.guard.is_some() {
                    "(by simp only [adjState_X]; omega) (by simpa [adjState_X] using hg)"
                        .replace("adjState_X", &adj)
                } else {
                    format!("(by simp only [{adj}]; omega)")
                };
                comm_rws.reverse();
                let _ = writeln!(
                    s,
                    "theorem ml_body_step_{cid} (st : State) (done : Nat) (hrem : done < st.x{tv}){gp} (hi : MLInv {in_loc} ({adj} st done)) : MLInv {in_loc} ({adj} (stepBody_{cid} st) (done + 1)) := by\n\
                     \x20 have hblk := ml_body_blk_{cid} ({adj} st done) {call_args} hi\n\
                     \x20 rw [{}] at hblk\n\
                     \x20 have hpres := stepBody_{cid}_pres_{tv} st\n\
                     \x20 have hdec : {dec} ({adj} (stepBody_{cid} st) done) = {adj} (stepBody_{cid} st) (done + 1) := by\n\
                     \x20   cases (stepBody_{cid} st); simp only [{dec}, {adj}]; congr 1 <;> omega\n\
                     \x20 unfold stepBody_{cid} at hdec ⊢; rw [hdec] at hblk; exact hblk\n",
                    comm_rws.join(", ")
                );
            }
        } else {
            // Nested L2+ CallNode!
            // 1. Emit `pre_ops` block (`in_loc -> inner[0].in_loc`), matching `lower.rs` chunking order!
            self.emit_chunked_blk(
                s,
                &format!("ml_call_{cid}_pre"),
                &node.pre_ops,
                in_loc,
                node.inner_calls[0].in_loc,
                &entry_hyps,
                None,
            );
            // 2. Recursively emit inner calls in the EXACT same pre-order as `lower.rs`!
            let n_inner = node.inner_calls.len();
            for (j, inner) in node.inner_calls.iter().enumerate() {
                if j + 1 < n_inner {
                    self.emit_call_node(s, inner, node.inner_calls[j + 1].in_loc, None);
                } else {
                    self.emit_call_node(s, inner, in_loc, Some((cid, tv, node.counter)));
                }
            }
            // 3. Emit commutation lemmas for every step inside `node.body_steps` w.r.t. `adjState_{cid}`!
            let mut body_comm_rws = Vec::new();
            for sub in node.body_steps {
                body_comm_rws.push(emit_step_comm_adj(s, sub, cid));
            }
            // 4. Prove `ml_body_step_{cid}` by chaining `pre -> inner_0 -> post_0 -> ... -> close`!
            let gp = node
                .guard
                .map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
            let pre_args = if node.guard.is_some() {
                format!("(by simp only [{adj}]; omega) (by simpa [{adj}] using hg)")
            } else {
                format!("(by simp only [{adj}]; omega)")
            };
            let _ = writeln!(
                s,
                "theorem ml_body_step_{cid} (st : State) (done : Nat) (hrem : done < st.x{tv}){gp} (hi : MLInv {in_loc} ({adj} st done)) : MLInv {in_loc} ({adj} (stepBody_{cid} st) (done + 1)) := by\n\
                 \x20 have hpre := ml_call_{cid}_pre ({adj} st done) {pre_args} hi"
            );
            let mut cur_e = node.pre_ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                format!("stepOp_{oid} ({acc})")
            });
            if !node.pre_ops.is_empty() {
                let prws: Vec<String> = node
                    .pre_ops
                    .iter()
                    .rev()
                    .map(|&(oid, _)| format!("stepOp_{oid}_comm_adj_{cid}"))
                    .collect();
                let _ = writeln!(s, "  rw [{}] at hpre", prws.join(", "));
            }
            let mut cur_h = "hpre".to_owned();
            for (j, inner) in node.inner_calls.iter().enumerate() {
                let icid = inner.id;
                let _ = writeln!(
                    s,
                    "  have hc_{j} := ml_stepCall_{icid} ({adj} ({cur_e}) done) {cur_h}"
                );
                let _ = writeln!(s, "  rw [stepCall_{icid}_comm_adj_{cid}] at hc_{j}");
                cur_e = format!("stepCall_{icid} ({cur_e})");
                let is_last = j + 1 == n_inner;
                if is_last {
                    let mut p_tv_rws = Vec::new();
                    for sub in node
                        .body_steps
                        .iter()
                        .take(node.body_steps.len() - inner.post_ops.len())
                    {
                        match sub {
                            CompiledStep::Op { id: oid, .. } => {
                                p_tv_rws.push(format!("ml_op_{oid}_pres_{tv}"))
                            }
                            CompiledStep::Call { id: sid, .. } => {
                                p_tv_rws.push(format!("ml_call_{sid}_pres_{tv}"))
                            }
                        }
                    }
                    p_tv_rws.reverse();
                    let htp_proof = if p_tv_rws.is_empty() {
                        format!("simp only [{adj}]; omega")
                    } else {
                        format!("simp only [{adj}]; rw [{}]; omega", p_tv_rws.join(", "))
                    };
                    let _ = writeln!(
                        s,
                        "  have htp_close : ({adj} ({cur_e}) done).x{tv} > 0 := by {htp_proof}\n\
                         \x20 have hfin := ml_post_{icid} ({adj} ({cur_e}) done) htp_close hc_{j}"
                    );
                    if !inner.post_ops.is_empty() {
                        let prws: Vec<String> = inner
                            .post_ops
                            .iter()
                            .rev()
                            .map(|&(oid, _)| format!("stepOp_{oid}_comm_adj_{cid}"))
                            .collect();
                        let _ = writeln!(s, "  rw [{}] at hfin", prws.join(", "));
                    }
                    let _ = writeln!(
                        s,
                        "  have hpres := stepBody_{cid}_pres_{tv} st\n\
                         \x20 have hdec : {dec} ({adj} (stepBody_{cid} st) done) = {adj} (stepBody_{cid} st) (done + 1) := by\n\
                         \x20   cases (stepBody_{cid} st); simp only [{dec}, {adj}]; congr 1 <;> omega\n\
                         \x20 unfold stepBody_{cid} at hdec ⊢; rw [hdec] at hfin; exact hfin\n"
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "  have hp_{j} := ml_post_{icid} ({adj} ({cur_e}) done) hc_{j}"
                    );
                    if !inner.post_ops.is_empty() {
                        let prws: Vec<String> = inner
                            .post_ops
                            .iter()
                            .rev()
                            .map(|&(oid, _)| format!("stepOp_{oid}_comm_adj_{cid}"))
                            .collect();
                        let _ = writeln!(s, "  rw [{}] at hp_{j}", prws.join(", "));
                    }
                    cur_e = inner
                        .post_ops
                        .iter()
                        .fold(cur_e, |acc, &(oid, _)| format!("stepOp_{oid} ({acc})"));
                    cur_h = format!("hp_{j}");
                }
            }
            let _ = body_comm_rws;
        }

        // Exit lemmas + `ml_runCall_{cid}` + `ml_stepCall_{cid}`.
        let exit_tac = close_goal_tac(self.cert, Some(in_loc), post_loc, "");
        let _ = writeln!(
            s,
            "theorem ml_exit_timer_{cid} (st : State) (hi : MLInv {in_loc} st) (hz : st.x{tv} = 0) : MLInv {post_loc} st := by\n  {exit_tac}\n"
        );
        if let Some(gv) = node.guard {
            let _ = writeln!(
                s,
                "theorem ml_exit_guard_{cid} (st : State) (hi : MLInv {in_loc} st) (hz : st.x{gv} = 0) : MLInv {post_loc} st := by\n  {exit_tac}\n"
            );
        }
        if node.guard.is_some() {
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

        // Post-ops block (`post_loc -> next_loc`, carrying `decTimer_{parent_cid}` if closing parent loop).
        let p_dec = parent_adj.map(|(pcid, ptv, _)| (ptv, format!("decTimer_{pcid}")));
        let p_dec_ref = p_dec.as_ref().map(|(ptv, d)| (*ptv, d.as_str()));
        self.emit_chunked_blk(
            s,
            &format!("ml_post_{cid}"),
            &node.post_ops,
            post_loc,
            next_loc,
            "",
            p_dec_ref,
        );
    }
}

/// Emit the complete Lean 4.37.0 proof body inside `namespace BlindCert` for
/// `ProofAxiom::HierarchicalMultiLocIts` (L1 and tree-structured L2+ with chunking).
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
    let mut call_count = 0usize;
    let (pre_ops, calls) = build_emit_tree(root_steps, &mut call_count);
    if calls.is_empty() || inv_bodies.len() < 1 + 2 * call_count {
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

    let mut ctx = EmitCtx {
        width,
        cert: &hml.multiloc_cert,
        next_loc: 1 + 2 * call_count,
        pres_emitted: FxHashSet::default(),
    };
    ctx.emit_chunked_blk(s, "ml_pre", &pre_ops, 0, calls[0].in_loc, "", None);
    let n_root = calls.len();
    for (k, node) in calls.iter().enumerate() {
        ctx.emit_call_node(
            s,
            node,
            if k + 1 < n_root {
                calls[k + 1].in_loc
            } else {
                0
            },
            None,
        );
    }
    let chain = calls.iter().fold("ml_pre st hi".to_owned(), |acc, c| {
        format!("ml_post_{} _ (ml_stepCall_{} _ ({acc}))", c.id, c.id)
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
        let _ = writeln!(
            s,
            "theorem ml_init : MLInv 0 initState := by\n  {init_tac}\n\n\
             theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  ml_safe _ (ml_runSteps t initState ml_init)"
        );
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
             \x20   rw [ht, runSteps_add, anchor_eq]\n\
             \x20   exact ml_safe _ (ml_runSteps (t - prefixSteps) anchorState ml_init)"
        );
    }
}
