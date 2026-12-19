//! Recursive preservation and `adjState_{cid}` commutation lemma emitters for
//! `lean4_export/hier_multiloc.rs` (extracted to keep both files well under 960 LOC).

use core::fmt::Write;
use rustc_hash::FxHashSet;

use super::common::{dedup_guards, emit_op_split_leaves};
use super::hier::CompiledStep;

fn emit_op_comm_cases(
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
    hyps.push(format!("{hname}, ite_true"));
    emit_op_comm_cases(s, conds, idx + 1, hyps, ind_n + 2);
    hyps.pop();
    let _ = writeln!(s, "{ind}·");
    hyps.push(format!("{hname}, ite_false"));
    if hname.starts_with("hg") {
        let _ = writeln!(s, "{ind}  simp only [{}]", hyps.join(", "));
    } else {
        emit_op_comm_cases(s, conds, idx + 1, hyps, ind_n + 2);
    }
    hyps.pop();
}

/// Emit recursive preservation lemma `(step_fn st).x{var} = st.x{var}` across `Op` and nested `Call`.
fn emit_step_pres_var_rec(
    s: &mut String,
    step: &CompiledStep,
    var: usize,
    emitted: &mut FxHashSet<(bool, usize, usize)>,
) -> String {
    match step {
        CompiledStep::Op { id, op } => {
            let name = format!("ml_op_{id}_pres_{var}");
            if emitted.insert((false, *id, var)) {
                let _ = writeln!(
                    s,
                    "theorem {name} (st : State) : (stepOp_{id} st).x{var} = st.x{var} := by\n  unfold stepOp_{id}"
                );
                emit_op_split_leaves(s, op, None, 2, "rfl");
                let _ = writeln!(s);
            }
            name
        }
        CompiledStep::Call {
            id,
            timer,
            guard,
            body,
            ..
        } => {
            let name = format!("ml_call_{id}_pres_{var}");
            if emitted.insert((true, *id, var)) {
                let mut rws = Vec::new();
                for sub in body {
                    rws.push(emit_step_pres_var_rec(s, sub, var, emitted));
                }
                let _ = writeln!(
                    s,
                    "theorem ml_body_{id}_pres_{var} (st : State) : (stepBody_{id} st).x{var} = st.x{var} := by\n  unfold stepBody_{id}"
                );
                if rws.is_empty() {
                    let _ = writeln!(s, "  rfl\n");
                } else {
                    rws.reverse();
                    let _ = writeln!(s, "  rw [{}]\n", rws.join(", "));
                }
                if guard.is_some() {
                    let _ = writeln!(
                        s,
                        "theorem ml_runcall_{id}_pres_{var} (n d : Nat) (st : State) : (runCall_{id} n d st).1.x{var} = st.x{var} := by\n\
                         \x20 induction n generalizing d st with\n\
                         \x20 | zero => rfl\n\
                         \x20 | succ m ih => simp only [runCall_{id}]; split; · rw [ih, ml_body_{id}_pres_{var}]; · rfl\n\n\
                         theorem {name} (st : State) : (stepCall_{id} st).x{var} = st.x{var} := by\n\
                         \x20 unfold stepCall_{id}; split\n\
                         \x20 · split\n\
                         \x20   · dsimp only; exact ml_runcall_{id}_pres_{var} st.x{timer} 0 st\n\
                         \x20   · rfl\n\
                         \x20 · rfl\n"
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "theorem ml_runcall_{id}_pres_{var} (n : Nat) (st : State) : (runCall_{id} n st).x{var} = st.x{var} := by\n\
                         \x20 induction n generalizing st with\n\
                         \x20 | zero => rfl\n\
                         \x20 | succ m ih => simp only [runCall_{id}]; rw [ih, ml_body_{id}_pres_{var}]\n\n\
                         theorem {name} (st : State) : (stepCall_{id} st).x{var} = st.x{var} := by\n\
                         \x20 unfold stepCall_{id}; split\n\
                         \x20 · dsimp only; exact ml_runcall_{id}_pres_{var} st.x{timer} st\n\
                         \x20 · rfl\n"
                    );
                }
            }
            name
        }
    }
}

pub(super) fn emit_body_pres_var_rec(
    s: &mut String,
    cid: usize,
    body: &[CompiledStep],
    var: usize,
    emitted: &mut FxHashSet<(bool, usize, usize)>,
) {
    let mut rws = Vec::new();
    for sub in body {
        rws.push(emit_step_pres_var_rec(s, sub, var, emitted));
    }
    let _ = writeln!(
        s,
        "theorem stepBody_{cid}_pres_{var} (st : State) : (stepBody_{cid} st).x{var} = st.x{var} := by\n  unfold stepBody_{cid}"
    );
    if rws.is_empty() {
        let _ = writeln!(s, "  rfl\n");
    } else {
        rws.reverse();
        let _ = writeln!(s, "  rw [{}]\n", rws.join(", "));
    }
}

/// Emit recursive commutation lemma `step_{sub} (adjState_{cid} st done) = adjState_{cid} (step_{sub} st) done`
/// across nested `Op` and `Call` steps (`stepCall_{inner}_comm_adj_{cid}`).
pub(super) fn emit_step_comm_adj(s: &mut String, step: &CompiledStep, cid: usize) -> String {
    let adj = format!("adjState_{cid}");
    match step {
        CompiledStep::Op { id, op } => {
            let name = format!("stepOp_{id}_comm_adj_{cid}");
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
            if conds.is_empty() {
                let _ = writeln!(
                    s,
                    "theorem {name} (st : State) (done : Nat) : stepOp_{id} ({adj} st done) = {adj} (stepOp_{id} st) done := rfl\n"
                );
            } else {
                let _ = writeln!(
                    s,
                    "theorem {name} (st : State) (done : Nat) : stepOp_{id} ({adj} st done) = {adj} (stepOp_{id} st) done := by\n\
                     \x20 unfold stepOp_{id} {adj}; try dsimp only"
                );
                emit_op_comm_cases(s, &conds, 0, &mut Vec::new(), 2);
                let _ = writeln!(s);
            }
            name
        }
        CompiledStep::Call {
            id: inner_id,
            timer: it,
            guard: ig,
            body: ibody,
            ..
        } => {
            let mut brws = Vec::new();
            for sub in ibody {
                brws.push(emit_step_comm_adj(s, sub, cid));
            }
            let _ = writeln!(
                s,
                "theorem stepBody_{inner_id}_comm_adj_{cid} (st : State) (done : Nat) : stepBody_{inner_id} ({adj} st done) = {adj} (stepBody_{inner_id} st) done := by"
            );
            if brws.is_empty() {
                let _ = writeln!(s, "  rfl\n");
            } else {
                brws.reverse();
                let _ = writeln!(
                    s,
                    "  unfold stepBody_{inner_id}; rw [{}]\n",
                    brws.join(", ")
                );
            }
            if let Some(gv) = *ig {
                let _ = writeln!(
                    s,
                    "theorem runCall_{inner_id}_comm_adj_{cid} (n d : Nat) (st : State) (done : Nat) :\n\
                     \x20   (runCall_{inner_id} n d ({adj} st done)).1 = {adj} (runCall_{inner_id} n d st).1 done ∧\n\
                     \x20   (runCall_{inner_id} n d ({adj} st done)).2 = (runCall_{inner_id} n d st).2 := by\n\
                     \x20 induction n generalizing d st with\n\
                     \x20 | zero => exact ⟨rfl, rfl⟩\n\
                     \x20 | succ m ih =>\n\
                     \x20   simp only [runCall_{inner_id}]\n\
                     \x20   have hge : ({adj} st done).x{gv} = st.x{gv} := rfl\n\
                     \x20   rw [hge]; split\n\
                     \x20   · rw [stepBody_{inner_id}_comm_adj_{cid}]; exact ih (d + 1) (stepBody_{inner_id} st)\n\
                     \x20   · exact ⟨rfl, rfl⟩\n\n\
                     theorem stepCall_{inner_id}_comm_adj_{cid} (st : State) (done : Nat) :\n\
                     \x20   stepCall_{inner_id} ({adj} st done) = {adj} (stepCall_{inner_id} st) done := by\n\
                     \x20 unfold stepCall_{inner_id}\n\
                     \x20 have hte : ({adj} st done).x{it} = st.x{it} := rfl\n\
                     \x20 have hge : ({adj} st done).x{gv} = st.x{gv} := rfl\n\
                     \x20 rw [hte, hge]; split\n\
                     \x20 · split\n\
                     \x20   · have hr := runCall_{inner_id}_comm_adj_{cid} st.x{it} 0 st done\n\
                     \x20     dsimp only; rw [hr.1, hr.2]; simp only [{adj}]\n\
                     \x20   · rfl\n\
                     \x20 · rfl\n"
                );
            } else {
                let _ = writeln!(
                    s,
                    "theorem runCall_{inner_id}_comm_adj_{cid} (n : Nat) (st : State) (done : Nat) :\n\
                     \x20   runCall_{inner_id} n ({adj} st done) = {adj} (runCall_{inner_id} n st) done := by\n\
                     \x20 induction n generalizing st with\n\
                     \x20 | zero => rfl\n\
                     \x20 | succ m ih => simp only [runCall_{inner_id}]; rw [stepBody_{inner_id}_comm_adj_{cid}, ih]\n\n\
                     theorem stepCall_{inner_id}_comm_adj_{cid} (st : State) (done : Nat) :\n\
                     \x20   stepCall_{inner_id} ({adj} st done) = {adj} (stepCall_{inner_id} st) done := by\n\
                     \x20 unfold stepCall_{inner_id}\n\
                     \x20 have hte : ({adj} st done).x{it} = st.x{it} := rfl\n\
                     \x20 rw [hte]; split\n\
                     \x20 · have hr := runCall_{inner_id}_comm_adj_{cid} st.x{it} st done\n\
                     \x20   dsimp only; rw [hr]; simp only [{adj}]\n\
                     \x20 · rfl\n"
                );
            }
            format!("stepCall_{inner_id}_comm_adj_{cid}")
        }
    }
}
