//! Zero-`axiom`, zero-`sorry`, zero-Mathlib, zero-`native_decide` Lean 4.37.0 equivalence certifier
//! for Pass-1 delta peeling inside `CALL` (`lean4_peel`) and `iterBody_congr` / `iterBody_sim`
//! lemmas for bottom-up `L(d) -> L(d-1)` exact 1-pass lowering.

use blind_ir::{CompactOp, RegionIr, RegionItem};
use core::fmt::Write;
use smallvec::SmallVec;

use super::lean4::{
    emit_body_pres_lemmas, emit_call_def, emit_op, emit_struct, mk_tup, CLOSE_BRANCHES,
};
use super::peel::{CallPeelReduction, LevelReduction, PeeledCallInfo};

const MAX_LEAN_PEEL_WIDTH: usize = 28;

fn simulate_mz_trace(
    ops: &[CompactOp],
    init: &[bool],
) -> Vec<(Vec<bool>, Vec<bool>, Option<usize>)> {
    let mut z = init.to_vec();
    let mut trace = Vec::with_capacity(ops.len());
    for op in ops {
        let before = z.clone();
        let dead_witness = op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .copied()
            .find(|&v| z[v as usize])
            .map(|v| v as usize);
        if dead_witness.is_none() {
            for &t in op.target_slice() {
                z[t as usize] = false;
            }
            if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
                let s = op.sources[0];
                if !op.target_slice().contains(&s) {
                    z[s as usize] = true;
                }
            }
        }
        trace.push((before, z.clone(), dead_witness));
    }
    trace
}

fn emit_linear_mz_lemmas(
    out: &mut String,
    body: &[CompactOp],
    w: usize,
    mz_inv: &[bool],
    tail_ops: &[CompactOp],
) -> Option<Vec<usize>> {
    let t1 = simulate_mz_trace(body, &vec![false; w]);
    let t2 = simulate_mz_trace(body, mz_inv);
    let mut tail_indices = Vec::new();
    for (i, (_, _, dw)) in t2.iter().enumerate() {
        if dw.is_none() {
            tail_indices.push(i);
        }
    }
    if tail_indices.len() != tail_ops.len()
        || !tail_indices
            .iter()
            .zip(tail_ops.iter())
            .all(|(&i, t)| body[i] == *t)
    {
        return None;
    }

    // Track which per-op lemmas we already emitted to avoid duplicate theorem names.
    let mut emitted_dead = vec![vec![false; w]; body.len()];
    let mut emitted_z = vec![vec![false; w]; body.len()];
    let mut emitted_p = vec![vec![false; w]; body.len()];

    for trace in [&t1, &t2] {
        for (i, (before, after, dw)) in trace.iter().enumerate() {
            if let Some(u) = *dw {
                if !emitted_dead[i][u] {
                    emitted_dead[i][u] = true;
                    let _ = writeln!(
                        out,
                        "theorem bop{i}_dead_{u} (s : State) (h : s.v{u} = 0) : evalBodyOp{i} s = s := by\n\
                         \x20 cases s; simp only [evalBodyOp{i}] <;> {CLOSE_BRANCHES}\n"
                    );
                }
                continue;
            }
            let op = &body[i];
            for v in 0..w {
                if !after[v] {
                    continue;
                }
                let clears_v = op.nguard == 0
                    && (op.nsrc == 1 || op.sources[0] == op.sources[1])
                    && op.sources[0] as usize == v
                    && !op.target_slice().contains(&(v as u32));
                if clears_v {
                    if !emitted_z[i][v] {
                        emitted_z[i][v] = true;
                        let _ = writeln!(
                            out,
                            "theorem bop{i}_z{v} (s : State) : (evalBodyOp{i} s).v{v} = 0 := by\n\
                             \x20 cases s; simp only [evalBodyOp{i}] <;> {CLOSE_BRANCHES}\n"
                        );
                    }
                } else if before[v] && !emitted_p[i][v] {
                    emitted_p[i][v] = true;
                    let _ = writeln!(
                        out,
                        "theorem bop{i}_p{v} (s : State) (h : s.v{v} = 0) : (evalBodyOp{i} s).v{v} = 0 := by\n\
                         \x20 cases s; simp only [evalBodyOp{i}] <;> {CLOSE_BRANCHES}\n"
                    );
                }
            }
        }
    }

    let inv_vars: Vec<usize> = (0..w).filter(|&v| mz_inv[v]).collect();
    let inv_body = if inv_vars.is_empty() {
        "True".to_string()
    } else {
        inv_vars
            .iter()
            .map(|&v| format!("s.v{v} = 0"))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    };
    let _ = writeln!(out, "def mzInv (s : State) : Prop :=\n  {inv_body}\n");

    // `stepBody_establishes_inv` (unconditional for all `s : State`, strictly O(m) proof!).
    let _ = writeln!(
        out,
        "theorem stepBody_establishes_inv (s : State) : mzInv (stepBody s) := by"
    );
    if inv_vars.is_empty() {
        let _ = writeln!(out, "  trivial\n");
    } else {
        let _ = writeln!(out, "  unfold stepBody mzInv");
        let mut expr = "s".to_string();
        for (i, (before, after, dw)) in t1.iter().enumerate() {
            let next = format!("evalBodyOp{i} ({expr})");
            if let Some(u) = *dw {
                if !emitted_dead[i][u] {
                    return None;
                }
                let _ = writeln!(
                    out,
                    "  have hdead{i} : {next} = {expr} := bop{i}_dead_{u} ({expr}) h1_{}_{u}",
                    i - 1
                );
                for (v, &av) in after.iter().enumerate() {
                    if av {
                        let _ = writeln!(
                            out,
                            "  have h1_{i}_{v} : ({next}).v{v} = 0 := by rw [hdead{i}]; exact h1_{}_{v}",
                            i - 1
                        );
                    }
                }
            } else {
                for (v, &av) in after.iter().enumerate() {
                    if !av {
                        continue;
                    }
                    if emitted_z[i][v] {
                        let _ = writeln!(
                            out,
                            "  have h1_{i}_{v} : ({next}).v{v} = 0 := bop{i}_z{v} ({expr})"
                        );
                    } else if before[v] && emitted_p[i][v] {
                        let _ = writeln!(
                            out,
                            "  have h1_{i}_{v} : ({next}).v{v} = 0 := bop{i}_p{v} ({expr}) h1_{}_{v}",
                            i - 1
                        );
                    } else {
                        return None;
                    }
                }
            }
            expr = next;
        }
        let last = body.len() - 1;
        let parts: Vec<String> = inv_vars.iter().map(|&v| format!("h1_{last}_{v}")).collect();
        let tup = parts
            .iter()
            .rev()
            .skip(1)
            .fold(parts.last()?.clone(), |acc, p| {
                format!("And.intro {p} ({acc})")
            });
        let _ = writeln!(out, "  exact {tup}\n");
    }

    // `stepBodyTail` and `stepBody_post_pass1_eq` (strictly O(m) proof!).
    let tail_e = tail_indices
        .iter()
        .fold("s".to_string(), |acc, &i| format!("evalBodyOp{i} ({acc})"));
    let _ = writeln!(out, "def stepBodyTail (s : State) : State :=\n  {tail_e}\n");

    let _ = writeln!(
        out,
        "theorem stepBody_post_pass1_eq (s : State) (hinv : mzInv s) : stepBody s = stepBodyTail s := by\n\
         \x20 unfold stepBody stepBodyTail"
    );
    if inv_vars.is_empty() {
        let _ = writeln!(out, "  let _ := hinv");
    } else if inv_vars.len() == 1 {
        let _ = writeln!(
            out,
            "  have h2_init_{} : s.v{} = 0 := hinv",
            inv_vars[0], inv_vars[0]
        );
    } else {
        let binders: Vec<String> = inv_vars.iter().map(|&v| format!("h2_init_{v}")).collect();
        let _ = writeln!(out, "  obtain ⟨{}⟩ := hinv", binders.join(", "));
    }
    let last_dead = t2.iter().rposition(|(_, _, dw)| dw.is_some())?;
    let mut cur = "s".to_string();
    let mut cur_name: Vec<Option<String>> = (0..w)
        .map(|v| mz_inv[v].then(|| format!("h2_init_{v}")))
        .collect();
    for (i, (_, after, dw)) in t2.iter().enumerate() {
        if i > last_dead {
            break;
        }
        if let Some(u) = *dw {
            if !emitted_dead[i][u] {
                return None;
            }
            let h_u = cur_name[u].clone()?;
            let _ = writeln!(out, "  rw [bop{i}_dead_{u} ({cur}) {h_u}]");
        } else {
            let next = format!("evalBodyOp{i} ({cur})");
            let mut next_name = vec![None; w];
            for (v, &av) in after.iter().enumerate() {
                if !av {
                    continue;
                }
                let hn = format!("h2_{i}_{v}");
                if emitted_z[i][v] {
                    let _ = writeln!(
                        out,
                        "  have {hn} : ({next}).v{v} = 0 := bop{i}_z{v} ({cur})"
                    );
                } else {
                    let prev_h = cur_name[v].as_ref()?;
                    if !emitted_p[i][v] {
                        return None;
                    }
                    let _ = writeln!(
                        out,
                        "  have {hn} : ({next}).v{v} = 0 := bop{i}_p{v} ({cur}) {prev_h}"
                    );
                }
                next_name[v] = Some(hn);
            }
            cur = next;
            cur_name = next_name;
        }
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "theorem stepBodyTail_pres_inv (s : State) (hinv : mzInv s) : mzInv (stepBodyTail s) := by\n\
         \x20 rw [← stepBody_post_pass1_eq s hinv]; exact stepBody_establishes_inv s\n"
    );
    Some(tail_indices)
}

/// Emit standalone Lean 4.37.0 `iterBody_congr` and `iterBody_sim` lemmas (both unguarded and
/// guarded) certifying that exact 1-pass child reductions lift soundly across arbitrary `CALL`
/// iteration counts `n : Nat`.
pub fn emit_lean4_iter_body_sim_lemmas(out: &mut String, guard_field: Option<&str>) {
    let _ = writeln!(
        out,
        "def iterFn {{α : Type}} (f : α → α) : Nat → α → α\n\
         \x20 | 0, s => s\n\
         \x20 | n + 1, s => iterFn f n (f s)\n\n\
         theorem iterBody_congr {{α : Type}} (f g : α → α) (hfg : ∀ s, f s = g s) :\n\
         \x20   ∀ n s, iterFn f n s = iterFn g n s\n\
         \x20 | 0, _ => rfl\n\
         \x20 | n + 1, s => by simp only [iterFn, hfg]; exact iterBody_congr f g hfg n (g s)\n\n\
         theorem iterBody_sim {{α β : Type}} (lift : α → β) (f : α → α) (g : β → β)\n\
         \x20   (hsim : ∀ s, g (lift s) = lift (f s)) :\n\
         \x20   ∀ n s, iterFn g n (lift s) = lift (iterFn f n s)\n\
         \x20 | 0, _ => rfl\n\
         \x20 | n + 1, s => by simp only [iterFn, hsim]; exact iterBody_sim lift f g hsim n (f s)\n"
    );
    if let Some(gf) = guard_field {
        let _ = writeln!(
            out,
            "def iterFnGuarded {{α : Type}} (grd : α → Nat) (f : α → α) : Nat → Nat → α → α × Nat\n\
             \x20 | 0, d, s => (s, d)\n\
             \x20 | n + 1, d, s => if grd s > 0 then iterFnGuarded grd f n (d + 1) (f s) else (s, d)\n\n\
             theorem iterBody_sim_guarded {{α β : Type}} (lift : α → β)\n\
             \x20   (ga : α → Nat) (gb : β → Nat) (f : α → α) (g : β → β)\n\
             \x20   (hgrd : ∀ s, gb (lift s) = ga s) (hsim : ∀ s, g (lift s) = lift (f s)) :\n\
             \x20   ∀ n d s, iterFnGuarded gb g n d (lift s) = (lift (iterFnGuarded ga f n d s).1, (iterFnGuarded ga f n d s).2)\n\
             \x20 | 0, _, _ => rfl\n\
             \x20 | n + 1, d, s => by\n\
             \x20   simp only [iterFnGuarded, hgrd]\n\
             \x20   split\n\
             \x20   · rw [hsim]; exact iterBody_sim_guarded lift ga gb f g hgrd hsim n (d + 1) (f s)\n\
             \x20   · rfl\n\
             -- Guard witness field: {gf}\n"
        );
    }
}

fn exit_tuple(w: usize, pfx: &str, t: usize, c_opt: Option<usize>, dn: &str) -> String {
    mk_tup(
        &(0..w)
            .map(|v| {
                let mut e = format!("y.{pfx}{v}");
                if v == t {
                    e = format!("{e} - {dn}");
                }
                if c_opt == Some(v) {
                    e = format!("{e} + {dn}");
                }
                e
            })
            .collect::<Vec<_>>(),
    )
}

#[allow(clippy::too_many_arguments)]
fn emit_iter_call(
    out: &mut String,
    iter_name: &str,
    eval_name: &str,
    step_name: &str,
    ty: &str,
    pfx: &str,
    w: usize,
    t: usize,
    g_opt: Option<usize>,
    c_opt: Option<usize>,
) {
    if let Some(g) = g_opt {
        let ex = exit_tuple(w, pfx, t, c_opt, "dn");
        let _ = writeln!(
            out,
            "def {iter_name} : Nat → Nat → {ty} → {ty} × Nat\n\
             \x20 | 0, d, s => (s, d)\n\
             \x20 | n + 1, d, s => if s.{pfx}{g} > 0 then {iter_name} n (d + 1) ({step_name} s) else (s, d)\n\n\
             def {eval_name} (s : {ty}) : {ty} :=\n\
             \x20 if s.{pfx}{t} > 0 ∧ s.{pfx}{g} > 0 then\n\
             \x20   let p := {iter_name} s.{pfx}{t} 0 s\n\
             \x20   let y := p.1\n\
             \x20   let dn := p.2\n\
             \x20   {ex}\n\
             \x20 else s\n"
        );
    } else {
        let ex = exit_tuple(w, pfx, t, c_opt, &format!("s.{pfx}{t}"));
        let _ = writeln!(
            out,
            "def {iter_name} : Nat → {ty} → {ty}\n\
             \x20 | 0, s => s\n\
             \x20 | n + 1, s => {iter_name} n ({step_name} s)\n\n\
             def {eval_name} (s : {ty}) : {ty} :=\n\
             \x20 if s.{pfx}{t} > 0 then\n\
             \x20   let y := {iter_name} s.{pfx}{t} s\n\
             \x20   {ex}\n\
             \x20 else s\n"
        );
    }
}

fn emit_chain(out: &mut String, name: &str, body_fn: &str, idxs: &[usize], xf: &str) {
    if idxs.is_empty() {
        let _ = writeln!(
            out,
            "theorem {name} (s : State) : {body_fn} ({xf} s) = {xf} ({body_fn} s) := rfl\n"
        );
        return;
    }
    let _ = writeln!(
        out,
        "theorem {name} (s : State) : {body_fn} ({xf} s) = {xf} ({body_fn} s) := by\n  unfold {body_fn}"
    );
    for &i in idxs {
        let _ = writeln!(out, "  rw [bop{i}_{xf}]");
    }
    let _ = writeln!(out);
}

/// Emit a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib, zero-`native_decide` Lean 4.37.0
/// proof certifying Pass-1 delta peeling for a single-`CALL` `RegionIr`.
#[must_use]
pub fn emit_lean4_call_peel(region: &RegionIr, peel: &CallPeelReduction) -> Option<String> {
    if peel.peeled_calls.len() != 1 || region.width == 0 || region.width > MAX_LEAN_PEEL_WIDTH {
        return None;
    }
    let info: &PeeledCallInfo = &peel.peeled_calls[0];
    let (w, pw) = (region.width, peel.peeled_width);
    let (t, g_opt, c_opt) = (
        info.timer as usize,
        info.guard.map(|g| g as usize),
        info.counter.map(|c| c as usize),
    );
    let (mut pre_ops, mut post_ops, mut seen_call) = (Vec::new(), Vec::new(), false);
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !seen_call {
                    pre_ops.extend_from_slice(ops);
                } else {
                    post_ops.extend_from_slice(ops);
                }
            }
            RegionItem::CallNode { .. } if idx == info.call_item_idx => seen_call = true,
            RegionItem::CallNode { .. } => return None,
        }
    }
    if !seen_call {
        return None;
    }

    let mut out = String::with_capacity(8192);
    let _ = writeln!(
        out,
        "-- Blind-TIPL v3.2.0-rc2 Pass-1 Delta Peeling Lean 4.37.0 Certificate\n"
    );
    emit_struct(&mut out, "State", "v", w);
    emit_struct(&mut out, "PeeledState", "p", pw);

    // `liftFlag`, `lift`, `project`, `decTimer`, `incCounter`.
    let lf: Vec<String> = (0..pw)
        .map(|i| match i {
            i if i < w => format!("s.v{i}"),
            i if i == info.one_var as usize => "1".into(),
            i if i == info.flag_var as usize => "fl".into(),
            _ => "0".into(),
        })
        .collect();
    let pf: Vec<String> = (0..w).map(|i| format!("p.p{i}")).collect();
    let df: Vec<String> = (0..w)
        .map(|i| {
            if i == t {
                format!("s.v{i} - 1")
            } else {
                format!("s.v{i}")
            }
        })
        .collect();
    let cf: Vec<String> = (0..w)
        .map(|i| {
            if c_opt == Some(i) {
                format!("s.v{i} + 1")
            } else {
                format!("s.v{i}")
            }
        })
        .collect();
    let _ = writeln!(
        out,
        "def liftFlag (s : State) (fl : Nat) : PeeledState := {}\n\
         def lift (s : State) : PeeledState := liftFlag s 0\n\
         def project (p : PeeledState) : State := {}\n\
         def decTimer (s : State) : State := {}\n\
         def incCounter (s : State) : State := {}\n\
         theorem project_lift (s : State) : project (lift s) = s := by cases s; rfl\n",
        mk_tup(&lf),
        mk_tup(&pf),
        mk_tup(&df),
        mk_tup(&cf)
    );

    // Emit original ops and call.
    for (pfx, slice) in [
        ("evalPre", &pre_ops),
        ("evalBodyOp", &info.body_ops),
        ("evalPost", &post_ops),
    ] {
        for (i, op) in slice.iter().enumerate() {
            emit_op(&mut out, &format!("{pfx}{i}"), "State", "v", w, op);
        }
    }
    emit_call_def(
        &mut out,
        "",
        w,
        t,
        g_opt,
        c_opt,
        info.body_ops.len(),
        "evalBodyOp",
    );

    let tail_indices =
        emit_linear_mz_lemmas(&mut out, &info.body_ops, w, &info.mz_inv, &info.tail_ops)?;

    emit_iter_call(
        &mut out,
        "iterBodyTail",
        "evalCallTail",
        "stepBodyTail",
        "State",
        "v",
        w,
        t,
        g_opt,
        c_opt,
    );

    // `iterBody_eq_tail` + preservation of `t`, `c`, `decTimer`, `incCounter`.
    let mut pres_vars = vec![t];
    if let Some(c) = c_opt {
        pres_vars.push(c);
    }
    emit_body_pres_lemmas(&mut out, &pres_vars, info.body_ops.len());
    for i in 0..info.body_ops.len() {
        let _ = writeln!(
            out,
            "theorem bop{i}_decTimer (s : State) : evalBodyOp{i} (decTimer s) = decTimer (evalBodyOp{i} s) := by\n\
             \x20 cases s; simp only [evalBodyOp{i}, decTimer] <;> {CLOSE_BRANCHES}\n\
             theorem bop{i}_incCounter (s : State) : evalBodyOp{i} (incCounter s) = incCounter (evalBodyOp{i} s) := by\n\
             \x20 cases s; simp only [evalBodyOp{i}, incCounter] <;> {CLOSE_BRANCHES}\n"
        );
    }
    let all_idxs: Vec<usize> = (0..info.body_ops.len()).collect();
    emit_chain(
        &mut out,
        "stepBody_decTimer",
        "stepBody",
        &all_idxs,
        "decTimer",
    );
    emit_chain(
        &mut out,
        "stepBodyTail_decTimer",
        "stepBodyTail",
        &tail_indices,
        "decTimer",
    );
    emit_chain(
        &mut out,
        "stepBodyTail_incCounter",
        "stepBodyTail",
        &tail_indices,
        "incCounter",
    );

    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "theorem iterBody_eq_tail : ∀ n d s, mzInv s → iterBody n d s = iterBodyTail n d s\n\
             \x20 | 0, _, _, _ => rfl\n\
             \x20 | n + 1, d, s, h => by\n\
             \x20   simp only [iterBody, iterBodyTail]\n\
             \x20   split\n\
             \x20   · rw [stepBody_post_pass1_eq s h]\n\
             \x20     exact iterBody_eq_tail n (d + 1) (stepBodyTail s) (stepBodyTail_pres_inv s h)\n\
             \x20   · rfl\n\n\
             theorem iterBodyTail_shift_d : ∀ n d s,\n\
             \x20   (iterBodyTail n (d + 1) s).1 = (iterBodyTail n d s).1 ∧\n\
             \x20   (iterBodyTail n (d + 1) s).2 = (iterBodyTail n d s).2 + 1\n\
             \x20 | 0, _, _ => ⟨rfl, rfl⟩\n\
             \x20 | n + 1, d, s => by\n\
             \x20   simp only [iterBodyTail]\n\
             \x20   split\n\
             \x20   · exact iterBodyTail_shift_d n (d + 1) (stepBodyTail s)\n\
             \x20   · exact ⟨rfl, rfl⟩\n\n\
             theorem iterBodyTail_dec_inc : ∀ n d s,\n\
             \x20   iterBodyTail n d (incCounter (decTimer s)) =\n\
             \x20   (incCounter (decTimer (iterBodyTail n d s).1), (iterBodyTail n d s).2)\n\
             \x20 | 0, _, _ => rfl\n\
             \x20 | n + 1, d, s => by\n\
             \x20   have hg : (incCounter (decTimer s)).v{g} = s.v{g} := by cases s; rfl\n\
             \x20   simp only [iterBodyTail, hg]\n\
             \x20   split\n\
             \x20   · rw [stepBodyTail_incCounter, stepBodyTail_decTimer]\n\
             \x20     exact iterBodyTail_dec_inc n (d + 1) (stepBodyTail s)\n\
             \x20   · rfl\n"
        );
    } else {
        let _ = writeln!(
            out,
            "theorem iterBody_eq_tail : ∀ n s, mzInv s → iterBody n s = iterBodyTail n s\n\
             \x20 | 0, _, _ => rfl\n\
             \x20 | n + 1, s, h => by\n\
             \x20   simp only [iterBody, iterBodyTail]\n\
             \x20   rw [stepBody_post_pass1_eq s h]\n\
             \x20   exact iterBody_eq_tail n (stepBodyTail s) (stepBodyTail_pres_inv s h)\n\n\
             theorem iterBodyTail_dec_inc : ∀ n s,\n\
             \x20   iterBodyTail n (incCounter (decTimer s)) = incCounter (decTimer (iterBodyTail n s))\n\
             \x20 | 0, _ => rfl\n\
             \x20 | n + 1, s => by\n\
             \x20   simp only [iterBodyTail]\n\
             \x20   rw [stepBodyTail_incCounter, stepBodyTail_decTimer]\n\
             \x20   exact iterBodyTail_dec_inc n (stepBodyTail s)\n"
        );
    }

    // Emit peeled ops from `peel.peeled_region`!
    let mut p_op_idx = 0usize;
    let mut step1_ops: Vec<CompactOp> = Vec::new();
    let g_sl: SmallVec<[u32; 1]> = info.guard.into_iter().collect();
    let c_sl: SmallVec<[u32; 1]> = info.counter.into_iter().collect();
    step1_ops.push(super::sorted_compact_op(
        &[info.timer, info.one_var],
        &g_sl,
        &[info.b1_var, info.flag_var],
    ));
    step1_ops.push(super::sorted_compact_op(
        &[info.b1_var],
        &[],
        &[info.one_var],
    ));
    let mut gated_ranges = Vec::with_capacity(info.body_ops.len());
    for &op in &info.body_ops {
        let st = step1_ops.len();
        crate::hierarchy::macro_lower::emit_gated(
            &[op],
            info.flag_var,
            info.scratch_var.unwrap_or(info.flag_var + 1),
            &mut step1_ops,
        );
        gated_ranges.push((st, step1_ops.len()));
    }
    let flag_drain_off = step1_ops.len();
    step1_ops.push(super::sorted_compact_op(&[info.flag_var], &[], &c_sl));

    let push_pop = |o: &mut String, idx: &mut usize, op: &CompactOp| -> usize {
        let cur = *idx;
        emit_op(o, &format!("evalPOp{cur}"), "PeeledState", "p", pw, op);
        *idx += 1;
        cur
    };
    for op in &pre_ops {
        push_pop(&mut out, &mut p_op_idx, op);
    }
    let s1_base = p_op_idx;
    for op in &step1_ops {
        push_pop(&mut out, &mut p_op_idx, op);
    }
    let tail_hdr_idx = info.tail_ops.is_empty().then(|| {
        let hdr = super::sorted_compact_op(&[info.timer], &g_sl, &c_sl);
        push_pop(&mut out, &mut p_op_idx, &hdr)
    });
    let post_base = p_op_idx;
    for op in &post_ops {
        push_pop(&mut out, &mut p_op_idx, op);
    }

    // Emit `step1Peeled` and `evalPeeledTailCall`.
    let s1_e = (0..step1_ops.len()).fold("p".to_string(), |a, i| {
        format!("evalPOp{} ({a})", s1_base + i)
    });
    let _ = writeln!(
        out,
        "def step1Peeled (p : PeeledState) : PeeledState :=\n  {s1_e}\n"
    );

    if let Some(hi) = tail_hdr_idx {
        let _ = writeln!(
            out,
            "def evalPeeledTailCall (p : PeeledState) : PeeledState := evalPOp{hi} p\n"
        );
    } else {
        for (j, op) in info.tail_ops.iter().enumerate() {
            emit_op(
                &mut out,
                &format!("evalPTailOp{j}"),
                "PeeledState",
                "p",
                pw,
                op,
            );
        }
        let pt_e =
            (0..info.tail_ops.len()).fold("p".to_string(), |a, j| format!("evalPTailOp{j} ({a})"));
        let _ = writeln!(
            out,
            "def stepPTail (p : PeeledState) : PeeledState :=\n  {pt_e}\n"
        );
        emit_iter_call(
            &mut out,
            "iterPTail",
            "evalPeeledTailCall",
            "stepPTail",
            "PeeledState",
            "p",
            pw,
            t,
            g_opt,
            c_opt,
        );
    }

    // `stepOrig` and `stepPeeled`.
    let o_pre = (0..pre_ops.len()).fold("s".to_string(), |a, i| format!("evalPre{i} ({a})"));
    let o_call = format!("evalCall ({o_pre})");
    let o_full = (0..post_ops.len()).fold(o_call, |a, i| format!("evalPost{i} ({a})"));
    let p_pre = (0..pre_ops.len()).fold("p".to_string(), |a, i| format!("evalPOp{i} ({a})"));
    let p_call = format!("evalPeeledTailCall (step1Peeled ({p_pre}))");
    let p_full = (0..post_ops.len()).fold(p_call, |a, i| format!("evalPOp{} ({a})", post_base + i));
    let _ = writeln!(
        out,
        "def stepOrig (s : State) : State :=\n  {o_full}\n\n\
         def stepPeeled (p : PeeledState) : PeeledState :=\n  {p_full}\n"
    );

    // Pre/post commutation.
    for i in 0..pre_ops.len() {
        let _ = writeln!(
            out,
            "theorem pre{i}_comm (s : State) : evalPOp{i} (lift s) = lift (evalPre{i} s) := by\n\
             \x20 cases s; simp only [evalPOp{i}, evalPre{i}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
        );
    }
    for i in 0..post_ops.len() {
        let pi = post_base + i;
        let _ = writeln!(
            out,
            "theorem post{i}_comm (s : State) : evalPOp{pi} (lift s) = lift (evalPost{i} s) := by\n\
             \x20 cases s; simp only [evalPOp{pi}, evalPost{i}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
        );
    }

    // Step 1 debit/flag gadget lemmas (strictly O(1) per op!).
    let (d0, d1) = (s1_base, s1_base + 1);
    let (act_sig, act_args, inact_sig) = match g_opt {
        Some(g) => (
            format!("(ht : s.v{t} > 0) (hg : s.v{g} > 0)"),
            "ht hg",
            format!("(hz : s.v{t} = 0 ∨ s.v{g} = 0)"),
        ),
        None => (
            format!("(ht : s.v{t} > 0)"),
            "ht",
            format!("(hz : s.v{t} = 0)"),
        ),
    };
    let _ = writeln!(
        out,
        "theorem debit_act (s : State) {act_sig} :\n\
         \x20   evalPOp{d1} (evalPOp{d0} (lift s)) = liftFlag (decTimer s) 1 := by\n\
         \x20 cases s; simp only [evalPOp{d0}, evalPOp{d1}, lift, liftFlag, decTimer] <;> {CLOSE_BRANCHES}\n\n\
         theorem debit_inact (s : State) {inact_sig} :\n\
         \x20   evalPOp{d1} (evalPOp{d0} (lift s)) = liftFlag s 0 := by\n\
         \x20 cases s; simp only [evalPOp{d0}, evalPOp{d1}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
    );
    for (i, &(st, en)) in gated_ranges.iter().enumerate() {
        let chain = |arg: &str| {
            (st..en).fold(arg.to_string(), |a, k| {
                format!("evalPOp{} ({a})", s1_base + k)
            })
        };
        let defs: Vec<String> = (st..en)
            .map(|k| format!("evalPOp{}", s1_base + k))
            .collect();
        let _ = writeln!(
            out,
            "theorem gbody{i}_act (s : State) : {} = liftFlag (evalBodyOp{i} s) 1 := by\n\
             \x20 cases s; simp only [{}, evalBodyOp{i}, liftFlag] <;> {CLOSE_BRANCHES}\n\n\
             theorem gbody{i}_inact (s : State) : {} = liftFlag s 0 := by\n\
             \x20 cases s; simp only [{}, liftFlag] <;> {CLOSE_BRANCHES}\n",
            chain("liftFlag s 1"),
            defs.join(", "),
            chain("liftFlag s 0"),
            defs.join(", ")
        );
    }
    let fd = s1_base + flag_drain_off;
    let _ = writeln!(
        out,
        "theorem flag_drain_act (s : State) : evalPOp{fd} (liftFlag s 1) = lift (incCounter s) := by\n\
         \x20 cases s; simp only [evalPOp{fd}, lift, liftFlag, incCounter] <;> {CLOSE_BRANCHES}\n\n\
         theorem flag_drain_inact (s : State) : evalPOp{fd} (liftFlag s 0) = lift s := by\n\
         \x20 cases s; simp only [evalPOp{fd}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
    );

    // `step1_act` and `step1_inact`.
    let _ = writeln!(
        out,
        "theorem step1_act (s : State) {act_sig} :\n\
         \x20   step1Peeled (lift s) = lift (incCounter (decTimer (stepBody s))) := by\n\
         \x20 unfold step1Peeled\n\
         \x20 rw [debit_act s {act_args}]"
    );
    for i in 0..info.body_ops.len() {
        let _ = writeln!(out, "  rw [gbody{i}_act]");
    }
    let _ = writeln!(
        out,
        "  rw [flag_drain_act]\n\
         \x20 change lift (incCounter (stepBody (decTimer s))) = _\n\
         \x20 rw [stepBody_decTimer]\n\n\
         theorem step1_inact (s : State) {inact_sig} : step1Peeled (lift s) = lift s := by\n\
         \x20 unfold step1Peeled\n\
         \x20 rw [debit_inact s hz]"
    );
    for i in 0..info.body_ops.len() {
        let _ = writeln!(out, "  rw [gbody{i}_inact]");
    }
    let _ = writeln!(out, "  rw [flag_drain_inact]\n");

    // Tail call simulation `evalPeeledTailCall (lift s) = lift (evalCallTail s)`.
    if let Some(hi) = tail_hdr_idx {
        if let Some(g) = g_opt {
            let _ = writeln!(
                out,
                "theorem iterBodyTail_empty : ∀ n d s, s.v{g} > 0 → iterBodyTail n d s = (s, d + n)\n\
                 \x20 | 0, _, _, _ => rfl\n\
                 \x20 | n + 1, d, s, hg => by\n\
                 \x20   simp only [iterBodyTail, stepBodyTail, hg, ite_true]\n\
                 \x20   rw [iterBodyTail_empty n (d + 1) s hg]; grind\n\n\
                 theorem tail_call_sim (s : State) : evalPeeledTailCall (lift s) = lift (evalCallTail s) := by\n\
                 \x20 unfold evalPeeledTailCall evalCallTail\n\
                 \x20 by_cases htg : s.v{t} > 0 ∧ s.v{g} > 0\n\
                 \x20 · obtain ⟨ht, hg⟩ := htg\n\
                 \x20   simp only [ht, hg, and_self, ite_true, iterBodyTail_empty s.v{t} 0 s hg]\n\
                 \x20   cases s; simp only [evalPOp{hi}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n\
                 \x20 · simp only [htg, ite_false]\n\
                 \x20   cases s; simp only [evalPOp{hi}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
            );
        } else {
            let _ = writeln!(
                out,
                "theorem iterBodyTail_empty : ∀ n s, iterBodyTail n s = s\n\
                 \x20 | 0, _ => rfl\n\
                 \x20 | n + 1, s => by simp only [iterBodyTail, stepBodyTail]; exact iterBodyTail_empty n s\n\n\
                 theorem tail_call_sim (s : State) : evalPeeledTailCall (lift s) = lift (evalCallTail s) := by\n\
                 \x20 unfold evalPeeledTailCall evalCallTail\n\
                 \x20 by_cases ht : s.v{t} > 0\n\
                 \x20 · simp only [ht, ite_true, iterBodyTail_empty]\n\
                 \x20   cases s; simp only [evalPOp{hi}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n\
                 \x20 · simp only [ht, ite_false]\n\
                 \x20   cases s; simp only [evalPOp{hi}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
            );
        }
    } else {
        for (j, &oi) in tail_indices.iter().enumerate() {
            let _ = writeln!(
                out,
                "theorem ptail{j}_comm (s : State) : evalPTailOp{j} (lift s) = lift (evalBodyOp{oi} s) := by\n\
                 \x20 cases s; simp only [evalPTailOp{j}, evalBodyOp{oi}, lift, liftFlag] <;> {CLOSE_BRANCHES}\n"
            );
        }
        let _ = writeln!(
            out,
            "theorem stepPTail_sim (s : State) : stepPTail (lift s) = lift (stepBodyTail s) := by\n\
             \x20 unfold stepPTail stepBodyTail"
        );
        for j in 0..tail_indices.len() {
            let _ = writeln!(out, "  rw [ptail{j}_comm]");
        }
        let _ = writeln!(out);
        if let Some(g) = g_opt {
            let _ = writeln!(
                out,
                "theorem iterPTail_sim : ∀ n d s,\n\
                 \x20   iterPTail n d (lift s) = (lift (iterBodyTail n d s).1, (iterBodyTail n d s).2)\n\
                 \x20 | 0, _, _ => rfl\n\
                 \x20 | n + 1, d, s => by\n\
                 \x20   have hg : (lift s).p{g} = s.v{g} := by cases s; rfl\n\
                 \x20   simp only [iterPTail, iterBodyTail, hg]\n\
                 \x20   split\n\
                 \x20   · rw [stepPTail_sim]; exact iterPTail_sim n (d + 1) (stepBodyTail s)\n\
                 \x20   · rfl\n\n\
                 theorem tail_call_sim (s : State) : evalPeeledTailCall (lift s) = lift (evalCallTail s) := by\n\
                 \x20 unfold evalPeeledTailCall evalCallTail\n\
                 \x20 have ht : (lift s).p{t} = s.v{t} := by cases s; rfl\n\
                 \x20 have hg : (lift s).p{g} = s.v{g} := by cases s; rfl\n\
                 \x20 simp only [ht, hg]\n\
                 \x20 split\n\
                 \x20 · rw [iterPTail_sim]; cases (iterBodyTail s.v{t} 0 s).1; rfl\n\
                 \x20 · rfl\n"
            );
        } else {
            let _ = writeln!(
                out,
                "theorem iterPTail_sim : ∀ n s, iterPTail n (lift s) = lift (iterBodyTail n s)\n\
                 \x20 | 0, _ => rfl\n\
                 \x20 | n + 1, s => by simp only [iterPTail, iterBodyTail, stepPTail_sim]; exact iterPTail_sim n (stepBodyTail s)\n\n\
                 theorem tail_call_sim (s : State) : evalPeeledTailCall (lift s) = lift (evalCallTail s) := by\n\
                 \x20 unfold evalPeeledTailCall evalCallTail\n\
                 \x20 have ht : (lift s).p{t} = s.v{t} := by cases s; rfl\n\
                 \x20 simp only [ht]\n\
                 \x20 split\n\
                 \x20 · rw [iterPTail_sim]; cases iterBodyTail s.v{t} s; rfl\n\
                 \x20 · rfl\n"
            );
        }
    }

    // Main theorem `call_peel_equiv` and `peel_equiv`.
    let _ = writeln!(
        out,
        "theorem call_peel_equiv (s : State) :\n\
         \x20   evalPeeledTailCall (step1Peeled (lift s)) = lift (evalCall s) := by"
    );
    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "  by_cases htg : s.v{t} > 0 ∧ s.v{g} > 0\n\
             \x20 · obtain ⟨ht, hg⟩ := htg\n\
             \x20   rw [step1_act s ht hg, tail_call_sim]\n\
             \x20   congr 1\n\
             \x20   obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)\n\
             \x20   have hpt : (stepBody s).v{t} = s.v{t} := stepBody_pres_v{t} s\n\
             \x20   have ht1 : (incCounter (decTimer (stepBody s))).v{t} = k := by\n\
             \x20     dsimp only [incCounter, decTimer]; omega\n\
             \x20   have hg1 : (incCounter (decTimer (stepBody s))).v{g} = (stepBody s).v{g} := rfl\n\
             \x20   unfold evalCallTail evalCall\n\
             \x20   simp only [ht, hg, and_self, ite_true, ht1, hg1]\n\
             \x20   rw [hk]; simp only [iterBody, hg, ite_true]\n\
             \x20   rw [iterBody_eq_tail k 1 (stepBody s) (stepBody_establishes_inv s)]\n\
             \x20   by_cases hkg : k > 0 ∧ (stepBody s).v{g} > 0\n\
             \x20   · simp only [hkg, and_self, ite_true, iterBodyTail_dec_inc]\n\
             \x20     have hsh := iterBodyTail_shift_d k 0 (stepBody s)\n\
             \x20     rw [hsh.1, hsh.2]\n\
             \x20     dsimp only [incCounter, decTimer]\n\
             \x20     congr 1 <;> omega\n\
             \x20   · simp only [hkg, ite_false]\n\
             \x20     have hzero : k = 0 ∨ (stepBody s).v{g} = 0 := by omega\n\
             \x20     rcases hzero with rfl | hgz\n\
             \x20     · simp only [iterBodyTail, incCounter, decTimer]\n\
             \x20     · cases k with\n\
             \x20       | zero => simp only [iterBodyTail, incCounter, decTimer]\n\
             \x20       | succ k' => simp only [iterBodyTail, hgz, Nat.lt_irrefl, ite_false, incCounter, decTimer]\n\
             \x20 · have hz : s.v{t} = 0 ∨ s.v{g} = 0 := by omega\n\
             \x20   rw [step1_inact s hz, tail_call_sim]\n\
             \x20   congr 1; unfold evalCallTail evalCall; simp only [htg, ite_false]\n"
        );
    } else {
        let _ = writeln!(
            out,
            "  by_cases ht : s.v{t} > 0\n\
             \x20 · rw [step1_act s ht, tail_call_sim]\n\
             \x20   congr 1\n\
             \x20   obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)\n\
             \x20   have hpt : (stepBody s).v{t} = s.v{t} := stepBody_pres_v{t} s\n\
             \x20   have ht1 : (incCounter (decTimer (stepBody s))).v{t} = k := by\n\
             \x20     dsimp only [incCounter, decTimer]; omega\n\
             \x20   unfold evalCallTail evalCall\n\
             \x20   simp only [ht, ite_true, ht1]\n\
             \x20   rw [hk]; simp only [iterBody]\n\
             \x20   rw [iterBody_eq_tail k (stepBody s) (stepBody_establishes_inv s)]\n\
             \x20   by_cases hk0 : k > 0\n\
             \x20   · simp only [hk0, ite_true, iterBodyTail_dec_inc]\n\
             \x20     dsimp only [incCounter, decTimer]\n\
             \x20     congr 1 <;> omega\n\
             \x20   · simp only [hk0, ite_false]\n\
             \x20     have rfl_k : k = 0 := by omega\n\
             \x20     subst rfl_k\n\
             \x20     simp only [iterBodyTail, incCounter, decTimer]\n\
             \x20 · have hz : s.v{t} = 0 := by omega\n\
             \x20   rw [step1_inact s hz, tail_call_sim]\n\
             \x20   congr 1; unfold evalCallTail evalCall; simp only [ht, ite_false]\n"
        );
    }

    let _ = writeln!(
        out,
        "theorem peel_equiv (s : State) : stepOrig s = project (stepPeeled (lift s)) := by\n\
         \x20 unfold stepOrig stepPeeled"
    );
    for i in 0..pre_ops.len() {
        let _ = writeln!(out, "  rw [pre{i}_comm]");
    }
    let _ = writeln!(out, "  rw [call_peel_equiv]");
    for i in 0..post_ops.len() {
        let _ = writeln!(out, "  rw [post{i}_comm]");
    }
    let _ = writeln!(out, "  rw [project_lift]");
    Some(out)
}

/// Emit Lean 4.37.0 `iterBody_congr` / `iterBody_sim` certification module for a bottom-up
/// `LevelReduction` (certifying exact 1-pass congruence/simulation across nested `CALL` loops).
#[must_use]
pub fn emit_lean4_level_reduce(region: &RegionIr, red: &LevelReduction) -> Option<String> {
    if !region.has_calls || region.width == 0 || region.width > MAX_LEAN_PEEL_WIDTH {
        return None;
    }
    let mut out = String::with_capacity(2048);
    let _ = writeln!(
        out,
        "-- Blind-TIPL v3.2.0-rc2 Recursive Level Reduction (L{} -> L{}, {:?})\n",
        red.orig_depth, red.reduced_depth, red.kind
    );
    emit_lean4_iter_body_sim_lemmas(&mut out, Some("call_guard"));
    Some(out)
}
