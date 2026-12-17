//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 equivalence certifier for multi-`CALL`
//! `DeadCallElim` and `IdempotentPreGuard` reductions (`extra_vars == 0`).
//!
//! Extracted into its own module to keep `l1_reduce/lean4.rs` well under 960 LOC.

use blind_ir::{CompactOp, RegionIr, RegionItem};
use core::fmt::Write;

use crate::hierarchy::compositional_prove::{compute_body_must_zero, extract_flat_call_ops};

use super::lean4::{
    emit_body_pres_lemmas, emit_call_def, emit_op, emit_struct, mk_tup, CLOSE_BRANCHES,
};
use super::{
    classify_idempotent_body, is_valid_tipl_op, propagate_must_zero, sorted_compact_op, IdempKind,
    L1Reduction,
};

enum MultiPlanItem {
    FlatOp {
        orig_op: CompactOp,
        l0_idx: usize,
        out_mz: Vec<bool>,
    },
    DeadCall {
        timer: usize,
        guard: Option<usize>,
        counter: Option<usize>,
        body_ops: Vec<CompactOp>,
        dead_var: usize,
        out_mz: Vec<bool>,
    },
    IdempCall {
        timer: usize,
        guard: Option<usize>,
        counter: Option<usize>,
        body_ops: Vec<CompactOp>,
        idemp_kind: IdempKind,
        l0_start: usize,
        l0_count: usize,
        out_mz: Vec<bool>,
    },
}

fn mz_prop(s_var: &str, mz: &[bool]) -> String {
    let zs: Vec<String> = mz
        .iter()
        .enumerate()
        .filter(|&(_, &z)| z)
        .map(|(v, _)| format!("{s_var}.v{v} = 0"))
        .collect();
    if zs.is_empty() {
        "True".into()
    } else {
        zs.join(" ∧ ")
    }
}

fn build_multi_plan(region: &RegionIr, red: &L1Reduction) -> Option<Vec<MultiPlanItem>> {
    if red.extra_vars != 0 || red.flat_width != region.width {
        return None;
    }
    let w = region.width;
    let mut must_zero = vec![false; w];
    let mut plan = Vec::new();
    let mut l0_pos = 0usize;

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    if !is_valid_tipl_op(&op, w) {
                        return None;
                    }
                    propagate_must_zero(&[op], &mut must_zero);
                    plan.push(MultiPlanItem::FlatOp {
                        orig_op: op,
                        l0_idx: l0_pos,
                        out_mz: must_zero.clone(),
                    });
                    l0_pos += 1;
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let body =
                    extract_flat_call_ops(w, *timer, *guard, *counter, child, local_to_parent)?;
                if body.is_empty() || !body.iter().all(|op| is_valid_tipl_op(op, w)) {
                    return None;
                }
                let t = *timer as usize;
                let g_opt = guard.map(|g| g as usize);
                let c_opt = counter.map(|c| c as usize);
                if must_zero[t] {
                    plan.push(MultiPlanItem::DeadCall {
                        timer: t,
                        guard: g_opt,
                        counter: c_opt,
                        body_ops: body,
                        dead_var: t,
                        out_mz: must_zero.clone(),
                    });
                } else if let Some(g) = g_opt.filter(|&g| must_zero[g]) {
                    plan.push(MultiPlanItem::DeadCall {
                        timer: t,
                        guard: g_opt,
                        counter: c_opt,
                        body_ops: body,
                        dead_var: g,
                        out_mz: must_zero.clone(),
                    });
                } else {
                    let kind = classify_idempotent_body(&body, w)?;
                    let l0_start = l0_pos;
                    let mut seg_ops = Vec::with_capacity(body.len() + 1);
                    for op in &body {
                        let mut g: smallvec::SmallVec<[u32; 2]> =
                            op.guard_slice().iter().copied().collect();
                        if !g.contains(timer) {
                            if g.len() >= 2 {
                                return None;
                            }
                            g.push(*timer);
                        }
                        if let Some(gv) = *guard {
                            if !g.contains(&gv) {
                                if g.len() >= 2 {
                                    return None;
                                }
                                g.push(gv);
                            }
                        }
                        seg_ops.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
                    }
                    let hdr_g: smallvec::SmallVec<[u32; 1]> = (*guard).into_iter().collect();
                    let hdr_c: smallvec::SmallVec<[u32; 1]> = (*counter).into_iter().collect();
                    seg_ops.push(sorted_compact_op(&[*timer], &hdr_g, &hdr_c));
                    propagate_must_zero(&seg_ops, &mut must_zero);
                    let l0_count = seg_ops.len();
                    l0_pos += l0_count;
                    plan.push(MultiPlanItem::IdempCall {
                        timer: t,
                        guard: g_opt,
                        counter: c_opt,
                        body_ops: body,
                        idemp_kind: kind,
                        l0_start,
                        l0_count,
                        out_mz: must_zero.clone(),
                    });
                }
            }
        }
    }
    if l0_pos != red.flat_ops.len() {
        return None;
    }
    Some(plan)
}

#[allow(clippy::too_many_arguments)]
fn emit_idemp_call_lemmas(
    out: &mut String,
    cid: usize,
    w: usize,
    t: usize,
    g_opt: Option<usize>,
    c_opt: Option<usize>,
    body_ops: &[CompactOp],
    kind: IdempKind,
    l0_start: usize,
) {
    let n_body = body_ops.len();
    let sfx = format!("_{cid}");
    let mut pres = vec![t];
    if let Some(g) = g_opt {
        pres.push(g);
    }
    if let Some(c) = c_opt {
        pres.push(c);
    }
    for &pv in &pres {
        for i in 0..n_body {
            let _ = writeln!(
                out,
                "theorem c{cid}_bop{i}_pres_v{pv} (s : State) : (evalBodyOp_{cid}_{i} s).v{pv} = s.v{pv} := by\n\
                 \x20 cases s; simp only [evalBodyOp_{cid}_{i}] <;> {CLOSE_BRANCHES}\n"
            );
        }
        let rws: Vec<String> = (0..n_body)
            .rev()
            .map(|i| format!("c{cid}_bop{i}_pres_v{pv}"))
            .collect();
        let _ = writeln!(
            out,
            "theorem stepBody{sfx}_pres_v{pv} (s : State) : (stepBody{sfx} s).v{pv} = s.v{pv} := by\n\
             \x20 unfold stepBody{sfx}; rw [{}]\n",
            rws.join(", ")
        );
    }

    match kind {
        IdempKind::NoTargetFeedsRead => {
            let _ = writeln!(
                out,
                "theorem stepBody{sfx}_idemp (s : State) : stepBody{sfx} (stepBody{sfx} s) = stepBody{sfx} s := by\n\
                 \x20 cases s; simp only [stepBody{sfx}{}] <;> {CLOSE_BRANCHES}\n",
                (0..n_body)
                    .map(|i| format!(", evalBodyOp_{cid}_{i}"))
                    .collect::<String>()
            );
        }
        IdempKind::MustZero => {
            let mz = compute_body_must_zero(body_ops, w);
            let zp = mz_prop("s", &mz);
            let ops_list: String = (0..n_body)
                .map(|i| format!(", evalBodyOp_{cid}_{i}"))
                .collect();
            let _ = writeln!(
                out,
                "theorem stepBody{sfx}_zeros (s : State) : {} := by\n\
                 \x20 cases s; simp only [stepBody{sfx}{ops_list}] <;> {CLOSE_BRANCHES}\n\
                 theorem stepBody{sfx}_noop (s : State) (hz : {zp}) : stepBody{sfx} s = s := by\n\
                 \x20 cases s; simp only [stepBody{sfx}{ops_list}] at * <;> {CLOSE_BRANCHES}\n\
                 theorem stepBody{sfx}_idemp (s : State) : stepBody{sfx} (stepBody{sfx} s) = stepBody{sfx} s :=\n\
                 \x20 stepBody{sfx}_noop _ (stepBody{sfx}_zeros s)\n",
                mz_prop(&format!("(stepBody{sfx} s)"), &mz)
            );
        }
    }

    let apply_fs: Vec<String> = (0..w)
        .map(|v| {
            if v == t {
                "0".into()
            } else if c_opt == Some(v) {
                format!("y.v{v} + tv")
            } else {
                format!("y.v{v}")
            }
        })
        .collect();
    let tv_param = if c_opt.is_some() { "tv" } else { "_tv" };
    let _ = writeln!(
        out,
        "def applyHdr{sfx} (y : State) ({tv_param} : Nat) : State := {}\n",
        mk_tup(&apply_fs)
    );
    let hdr_li = l0_start + n_body;
    let act_c = match g_opt {
        Some(g) => format!("(ht : s.v{t} > 0) (hg : s.v{g} > 0)"),
        None => format!("(ht : s.v{t} > 0)"),
    };
    let inact_c = match g_opt {
        Some(g) => format!("(hz : s.v{t} = 0 ∨ s.v{g} = 0)"),
        None => format!("(hz : s.v{t} = 0)"),
    };
    for i in 0..n_body {
        let li = l0_start + i;
        let _ = writeln!(
            out,
            "theorem c{cid}_gb{i}_act (s : State) {act_c} : evalL0Op{li} (lift s) = lift (evalBodyOp_{cid}_{i} s) := by\n\
             \x20 cases s; simp only [evalL0Op{li}, evalBodyOp_{cid}_{i}, lift] at * <;> {CLOSE_BRANCHES}\n\
             theorem c{cid}_gb{i}_inact (s : State) {inact_c} : evalL0Op{li} (lift s) = lift s := by\n\
             \x20 cases s; simp only [evalL0Op{li}, lift] at * <;> {CLOSE_BRANCHES}\n"
        );
    }
    let _ = writeln!(
        out,
        "theorem c{cid}_hdr_act (s : State) {act_c} : evalL0Op{hdr_li} (lift s) = lift (applyHdr{sfx} s s.v{t}) := by\n\
         \x20 cases s; simp only [evalL0Op{hdr_li}, applyHdr{sfx}, lift] at * <;> {CLOSE_BRANCHES}\n\
         theorem c{cid}_hdr_inact (s : State) {inact_c} : evalL0Op{hdr_li} (lift s) = lift s := by\n\
         \x20 cases s; simp only [evalL0Op{hdr_li}, lift] at * <;> {CLOSE_BRANCHES}\n"
    );

    let seg_e = (l0_start..=hdr_li).fold("f".to_string(), |a, li| format!("evalL0Op{li} ({a})"));
    let _ = writeln!(
        out,
        "def evalL0Seg{sfx} (f : FlatState) : FlatState := {seg_e}\n"
    );

    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "theorem iterBody{sfx}_succ (n d : Nat) (s : State) (hg : s.v{g} > 0) :\n\
             \x20 iterBody{sfx} (n + 1) d s = (stepBody{sfx} s, d + n + 1) := by\n\
             \x20 induction n generalizing d s with\n\
             \x20 | zero => simp [iterBody{sfx}, hg]\n\
             \x20 | succ m ih =>\n\
             \x20   change (if s.v{g} > 0 then iterBody{sfx} (m + 1) (d + 1) (stepBody{sfx} s) else (s, d)) = _\n\
             \x20   simp only [hg, ite_true]\n\
             \x20   have hg' : (stepBody{sfx} s).v{g} > 0 := by rw [stepBody{sfx}_pres_v{g}]; exact hg\n\
             \x20   rw [ih (d + 1) (stepBody{sfx} s) hg', stepBody{sfx}_idemp]; congr 1; omega\n\n\
             theorem call{sfx}_equiv (s : State) : evalL0Seg{sfx} (lift s) = lift (evalCall{sfx} s) := by\n\
             \x20 unfold evalL0Seg{sfx}\n\
             \x20 by_cases htg : s.v{t} > 0 ∧ s.v{g} > 0\n\
             \x20 · rcases htg with ⟨ht, hg⟩"
        );
        let mut cur = "s".to_string();
        let (mut cur_ht, mut cur_hg) = ("ht".to_string(), "hg".to_string());
        for i in 0..n_body {
            let _ = writeln!(out, "    rw [c{cid}_gb{i}_act ({cur}) {cur_ht} {cur_hg}]");
            let next = format!("evalBodyOp_{cid}_{i} ({cur})");
            let _ = writeln!(
                out,
                "    have ht_{i} : ({next}).v{t} > 0 := by rw [c{cid}_bop{i}_pres_v{t}]; exact {cur_ht}\n\
                 \x20   have hg_{i} : ({next}).v{g} > 0 := by rw [c{cid}_bop{i}_pres_v{g}]; exact {cur_hg}"
            );
            cur = next;
            cur_ht = format!("ht_{i}");
            cur_hg = format!("hg_{i}");
        }
        let hpc = c_opt.map_or_else(String::new, |c| {
            format!("have hpc := stepBody{sfx}_pres_v{c} s; ")
        });
        let _ = writeln!(
            out,
            "    rw [c{cid}_hdr_act ({cur}) {cur_ht} {cur_hg}]\n\
             \x20   change lift (applyHdr{sfx} (stepBody{sfx} s) (stepBody{sfx} s).v{t}) = lift (evalCall{sfx} s)\n\
             \x20   congr 1; unfold evalCall{sfx}; simp only [ht, hg, and_self, ite_true]\n\
             \x20   obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)\n\
             \x20   rw [hk, iterBody{sfx}_succ k 0 s hg]\n\
             \x20   have hpt := stepBody{sfx}_pres_v{t} s; {hpc}dsimp only [applyHdr{sfx}]; congr 1 <;> omega\n\
             \x20 · have hz : s.v{t} = 0 ∨ s.v{g} = 0 := by omega"
        );
        for i in 0..n_body {
            let _ = writeln!(out, "    rw [c{cid}_gb{i}_inact s hz]");
        }
        let _ = writeln!(
            out,
            "    rw [c{cid}_hdr_inact s hz]; unfold evalCall{sfx}; simp only [htg, ite_false]\n"
        );
    } else {
        let _ = writeln!(
            out,
            "theorem iterBody{sfx}_succ (n : Nat) (s : State) : iterBody{sfx} (n + 1) s = stepBody{sfx} s := by\n\
             \x20 induction n generalizing s with\n\
             \x20 | zero => rfl\n\
             \x20 | succ m ih => change iterBody{sfx} (m + 1) (stepBody{sfx} s) = stepBody{sfx} s; rw [ih (stepBody{sfx} s), stepBody{sfx}_idemp]\n\n\
             theorem call{sfx}_equiv (s : State) : evalL0Seg{sfx} (lift s) = lift (evalCall{sfx} s) := by\n\
             \x20 unfold evalL0Seg{sfx}\n\
             \x20 by_cases ht : s.v{t} > 0\n\
             \x20 ·"
        );
        let mut cur = "s".to_string();
        let mut cur_ht = "ht".to_string();
        for i in 0..n_body {
            let _ = writeln!(out, "    rw [c{cid}_gb{i}_act ({cur}) {cur_ht}]");
            let next = format!("evalBodyOp_{cid}_{i} ({cur})");
            let _ = writeln!(
                out,
                "    have ht_{i} : ({next}).v{t} > 0 := by rw [c{cid}_bop{i}_pres_v{t}]; exact {cur_ht}"
            );
            cur = next;
            cur_ht = format!("ht_{i}");
        }
        let hpc = c_opt.map_or_else(String::new, |c| {
            format!("have hpc := stepBody{sfx}_pres_v{c} s; ")
        });
        let _ = writeln!(
            out,
            "    rw [c{cid}_hdr_act ({cur}) {cur_ht}]\n\
             \x20   change lift (applyHdr{sfx} (stepBody{sfx} s) (stepBody{sfx} s).v{t}) = lift (evalCall{sfx} s)\n\
             \x20   congr 1; unfold evalCall{sfx}; simp only [ht, ite_true]\n\
             \x20   obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)\n\
             \x20   rw [hk, iterBody{sfx}_succ k s]\n\
             \x20   have hpt := stepBody{sfx}_pres_v{t} s; {hpc}dsimp only [applyHdr{sfx}]; congr 1 <;> omega\n\
             \x20 · have hz : s.v{t} = 0 := by omega"
        );
        for i in 0..n_body {
            let _ = writeln!(out, "    rw [c{cid}_gb{i}_inact s hz]");
        }
        let _ = writeln!(
            out,
            "    rw [c{cid}_hdr_inact s hz]; unfold evalCall{sfx}; simp only [ht, ite_false]\n"
        );
    }
    let _ = emit_body_pres_lemmas;
}

/// Emit standalone Lean 4.37.0 equivalence proof for multi-`CALL` `DeadCallElim` / `IdempotentPreGuard`.
pub(super) fn emit_lean4_multi_call(region: &RegionIr, red: &L1Reduction) -> Option<String> {
    let plan = build_multi_plan(region, red)?;
    let w = region.width;
    let mut inv = vec![0usize; w];
    for (ov, &fv) in red.orig_to_flat.iter().enumerate() {
        if fv >= w {
            return None;
        }
        inv[fv] = ov;
    }

    let mut out = String::with_capacity(8192);
    let _ = writeln!(
        out,
        "-- Blind v3.1.0: Multi-CALL {:?} (zero-axiom Lean 4.37.0)\n",
        red.regime
    );
    emit_struct(&mut out, "State", "v", w);
    emit_struct(&mut out, "FlatState", "f", w);

    let lift_fs: Vec<String> = (0..w).map(|fv| format!("s.v{}", inv[fv])).collect();
    let proj_fs: Vec<String> = red
        .orig_to_flat
        .iter()
        .map(|&fv| format!("f.f{fv}"))
        .collect();
    let _ = writeln!(
        out,
        "def lift (s : State) : FlatState := {}\n\
         def project (f : FlatState) : State := {}\n\
         theorem project_lift (s : State) : project (lift s) = s := by cases s; rfl\n",
        mk_tup(&lift_fs),
        mk_tup(&proj_fs)
    );

    // Emit original ops/calls and L0 ops.
    let mut orig_step_names: Vec<String> = Vec::with_capacity(plan.len());
    for (idx, item) in plan.iter().enumerate() {
        match item {
            MultiPlanItem::FlatOp { orig_op, .. } => {
                let name = format!("evalOrigOp_{idx}");
                emit_op(&mut out, &name, "State", "v", w, orig_op);
                orig_step_names.push(name);
            }
            MultiPlanItem::DeadCall {
                timer,
                guard,
                counter,
                body_ops,
                ..
            }
            | MultiPlanItem::IdempCall {
                timer,
                guard,
                counter,
                body_ops,
                ..
            } => {
                for (bi, bop) in body_ops.iter().enumerate() {
                    emit_op(
                        &mut out,
                        &format!("evalBodyOp_{idx}_{bi}"),
                        "State",
                        "v",
                        w,
                        bop,
                    );
                }
                emit_call_def(
                    &mut out,
                    &format!("_{idx}"),
                    w,
                    *timer,
                    *guard,
                    *counter,
                    body_ops.len(),
                    &format!("evalBodyOp_{idx}_"),
                );
                orig_step_names.push(format!("evalCall_{idx}"));
            }
        }
    }
    let l1_e = orig_step_names
        .iter()
        .fold("s".to_string(), |a, f| format!("{f} ({a})"));
    let _ = writeln!(out, "def stepL1 (s : State) : State :=\n  {l1_e}\n");

    for (li, op) in red.flat_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalL0Op{li}"), "FlatState", "f", w, op);
    }
    let l0_e = (0..red.flat_ops.len()).fold("f".to_string(), |a, i| format!("evalL0Op{i} ({a})"));
    let _ = writeln!(out, "def stepL0 (f : FlatState) : FlatState :=\n  {l0_e}\n");

    // Emit per-item simulation + must-zero lemmas.
    let mut prev_mz = vec![false; w];
    for (idx, item) in plan.iter().enumerate() {
        let pre_p = mz_prop("s", &prev_mz);
        match item {
            MultiPlanItem::FlatOp { l0_idx, out_mz, .. } => {
                let post_p = mz_prop(&format!("(evalOrigOp_{idx} s)"), out_mz);
                let _ = writeln!(
                    out,
                    "theorem item_{idx}_comm (s : State) : evalL0Op{l0_idx} (lift s) = lift (evalOrigOp_{idx} s) := by\n\
                     \x20 cases s; simp only [evalL0Op{l0_idx}, evalOrigOp_{idx}, lift] <;> {CLOSE_BRANCHES}\n\
                     theorem item_{idx}_mz (s : State) (_h : {pre_p}) : {post_p} := by\n\
                     \x20 cases s; simp only [evalOrigOp_{idx}] at * <;> {CLOSE_BRANCHES}\n"
                );
                prev_mz = out_mz.clone();
            }
            MultiPlanItem::DeadCall {
                dead_var, out_mz, ..
            } => {
                let _ = writeln!(
                    out,
                    "theorem item_{idx}_dead (s : State) (h : {pre_p}) : evalCall_{idx} s = s := by\n\
                     \x20 have hz : s.v{dead_var} = 0 := by omega\n\
                     \x20 unfold evalCall_{idx}; simp [hz]\n"
                );
                prev_mz = out_mz.clone();
            }
            MultiPlanItem::IdempCall {
                timer,
                guard,
                counter,
                body_ops,
                idemp_kind,
                l0_start,
                l0_count,
                out_mz,
            } => {
                emit_idemp_call_lemmas(
                    &mut out,
                    idx,
                    w,
                    *timer,
                    *guard,
                    *counter,
                    body_ops,
                    *idemp_kind,
                    *l0_start,
                );
                let post_p = mz_prop(&format!("(evalCall_{idx} s)"), out_mz);
                let ops_list: String = (*l0_start..(*l0_start + *l0_count))
                    .map(|li| format!(", evalL0Op{li}"))
                    .collect();
                let _ = writeln!(
                    out,
                    "theorem item_{idx}_mz (s : State) (_h : {pre_p}) : {post_p} := by\n\
                     \x20 have heq := congrArg project (call_{idx}_equiv s)\n\
                     \x20 rw [project_lift] at heq; rw [← heq]\n\
                     \x20 cases s; simp only [evalL0Seg_{idx}, project, lift{ops_list}] at * <;> {CLOSE_BRANCHES}\n"
                );
                prev_mz = out_mz.clone();
            }
        }
    }

    // Main theorem: rewrite L0 pass step-by-step into L1 pass.
    let _ = writeln!(
        out,
        "theorem l1_reduce_equiv (s : State) : stepL1 s = project (stepL0 (lift s)) := by\n\
         \x20 unfold stepL1 stepL0"
    );
    let mut cur_s = "s".to_string();
    let mut cur_hmz = "trivial".to_string();
    for (idx, item) in plan.iter().enumerate() {
        match item {
            MultiPlanItem::FlatOp { .. } => {
                let _ = writeln!(out, "  rw [item_{idx}_comm ({cur_s})]");
                let _ = writeln!(
                    out,
                    "  have hmz_{idx} := item_{idx}_mz ({cur_s}) ({cur_hmz})"
                );
                cur_s = format!("evalOrigOp_{idx} ({cur_s})");
                cur_hmz = format!("hmz_{idx}");
            }
            MultiPlanItem::DeadCall { .. } => {
                let _ = writeln!(out, "  rw [item_{idx}_dead ({cur_s}) ({cur_hmz})]");
            }
            MultiPlanItem::IdempCall {
                l0_start, l0_count, ..
            } => {
                let seg_call = (*l0_start..(*l0_start + *l0_count))
                    .fold(format!("lift ({cur_s})"), |a, li| {
                        format!("evalL0Op{li} ({a})")
                    });
                let _ = writeln!(
                    out,
                    "  have hseg_{idx} : {seg_call} = lift (evalCall_{idx} ({cur_s})) := call_{idx}_equiv ({cur_s})\n\
                     \x20 rw [hseg_{idx}]"
                );
                let _ = writeln!(
                    out,
                    "  have hmz_{idx} := item_{idx}_mz ({cur_s}) ({cur_hmz})"
                );
                cur_s = format!("evalCall_{idx} ({cur_s})");
                cur_hmz = format!("hmz_{idx}");
            }
        }
    }
    let _ = writeln!(out, "  rw [project_lift]");
    Some(out)
}
