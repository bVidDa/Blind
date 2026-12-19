//! Shared Lean 4 core codegen primitives used across `lean4_export`, `l0/*_export`,
//! `l0/hier_past_basin*`, `l0/universal_*`, `hierarchy/l1_reduce/lean4*`, and
//! `proof_cert/hier_past_lean4*`.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::past_basin::BackwardBasinConeSpec;

#[path = "common_walk.rs"]
mod walk;
pub(crate) use walk::{
    apply_fire_delta_vals, apply_fire_one_vals, compose_past_expr, emit_basin_leaf,
    emit_linear_step_branch, emit_past_cone_branch, identity_past_vals,
};

/// Symbolic execution branch taken by a single `CompactOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpBranch {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
}

/// Deduplicated guard variable indices preserving first-seen order.
pub(crate) fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::with_capacity(op.nguard as usize);
    for &g in op.guard_slice() {
        let gu = g as usize;
        if !out.contains(&gu) {
            out.push(gu);
        }
    }
    out
}

/// Target multiplicity histogram for `op` over `0..width`.
pub(crate) fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() {
        if (t as usize) < width {
            m[t as usize] += 1;
        }
    }
    m
}

/// Compute modified `(var, expr)` field updates for `branch` on state identifier `st`.
pub(crate) fn branch_updates(st: &str, branch: OpBranch, mults: &[usize]) -> Vec<(usize, String)> {
    let sc = |v: usize, m: usize| match m {
        0 => "0".into(),
        1 => format!("{st}.x{v}"),
        k => format!("{k} * {st}.x{v}"),
    };
    let add = |d: usize, s: usize, m: usize| match m {
        0 => format!("{st}.x{d}"),
        1 => format!("{st}.x{d} + {st}.x{s}"),
        k => format!("{st}.x{d} + {k} * {st}.x{s}"),
    };
    let mut up = Vec::new();
    match branch {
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
                    up.push((v, format!("{st}.x{bg} - {st}.x{sm}")));
                } else if v == bg && m >= 2 {
                    up.push((v, add(bg, sm, m - 1)));
                } else if v != sm && v != bg && m > 0 {
                    up.push((v, add(v, sm, m)));
                }
            }
        }
    }
    up
}

/// Format `{ st with x0 := e0, ... }` or `st` when `up` is empty.
pub(crate) fn fmt_struct_update(st: &str, up: &[(usize, String)]) -> String {
    if up.is_empty() {
        st.into()
    } else {
        format!(
            "{{ {st} with {} }}",
            up.iter()
                .map(|(v, e)| format!("x{v} := {e}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// Conjunction of per-variable equalities `{next}.x{v} = <rhs>` for `vars` under `br`.
pub(crate) fn op_branch_eq_prop(
    op: &CompactOp,
    width: usize,
    prev: &str,
    next: &str,
    vars: &[usize],
    br: OpBranch,
) -> String {
    let up = branch_updates(prev, br, &target_mults(op, width));
    vars.iter()
        .map(|&v| {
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

/// Convenience wrapper for `op_branch_eq_prop` over all variables `0..width`.
pub(crate) fn op_branch_eq_prop_all(
    op: &CompactOp,
    width: usize,
    prev: &str,
    next: &str,
    br: OpBranch,
) -> String {
    let all_v: Vec<usize> = (0..width).collect();
    op_branch_eq_prop(op, width, prev, next, &all_v, br)
}

/// Emit a conjunction tactic for `n` conjuncts (`trivial`, `single`, or `exact ⟨elem, ...⟩`).
pub(crate) fn and_tac(n: usize, single: &str, elem: &str) -> String {
    match n {
        0 => "trivial".into(),
        1 => single.into(),
        k => format!("exact ⟨{}⟩", vec![elem; k].join(", ")),
    }
}

/// Soft conjunction closer (`try (first | trivial | omega)`).
pub(crate) fn and_omega(n: usize) -> String {
    and_tac(
        n,
        "try (first | trivial | omega)",
        "by try (first | trivial | omega)",
    )
}

/// Strict conjunction closer (`omega` / `by omega`, safe inside `first | ...`).
pub(crate) fn and_omega_strict(n: usize) -> String {
    and_tac(n, "omega", "by omega")
}

/// Wrap `inner` in right-associated `Or.inr ... (Or.inl inner)` for arm `idx` of `total`.
pub(crate) fn wrap_disj(inner: &str, idx: usize, total: usize) -> String {
    if total <= 1 {
        return inner.to_string();
    }
    (0..idx).fold(
        if idx + 1 == total {
            inner.to_string()
        } else {
            format!("Or.inl ({inner})")
        },
        |acc, _| format!("Or.inr ({acc})"),
    )
}

/// Destructure a right-associated `n`-way disjunction hypothesis `hyp` with per-arm tactic `arm`.
pub(crate) fn emit_disj_cases(
    s: &mut String,
    hyp: &str,
    n: usize,
    arm: impl Fn(usize, &str) -> String,
) {
    if n == 1 {
        let _ = writeln!(s, "  {}\n", arm(0, hyp));
        return;
    }
    for q in 0..n {
        let ind = " ".repeat(2 + 2 * q);
        if q + 1 < n {
            let _ = writeln!(
                s,
                "{ind}cases {hyp} with\n{ind}| inl h{q} => {}\n{ind}| inr {hyp} =>",
                arm(q, &format!("h{q}"))
            );
        } else {
            let _ = writeln!(s, "{ind}{}\n", arm(q, hyp));
        }
    }
}

/// Emit `structure {name} where {pfx}0 : Nat ...` with an optional `deriving ...` clause.
pub(crate) fn emit_struct_decl(
    s: &mut String,
    name: &str,
    field_pfx: &str,
    width: usize,
    deriving: Option<&str>,
) {
    let _ = writeln!(s, "structure {name} where");
    for v in 0..width {
        let _ = writeln!(s, "  {field_pfx}{v} : Nat");
    }
    if let Some(d) = deriving {
        let _ = writeln!(s, "  deriving {d}\n");
    } else {
        let _ = writeln!(s);
    }
}

/// Emit standard `structure State where x0 : Nat ... deriving DecidableEq, Repr`.
pub(crate) fn emit_state_struct(s: &mut String, width: usize) {
    emit_struct_decl(s, "State", "x", width, Some("DecidableEq, Repr"));
}

/// Emit `def initState : State := { x0 := ..., ... }`.
pub(crate) fn emit_init_state(s: &mut String, width: usize, initial: &[Nat]) {
    let init_f: Vec<String> = (0..width)
        .map(|v| {
            format!(
                "x{v} := {}",
                initial
                    .get(v)
                    .map_or_else(|| "0".into(), Nat::to_decimal_string)
            )
        })
        .collect();
    let _ = writeln!(s, "def initState : State := {{ {} }}\n", init_f.join(", "));
}

/// Emit `def {name} (st : State) : State := ...` matching `branch_updates` / `op_branch_eq_prop`.
pub(crate) fn emit_step_op_def(s: &mut String, name: &str, width: usize, op: &CompactOp) {
    let (guards, mults) = (dedup_guards(op), target_mults(op, width));
    let _ = writeln!(s, "def {name} (st : State) : State :=");
    for (gi, &g) in guards.iter().enumerate() {
        let _ = writeln!(s, "{}if st.x{g} > 0 then", " ".repeat(2 + 2 * gi));
    }
    let ind = " ".repeat(2 + 2 * guards.len());
    if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        let up = branch_updates("st", OpBranch::FireOne(op.sources[0] as usize), &mults);
        let _ = writeln!(s, "{ind}{}", fmt_struct_update("st", &up));
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let le = fmt_struct_update(
            "st",
            &branch_updates("st", OpBranch::FireDelta(a, b), &mults),
        );
        let gt = fmt_struct_update(
            "st",
            &branch_updates("st", OpBranch::FireDelta(b, a), &mults),
        );
        let _ = writeln!(
            s,
            "{ind}if st.x{a} <= st.x{b} then\n{ind}  {le}\n{ind}else\n{ind}  {gt}"
        );
    }
    for gi in (0..guards.len()).rev() {
        let _ = writeln!(s, "{}else st", " ".repeat(2 + 2 * gi));
    }
}

/// Emit `def stepPass (st : State) : State := {pass_expr}` and `def runSteps`.
pub(crate) fn emit_step_pass_and_run_steps(s: &mut String, pass_expr: &str) {
    let _ = writeln!(
        s,
        "def stepPass (st : State) : State := {pass_expr}\n\n\
         def runSteps : Nat -> State -> State\n  \
           | 0, st => st\n  | n + 1, st => runSteps n (stepPass st)\n"
    );
}

/// Emit `theorem runSteps_succ` and `theorem runSteps_add` (preserving the exact
/// `"theorem runSteps_succ"` split-bundle marker).
pub(crate) fn emit_runsteps_lemmas(s: &mut String) {
    let _ = writeln!(
        s,
        "theorem runSteps_succ (n : Nat) (st : State) :\n    \
           runSteps (n + 1) st = stepPass (runSteps n st) := by\n  \
           induction n generalizing st with\n  | zero => rfl\n  \
           | succ k ih => exact ih (stepPass st)\n\n\
         theorem runSteps_add (a b : Nat) (st : State) :\n    \
           runSteps (a + b) st = runSteps b (runSteps a st) := by\n  \
           induction a generalizing st with\n  | zero =>\n    \
             have h : 0 + b = b := by omega\n    rw [h]; rfl\n  \
           | succ k ih =>\n    \
             have h : k + 1 + b = (k + b) + 1 := by omega\n    \
             rw [h]; exact ih (stepPass st)\n"
    );
}

/// Emit `theorem {pfx}_runSteps` by induction on `t` using `{pfx}_stepPass`.
pub(crate) fn emit_runsteps_ind(s: &mut String, pfx: &str, pred: &str) {
    let _ = writeln!(
        s,
        "theorem {pfx}_runSteps (t : Nat) (st : State) (h : {pred} st) : {pred} (runSteps t st) := by\n  \
           induction t generalizing st with\n  | zero => exact h\n  \
           | succ n ih => exact ih (stepPass st) ({pfx}_stepPass st h)\n"
    );
}

/// Emit `theorem State.eq_of_fields`.
pub(crate) fn emit_state_eq_of_fields(s: &mut String, width: usize) {
    let fp: Vec<String> = (0..width)
        .map(|v| format!("(h{v} : a.x{v} = b.x{v})"))
        .collect();
    let rws: Vec<String> = (0..width).map(|v| format!("h{v}")).collect();
    let _ = writeln!(
        s,
        "theorem State.eq_of_fields {{a b : State}} {} : a = b := by\n  \
           cases a; cases b; dsimp only at *; rw [{}]\n",
        fp.join(" "),
        rws.join(", ")
    );
}

/// Emit pure (zero-tactic) `def checkPrefixPos : Nat -> State -> Bool`.
pub(crate) fn emit_check_prefix_pos_def(s: &mut String, sv: usize) {
    let _ = writeln!(
        s,
        "def checkPrefixPos : Nat -> State -> Bool\n  \
           | 0, _ => true\n  \
           | n + 1, st => if st.x{sv} > 0 then checkPrefixPos n (stepPass st) else false\n"
    );
}

/// Emit `theorem checkPrefixPos_sound`.
pub(crate) fn emit_check_prefix_pos_sound(s: &mut String, sv: usize) {
    let _ = writeln!(
        s,
        "theorem checkPrefixPos_sound (k : Nat) (st : State) (h : checkPrefixPos k st = true)\n    \
             (t : Nat) (ht : t < k) : (runSteps t st).x{sv} > 0 := by\n  \
           induction k generalizing st t with\n  | zero => omega\n  | succ m ih =>\n    \
             simp only [checkPrefixPos] at h\n    split at h\n    \
             · cases t with\n      | zero => assumption\n      \
               | succ t' => exact ih (stepPass st) h t' (by omega)\n    \
             · cases h\n"
    );
}

/// Emit `def checkPrefixPos`, `theorem checkPrefixPos_sound`, and `theorem prefix_pos`.
pub(crate) fn emit_prefix_pos_full(s: &mut String, sv: usize, p_expr: &str) {
    emit_check_prefix_pos_def(s, sv);
    emit_check_prefix_pos_sound(s, sv);
    let _ = writeln!(
        s,
        "theorem prefix_pos (t : Nat) (ht : t < {p_expr}) : (runSteps t initState).x{sv} > 0 :=\n  \
           checkPrefixPos_sound {p_expr} initState (by decide) t ht\n"
    );
}

/// Chunk size (steps per `by decide` block) for [`emit_chunked_prefix_and_pos`].
pub(crate) const LEAN4_PREFIX_CHUNK: usize = 64;

fn fmt_state_literal(width: usize, st: &[Nat]) -> String {
    let flds: Vec<String> = (0..width)
        .map(|v| format!("x{v} := {}", st[v].to_decimal_string()))
        .collect();
    format!("{{ {} }}", flds.join(", "))
}

/// Emit `def checkRunAndPos`, `theorem checkRunAndPos_eq`, and `theorem checkRunAndPos_pos`.
/// Evaluating `st == st` at each step forces every field of `st` to normal form strictly,
/// avoiding deep lazy thunks (`maxRecDepth`) and certifying both state equality and positivity
/// in a single `by decide` pass.
fn emit_check_run_and_pos_defs(s: &mut String, sv: usize) {
    let _ = writeln!(
        s,
        "def checkRunAndPos : Nat -> State -> State -> Bool\n  \
           | 0, st, tgt => decide (st = tgt)\n  \
           | n + 1, st, tgt =>\n    \
             if st.x{sv} > 0 then\n      \
               if (st == st) then checkRunAndPos n (stepPass st) tgt else false\n    \
             else false\n\n\
         theorem checkRunAndPos_eq (k : Nat) (st tgt : State) (h : checkRunAndPos k st tgt = true) :\n    \
             runSteps k st = tgt := by\n  \
           induction k generalizing st with\n  \
           | zero =>\n    \
             simp only [checkRunAndPos, decide_eq_true_eq] at h\n    exact h\n  \
           | succ m ih =>\n    \
             simp only [checkRunAndPos] at h\n    \
             split at h\n    \
             · split at h\n      \
               · exact ih (stepPass st) h\n      \
               · cases h\n    \
             · cases h\n\n\
         theorem checkRunAndPos_pos (k : Nat) (st tgt : State) (h : checkRunAndPos k st tgt = true)\n    \
             (t : Nat) (ht : t < k) : (runSteps t st).x{sv} > 0 := by\n  \
           induction k generalizing st t with\n  | zero => omega\n  | succ m ih =>\n    \
             simp only [checkRunAndPos] at h\n    \
             split at h\n    \
             · split at h\n      \
               · cases t with\n        | zero => assumption\n        \
                 | succ t' => exact ih (stepPass st) h t' (by omega)\n      \
               · cases h\n    \
             · cases h\n"
    );
}

/// Emit 64-step chunked prefix state equality (`eq_thm : runSteps total_expr start_expr = end_expr`)
/// and prefix positivity (`pos_thm (t : Nat) (ht : t < total_expr) : (runSteps t start_expr).x{sv} > 0`)
/// using `runSteps_add` so prefixes up to 2048 verify in Lean 4.37.0 well under `maxHeartbeats`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_chunked_prefix_and_pos(
    s: &mut String,
    ops: &[CompactOp],
    width: usize,
    sv: usize,
    start_state: &[Nat],
    steps: usize,
    start_expr: &str,
    total_expr: &str,
    end_expr: &str,
    chunk_pfx: &str,
    eq_thm: &str,
    pos_thm: &str,
    emit_defs: bool,
) -> Vec<Nat> {
    if emit_defs {
        emit_check_run_and_pos_defs(s, sv);
    }
    let mut cur = start_state.to_vec();
    if steps <= LEAN4_PREFIX_CHUNK {
        for _ in 0..steps {
            crate::literal::step_ops_nat(ops, &mut cur);
        }
        let _ = writeln!(
            s,
            "theorem {chunk_pfx}_chk : checkRunAndPos {total_expr} {start_expr} {end_expr} = true := by\n  decide\n\n\
             theorem {eq_thm} : runSteps {total_expr} {start_expr} = {end_expr} :=\n  \
               checkRunAndPos_eq {total_expr} {start_expr} {end_expr} {chunk_pfx}_chk\n\n\
             theorem {pos_thm} (t : Nat) (ht : t < {total_expr}) : (runSteps t {start_expr}).x{sv} > 0 :=\n  \
               checkRunAndPos_pos {total_expr} {start_expr} {end_expr} {chunk_pfx}_chk t ht\n"
        );
        return cur;
    }

    let mut chunks: Vec<usize> = Vec::new();
    let mut rem = steps;
    while rem > LEAN4_PREFIX_CHUNK {
        chunks.push(LEAN4_PREFIX_CHUNK);
        rem -= LEAN4_PREFIX_CHUNK;
    }
    if rem > 0 {
        chunks.push(rem);
    }
    let m = chunks.len();
    for (i, &c) in chunks.iter().enumerate() {
        for _ in 0..c {
            crate::literal::step_ops_nat(ops, &mut cur);
        }
        if i + 1 < m {
            let _ = writeln!(
                s,
                "def {chunk_pfx}_st_{} : State := {}",
                i + 1,
                fmt_state_literal(width, &cur)
            );
        }
    }
    let _ = writeln!(s);

    for (i, &c) in chunks.iter().enumerate() {
        let src = if i == 0 {
            start_expr.to_string()
        } else {
            format!("{chunk_pfx}_st_{i}")
        };
        let dst = if i + 1 == m {
            end_expr.to_string()
        } else {
            format!("{chunk_pfx}_st_{}", i + 1)
        };
        let _ = writeln!(
            s,
            "theorem {chunk_pfx}_chk_{i} : checkRunAndPos {c} {src} {dst} = true := by decide\n\
             theorem {chunk_pfx}_step_{i} : runSteps {c} {src} = {dst} :=\n  \
               checkRunAndPos_eq {c} {src} {dst} {chunk_pfx}_chk_{i}\n\
             theorem {chunk_pfx}_pos_{i} (t : Nat) (ht : t < {c}) : (runSteps t {src}).x{sv} > 0 :=\n  \
               checkRunAndPos_pos {c} {src} {dst} {chunk_pfx}_chk_{i} t ht"
        );
    }
    let _ = writeln!(s);

    let sum_expr = chunks
        .iter()
        .rev()
        .skip(1)
        .fold(chunks[m - 1].to_string(), |acc, &c| {
            format!("{c} + ({acc})")
        });
    let rws: Vec<String> = (0..(m - 1))
        .map(|i| format!("runSteps_add, {chunk_pfx}_step_{i}"))
        .collect();
    let _ = writeln!(
        s,
        "theorem {eq_thm} : runSteps {total_expr} {start_expr} = {end_expr} := by\n  \
           have hsum : {total_expr} = {sum_expr} := rfl\n  \
           rw [hsum]\n  \
           rw [{}]\n  \
           exact {chunk_pfx}_step_{}\n",
        rws.join(", "),
        m - 1
    );

    let _ = writeln!(
        s,
        "theorem {pos_thm} (t : Nat) (ht : t < {total_expr}) : (runSteps t {start_expr}).x{sv} > 0 := by\n  \
           change t < {steps} at ht"
    );
    let mut rem_left = steps;
    for (i, &c) in chunks.iter().enumerate() {
        let var = if i == 0 {
            "t".to_string()
        } else {
            format!("t{i}")
        };
        let hyp = if i == 0 {
            "ht".to_string()
        } else {
            format!("hrem{i}")
        };
        if i + 1 == m {
            let _ = writeln!(s, "  exact {chunk_pfx}_pos_{i} {var} {hyp}\n");
        } else {
            rem_left -= c;
            let nxt_i = i + 1;
            let _ = writeln!(
                s,
                "  by_cases hc{i} : {var} < {c}\n  \
                 · exact {chunk_pfx}_pos_{i} {var} hc{i}\n  \
                 have hs{i} : {var} = {c} + ({var} - {c}) := by omega\n  \
                 rw [hs{i}, runSteps_add, {chunk_pfx}_step_{i}]\n  \
                 have hrem{nxt_i} : {var} - {c} < {rem_left} := by omega\n  \
                 generalize {var} - {c} = t{nxt_i} at hrem{nxt_i} ⊢\n  \
                 clear {hyp} hc{i} hs{i} {var}"
            );
        }
    }
    cur
}

/// Emit split-tree over all guard and delta branches of `op`, closing every leaf with `leaf`.
pub(crate) fn emit_op_split_leaves(
    s: &mut String,
    op: &CompactOp,
    target: Option<&str>,
    indent: usize,
    leaf: &str,
) {
    fn rec(s: &mut String, rg: usize, delta: bool, cmd: &str, ind_n: usize, leaf: &str) {
        let ind = " ".repeat(ind_n);
        if rg > 0 {
            let _ = writeln!(s, "{ind}{cmd}\n{ind}·");
            rec(s, rg - 1, delta, cmd, ind_n + 2, leaf);
            let _ = writeln!(s, "{ind}· {leaf}");
        } else if delta {
            let _ = writeln!(s, "{ind}{cmd}\n{ind}· {leaf}\n{ind}· {leaf}");
        } else {
            let _ = writeln!(s, "{ind}{leaf}");
        }
    }
    let cmd = target.map_or_else(|| "split".into(), |h| format!("split at {h}"));
    rec(
        s,
        dedup_guards(op).len(),
        op.nsrc == 2 && op.sources[0] != op.sources[1],
        &cmd,
        indent,
        leaf,
    );
}

/// Format a guardless `CompactOp` body for universal L0/CTS soundness proofs.
pub(crate) fn fmt_guardless_op_body(op: &CompactOp) -> String {
    let tgts = op.target_slice();
    let add_terms = |v: u32, amt: &str| -> String {
        match tgts.iter().filter(|&&t| t == v).count() {
            0 => format!("st.x{v}"),
            1 => format!("st.x{v} + {amt}"),
            k => format!("st.x{v} + {k} * {amt}"),
        }
    };
    if op.nsrc == 1 {
        let s = op.sources[0];
        let (mut ups, mut seen) = (vec![format!("x{s} := 0")], vec![s]);
        for &t in tgts {
            if !seen.contains(&t) {
                seen.push(t);
                ups.push(format!("x{t} := {}", add_terms(t, &format!("st.x{s}"))));
            }
        }
        format!("{{ st with {} }}", ups.join(", "))
    } else {
        let (a, b) = (op.sources[0], op.sources[1]);
        let mut le_ups = vec![format!("x{a} := 0"), format!("x{b} := st.x{b} - st.x{a}")];
        let mut gt_ups = vec![format!("x{a} := st.x{a} - st.x{b}"), format!("x{b} := 0")];
        let mut seen = vec![a, b];
        for &t in tgts {
            if !seen.contains(&t) {
                seen.push(t);
                le_ups.push(format!("x{t} := {}", add_terms(t, &format!("st.x{a}"))));
                gt_ups.push(format!("x{t} := {}", add_terms(t, &format!("st.x{b}"))));
            }
        }
        format!(
            "if st.x{a} <= st.x{b} then\n    {{ st with {} }}\n  else\n    {{ st with {} }}",
            le_ups.join(", "),
            gt_ups.join(", ")
        )
    }
}

/// Format a signed `i64` literal as a Lean 4 `Int` expression.
pub(crate) fn fmt_int_const(v: i64) -> String {
    if v >= 0 {
        format!("({v} : Int)")
    } else {
        format!("(-{} : Int)", v.unsigned_abs())
    }
}

/// Format a linear expression `sum c_i * (st.x_i : Int)` over Lean 4 `Int`.
pub(crate) fn fmt_int_linexpr(st: &str, terms: &[(usize, i64)]) -> String {
    let parts: Vec<String> = terms
        .iter()
        .filter(|&&(_, c)| c != 0)
        .map(|&(v, c)| match c {
            1 => format!("({st}.x{v} : Int)"),
            -1 => format!("(-({st}.x{v} : Int))"),
            k => format!("({k} : Int) * ({st}.x{v} : Int)"),
        })
        .collect();
    if parts.is_empty() {
        "(0 : Int)".into()
    } else {
        parts.join(" + ")
    }
}

/// Format `coeffs · st {cmp} rhs_s` over `Nat` with zero subtraction (splitting signs across sides).
pub(crate) fn fmt_nat_lin_cmp(st: &str, coeffs: &[i64], rhs_s: &SignedInt, cmp: &str) -> String {
    let (mut lhs, mut rhs) = (Vec::new(), Vec::new());
    for (v, &c) in coeffs.iter().enumerate() {
        if c > 0 {
            lhs.push(if c == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{c} * {st}.x{v}")
            });
        } else if c < 0 {
            let m = c.unsigned_abs();
            rhs.push(if m == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{m} * {st}.x{v}")
            });
        }
    }
    if rhs_s.is_negative() {
        lhs.push(
            rhs_s
                .neg_ref()
                .to_nat()
                .unwrap_or(Nat::ZERO)
                .to_decimal_string(),
        );
    } else if rhs_s.is_positive() {
        rhs.push(rhs_s.to_nat().unwrap_or(Nat::ZERO).to_decimal_string());
    }
    let l = if lhs.is_empty() {
        "0".into()
    } else {
        lhs.join(" + ")
    };
    let r = if rhs.is_empty() {
        "0".into()
    } else {
        rhs.join(" + ")
    };
    format!("{l} {cmp} {r}")
}

/// Format clauses of a `BackwardBasinConeSpec` over Lean 4 `Int` / `Nat`.
pub(crate) fn format_basin_cone_clauses(
    st: &str,
    width: usize,
    spec: &BackwardBasinConeSpec,
) -> Vec<String> {
    let mut cl = Vec::new();
    for v in 0..width {
        if (spec.zero_mask >> v) & 1 != 0 {
            cl.push(format!("{st}.x{v} = 0"));
        }
        if (spec.pos_mask >> v) & 1 != 0 {
            cl.push(format!("{st}.x{v} > 0"));
        }
    }
    for (coeffs, strict) in &spec.ineqs {
        let terms: Vec<(usize, i64)> = coeffs
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, c)| c != 0)
            .collect();
        cl.push(format!(
            "{} {} (0 : Int)",
            fmt_int_linexpr(st, &terms),
            if *strict { ">" } else { ">=" }
        ));
    }
    if cl.is_empty() {
        cl.push("True".into());
    }
    cl
}
