//! Zero-axiom, zero-sorry, zero-Mathlib Lean 4.37.0 equivalence certifier for
//! `DeadCallElim`, `IdempotentPreGuard`, `IdempotentGuardRelay` (and dispatcher for `StutteringFlatten`).

use blind_ir::{CompactOp, RegionIr, RegionItem};
use core::fmt::Write;

use crate::hierarchy::compositional_prove::{compute_body_must_zero, extract_flat_call_ops};
use crate::lean4_export::common::{emit_struct_decl, target_mults};

use super::lean4_multi::emit_lean4_multi_call;
use super::lean4_peel::{emit_lean4_call_peel, emit_lean4_level_reduce};
use super::lean4_stutter::emit_lean4_stuttering;
pub(super) use super::peel::{peel_call_pass1, reduce_level_bottom_up};
use super::{
    choose_relay_plan, classify_idempotent_body, propagate_must_zero, split_single_call, IdempKind,
    L1ReduceRegime, L1Reduction, RelayPlan,
};

const MAX_LEAN_WIDTH: usize = 32;

/// Tactic suffix chained with `<;>` so goals already closed by `simp only` succeed cleanly.
pub(super) const CLOSE_BRANCHES: &str = "grind";

pub(super) fn emit_struct(out: &mut String, name: &str, pfx: &str, w: usize) {
    emit_struct_decl(out, name, pfx, w, Some("DecidableEq"));
}

pub(super) fn mk_tup(fields: &[String]) -> String {
    format!("⟨{}⟩", fields.join(", "))
}

pub(super) fn emit_op(out: &mut String, name: &str, ty: &str, pfx: &str, w: usize, op: &CompactOp) {
    let mults = target_mults(op, w);
    let add_m = |b: String, amt: &str, m: usize| match (b.as_str(), m) {
        ("0", 0) => "0".into(),
        ("0", 1) => amt.into(),
        ("0", 2) => format!("{amt} + {amt}"),
        (_, 0) => b,
        (_, 1) => format!("{b} + {amt}"),
        (_, 2) => format!("{b} + {amt} + {amt}"),
        (_, k) => format!("{b} + {k} * {amt}"),
    };
    let _ = writeln!(out, "def {name} (s : {ty}) : {ty} :=");
    let ind = if op.nguard > 0 {
        let cond = op
            .guard_slice()
            .iter()
            .map(|&g| format!("s.{pfx}{g} > 0"))
            .collect::<Vec<_>>()
            .join(" ∧ ");
        let _ = writeln!(out, "  if {cond} then");
        "    "
    } else {
        "  "
    };
    if op.nsrc == 1 {
        let s0 = op.sources[0] as usize;
        let amt = format!("s.{pfx}{s0}");
        let fs: Vec<String> = (0..w)
            .map(|v| {
                let b = if v == s0 {
                    "0".into()
                } else {
                    format!("s.{pfx}{v}")
                };
                add_m(b, &amt, mults[v])
            })
            .collect();
        let _ = writeln!(out, "{ind}{}", mk_tup(&fs));
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let mk_br = |lo: usize, hi: usize| {
            let amt = format!("s.{pfx}{lo}");
            let fs: Vec<String> = (0..w)
                .map(|v| {
                    let base = if v == lo {
                        "0".into()
                    } else if v == hi {
                        format!("s.{pfx}{hi} - s.{pfx}{lo}")
                    } else {
                        format!("s.{pfx}{v}")
                    };
                    add_m(base, &amt, mults[v])
                })
                .collect();
            mk_tup(&fs)
        };
        let _ = writeln!(
            out,
            "{ind}if s.{pfx}{a} ≤ s.{pfx}{b} then\n{ind}  {}\n{ind}else\n{ind}  {}",
            mk_br(a, b),
            mk_br(b, a)
        );
    }
    if op.nguard > 0 {
        let _ = writeln!(out, "  else\n    s");
    }
    let _ = writeln!(out);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_call_def(
    out: &mut String,
    sfx: &str,
    w: usize,
    t: usize,
    g_opt: Option<usize>,
    c_opt: Option<usize>,
    n_body: usize,
    b_pfx: &str,
) {
    let body_e = (0..n_body).fold("s".to_string(), |acc, i| format!("{b_pfx}{i} ({acc})"));
    let _ = writeln!(
        out,
        "def stepBody{sfx} (s : State) : State :=\n  {body_e}\n"
    );
    let exit_fields = |dn: &str| {
        let fs: Vec<String> = (0..w)
            .map(|v| {
                let mut e = format!("y.v{v}");
                if v == t {
                    e = format!("{e} - {dn}");
                }
                if c_opt == Some(v) {
                    e = format!("{e} + {dn}");
                }
                e
            })
            .collect();
        mk_tup(&fs)
    };
    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "def iterBody{sfx} : Nat → Nat → State → State × Nat\n\
             \x20 | 0, d, s => (s, d)\n\
             \x20 | n + 1, d, s => if s.v{g} > 0 then iterBody{sfx} n (d + 1) (stepBody{sfx} s) else (s, d)\n\n\
             def evalCall{sfx} (s : State) : State :=\n\
             \x20 if s.v{t} > 0 ∧ s.v{g} > 0 then\n\
             \x20   let p := iterBody{sfx} s.v{t} 0 s\n\
             \x20   let y := p.1\n\
             \x20   let dn := p.2\n\
             \x20   {}\n\
             \x20 else s\n",
            exit_fields("dn")
        );
    } else {
        let _ = writeln!(
            out,
            "def iterBody{sfx} : Nat → State → State\n\
             \x20 | 0, s => s\n\
             \x20 | n + 1, s => iterBody{sfx} n (stepBody{sfx} s)\n\n\
             def evalCall{sfx} (s : State) : State :=\n\
             \x20 if s.v{t} > 0 then\n\
             \x20   let y := iterBody{sfx} s.v{t} s\n\
             \x20   {}\n\
             \x20 else s\n",
            exit_fields(&format!("s.v{t}"))
        );
    }
}

pub(super) fn emit_body_pres_lemmas(out: &mut String, vars: &[usize], n_body: usize) {
    for &pv in vars {
        for i in 0..n_body {
            let _ = writeln!(
                out,
                "theorem bodyOp{i}_pres_v{pv} (s : State) : (evalBodyOp{i} s).v{pv} = s.v{pv} := by\n\
                 \x20 cases s; simp only [evalBodyOp{i}] <;> (try split) <;> (try split) <;> rfl\n"
            );
        }
        let _ = writeln!(
            out,
            "theorem stepBody_pres_v{pv} (s : State) : (stepBody s).v{pv} = s.v{pv} := by\n\
             \x20 unfold stepBody"
        );
        for i in (0..n_body).rev() {
            let _ = writeln!(out, "  rw [bodyOp{i}_pres_v{pv}]");
        }
        let _ = writeln!(out);
    }
}

fn emit_lift_proj_zero(out: &mut String, w: usize, orig_to_flat: &[usize]) -> Option<()> {
    let mut flat_to_orig = vec![usize::MAX; w];
    for (ov, &fv) in orig_to_flat.iter().enumerate() {
        if fv >= w || flat_to_orig[fv] != usize::MAX {
            return None;
        }
        flat_to_orig[fv] = ov;
    }
    let lf: Vec<String> = flat_to_orig.iter().map(|&ov| format!("s.v{ov}")).collect();
    let pf: Vec<String> = orig_to_flat.iter().map(|&fv| format!("f.f{fv}")).collect();
    let _ = writeln!(
        out,
        "def lift (s : State) : FlatState := {}\n\
         def project (f : FlatState) : State := {}\n\
         theorem project_lift (s : State) : project (lift s) = s := by cases s; rfl\n",
        mk_tup(&lf),
        mk_tup(&pf)
    );
    Some(())
}

fn emit_mz_lemmas(out: &mut String, ops: &[CompactOp], w: usize, op_pfx: &str, lem_pfx: &str) {
    let mut z = vec![false; w];
    for (i, &op) in ops.iter().enumerate() {
        let dead = op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .copied()
            .find(|&u| z[u as usize]);
        if let Some(u) = dead {
            let _ = writeln!(
                out,
                "theorem {lem_pfx}{i}_dead (s : State) (h : s.v{u} = 0) : {op_pfx}{i} s = s := by\n\
                 \x20 cases s; simp only [{op_pfx}{i}] at * <;> {CLOSE_BRANCHES}\n"
            );
        } else {
            if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
                let s0 = op.sources[0] as usize;
                if !op.target_slice().contains(&(s0 as u32)) {
                    let _ = writeln!(
                        out,
                        "theorem {lem_pfx}{i}_z{s0} (s : State) : ({op_pfx}{i} s).v{s0} = 0 := by\n\
                         \x20 cases s; simp [{op_pfx}{i}]\n"
                    );
                }
            }
            for (v, &is_zero) in z.iter().enumerate().take(w) {
                if is_zero && !op.target_slice().contains(&(v as u32)) {
                    let _ = writeln!(
                        out,
                        "theorem {lem_pfx}{i}_p{v} (s : State) (h : s.v{v} = 0) : ({op_pfx}{i} s).v{v} = 0 := by\n\
                         \x20 cases s; simp only [{op_pfx}{i}] at * <;> {CLOSE_BRANCHES}\n"
                    );
                }
            }
        }
        propagate_must_zero(&[op], &mut z);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_mz_step(
    out: &mut String,
    i: usize,
    op: CompactOp,
    w: usize,
    op_pfx: &str,
    lem_pfx: &str,
    z: &mut [bool],
    expr: &mut String,
) {
    let next = format!("{op_pfx}{i} ({expr})");
    let dead = op
        .src_slice()
        .iter()
        .chain(op.guard_slice())
        .copied()
        .find(|&u| z[u as usize]);
    if let Some(u) = dead {
        let _ = writeln!(
            out,
            "  have hd_{i} : {next} = {expr} := {lem_pfx}{i}_dead ({expr}) hz_{u}"
        );
        for (v, &is_zero) in z.iter().enumerate().take(w) {
            if is_zero {
                let _ = writeln!(
                    out,
                    "  have hz_{v} : ({next}).v{v} = 0 := by rw [hd_{i}]; exact hz_{v}"
                );
            }
        }
    } else {
        for (v, &is_zero) in z.iter().enumerate().take(w) {
            if is_zero && !op.target_slice().contains(&(v as u32)) {
                let _ = writeln!(
                    out,
                    "  have hz_{v} : ({next}).v{v} = 0 := {lem_pfx}{i}_p{v} ({expr}) hz_{v}"
                );
            }
        }
        if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
            let s0 = op.sources[0] as usize;
            if !op.target_slice().contains(&(s0 as u32)) {
                let _ = writeln!(
                    out,
                    "  have hz_{s0} : ({next}).v{s0} = 0 := {lem_pfx}{i}_z{s0} ({expr})"
                );
            }
        }
    }
    propagate_must_zero(&[op], z);
    *expr = next;
}

fn emit_lean4_dead_call(region: &RegionIr, red: &L1Reduction) -> Option<String> {
    let w = region.width;
    let mut out = String::with_capacity(4096);
    let _ = writeln!(
        out,
        "-- Blind Wave 69: DeadCallElim (zero-axiom Lean 4.37.0)\n"
    );
    emit_struct(&mut out, "State", "v", w);
    emit_struct(&mut out, "FlatState", "f", w);
    emit_lift_proj_zero(&mut out, w, &red.orig_to_flat)?;

    enum Item {
        Flat(usize),
        Call(usize, usize),
    }
    let (mut z, mut fi, mut ci) = (vec![false; w], 0usize, 0usize);
    let (mut seq, mut raw_ops) = (Vec::new(), Vec::new());
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    emit_op(&mut out, &format!("evalL1Op{fi}"), "State", "v", w, &op);
                    let fop = *red.flat_ops.get(fi)?;
                    emit_op(
                        &mut out,
                        &format!("evalL0Op{fi}"),
                        "FlatState",
                        "f",
                        w,
                        &fop,
                    );
                    propagate_must_zero(&[op], &mut z);
                    raw_ops.push(op);
                    seq.push(Item::Flat(fi));
                    fi += 1;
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
                let dv = if z[*timer as usize] {
                    *timer as usize
                } else {
                    guard.filter(|&g| z[g as usize])? as usize
                };
                for (bi, bop) in body.iter().enumerate() {
                    emit_op(&mut out, &format!("evalC{ci}Op{bi}"), "State", "v", w, bop);
                }
                emit_call_def(
                    &mut out,
                    &ci.to_string(),
                    w,
                    *timer as usize,
                    guard.map(|g| g as usize),
                    counter.map(|c| c as usize),
                    body.len(),
                    &format!("evalC{ci}Op"),
                );
                seq.push(Item::Call(ci, dv));
                ci += 1;
            }
        }
    }
    if fi != red.flat_ops.len() || ci == 0 {
        return None;
    }

    let l1_e = seq.iter().fold("s".to_string(), |acc, it| match it {
        Item::Flat(i) => format!("evalL1Op{i} ({acc})"),
        Item::Call(c, _) => format!("evalCall{c} ({acc})"),
    });
    let l0_e = (0..fi).fold("f".to_string(), |acc, i| format!("evalL0Op{i} ({acc})"));
    let _ = writeln!(
        out,
        "def stepL1 (s : State) : State :=\n  {l1_e}\n\n\
         def stepL0 (f : FlatState) : FlatState :=\n  {l0_e}\n"
    );
    for i in 0..fi {
        let _ = writeln!(
            out,
            "theorem op{i}_comm (s : State) : evalL0Op{i} (lift s) = lift (evalL1Op{i} s) := by\n\
             \x20 cases s; simp only [evalL0Op{i}, evalL1Op{i}, lift] <;> {CLOSE_BRANCHES}\n"
        );
    }
    emit_mz_lemmas(&mut out, &raw_ops, w, "evalL1Op", "mz");
    for it in &seq {
        if let Item::Call(c, dv) = *it {
            let _ = writeln!(
                out,
                "theorem call{c}_dead (s : State) (h : s.v{dv} = 0) : evalCall{c} s = s := by\n\
                 \x20 simp [evalCall{c}, h]\n"
            );
        }
    }
    let last_call = seq.iter().rposition(|it| matches!(it, Item::Call(..)))?;
    let _ = writeln!(
        out,
        "theorem l1_reduce_equiv (s : State) : stepL1 s = project (stepL0 (lift s)) := by\n\
         \x20 unfold stepL1 stepL0"
    );
    for i in 0..fi {
        let _ = writeln!(out, "  rw [op{i}_comm]");
    }
    let _ = writeln!(out, "  rw [project_lift]");
    let (mut z_now, mut expr) = (vec![false; w], "s".to_string());
    for (idx, it) in seq.iter().enumerate() {
        if idx > last_call {
            break;
        }
        match *it {
            Item::Flat(i) => {
                emit_mz_step(
                    &mut out, i, raw_ops[i], w, "evalL1Op", "mz", &mut z_now, &mut expr,
                );
            }
            Item::Call(c, dv) => {
                let _ = writeln!(out, "  rw [call{c}_dead ({expr}) hz_{dv}]");
            }
        }
    }
    Some(out)
}

fn emit_lift_proj_relay(
    out: &mut String,
    w: usize,
    r_flat: usize,
    g1: usize,
    orig_to_flat: &[usize],
) -> Option<()> {
    let fw = w + 1;
    if r_flat >= fw || g1 >= w {
        return None;
    }
    let mut role: Vec<Option<usize>> = vec![None; fw];
    for (ov, &fv) in orig_to_flat.iter().enumerate() {
        if fv >= fw || fv == r_flat || role[fv].is_some() {
            return None;
        }
        role[fv] = Some(ov);
    }
    let lwr: Vec<String> = (0..fw)
        .map(|fv| {
            if fv == r_flat {
                "r".into()
            } else {
                format!("s.v{}", role[fv].unwrap())
            }
        })
        .collect();
    let pf: Vec<String> = orig_to_flat.iter().map(|&fv| format!("f.f{fv}")).collect();
    let zg: Vec<String> = (0..w)
        .map(|v| {
            if v == g1 {
                "0".into()
            } else {
                format!("s.v{v}")
            }
        })
        .collect();
    let _ = writeln!(
        out,
        "def liftWithR (s : State) (r : Nat) : FlatState := {}\n\
         def lift (s : State) : FlatState := liftWithR s 0\n\
         def project (f : FlatState) : State := {}\n\
         theorem project_lift (s : State) : project (lift s) = s := by cases s; rfl\n\
         def zeroG (s : State) : State := {}\n",
        mk_tup(&lwr),
        mk_tup(&pf),
        mk_tup(&zg)
    );
    Some(())
}

fn emit_lean4_idempotent(
    region: &RegionIr,
    red: &L1Reduction,
    relay: Option<RelayPlan>,
) -> Option<String> {
    let w = region.width;
    let sp = split_single_call(region)?;
    let kind = classify_idempotent_body(&sp.body_ops, w)?;
    let (t, g_opt, c_opt) = (
        sp.timer as usize,
        sp.guard.map(|g| g as usize),
        sp.counter.map(|c| c as usize),
    );
    let (n_pre, n_body, n_post) = (sp.pre_ops.len(), sp.body_ops.len(), sp.post_ops.len());
    let extra = usize::from(relay.is_some());
    let (fw, body_base, hdr_i, post_base) = (
        w + extra,
        n_pre + extra,
        n_pre + n_body + 2 * extra,
        n_pre + n_body + 1 + 2 * extra,
    );
    if red.flat_width != fw || red.flat_ops.len() != post_base + n_post {
        return None;
    }

    let mut out = String::with_capacity(6144);
    let label = if relay.is_some() {
        "IdempotentGuardRelay"
    } else {
        "IdempotentPreGuard"
    };
    let _ = writeln!(out, "-- Blind: {label} (zero-axiom Lean 4.37.0)\n");
    emit_struct(&mut out, "State", "v", w);
    emit_struct(&mut out, "FlatState", "f", fw);
    if let Some(plan) = relay {
        emit_lift_proj_relay(
            &mut out,
            w,
            red.relay_var()?,
            plan.relay_src as usize,
            &red.orig_to_flat,
        )?;
    } else {
        emit_lift_proj_zero(&mut out, w, &red.orig_to_flat)?;
    }

    for (i, op) in sp.pre_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalPre{i}"), "State", "v", w, op);
    }
    for (i, op) in sp.body_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalBodyOp{i}"), "State", "v", w, op);
    }
    emit_call_def(&mut out, "", w, t, g_opt, c_opt, n_body, "evalBodyOp");
    for (i, op) in sp.post_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalPost{i}"), "State", "v", w, op);
    }
    let l1_pre = (0..n_pre).fold("s".to_string(), |a, i| format!("evalPre{i} ({a})"));
    let l1_full = (0..n_post).fold(format!("evalCall ({l1_pre})"), |a, i| {
        format!("evalPost{i} ({a})")
    });
    let _ = writeln!(out, "def stepL1 (s : State) : State :=\n  {l1_full}\n");

    for (i, op) in red.flat_ops.iter().enumerate() {
        emit_op(&mut out, &format!("evalL0Op{i}"), "FlatState", "f", fw, op);
    }
    let l0_full =
        (0..red.flat_ops.len()).fold("f".to_string(), |a, i| format!("evalL0Op{i} ({a})"));
    let _ = writeln!(
        out,
        "def stepL0 (f : FlatState) : FlatState :=\n  {l0_full}\n"
    );

    let mut pres = vec![t];
    pres.extend(g_opt);
    pres.extend(c_opt);
    emit_body_pres_lemmas(&mut out, &pres, n_body);

    match kind {
        IdempKind::NoTargetFeedsRead => {
            let mut reads: Vec<usize> = Vec::new();
            for op in &sp.body_ops {
                for &v in op.src_slice().iter().chain(op.guard_slice()) {
                    if !reads.contains(&(v as usize)) {
                        reads.push(v as usize);
                    }
                }
            }
            for (i, body_op) in sp.body_ops.iter().enumerate().take(n_body) {
                for &rv in &reads {
                    let _ = writeln!(
                        out,
                        "theorem bodyOp{i}_mono_v{rv} (s : State) : (evalBodyOp{i} s).v{rv} ≤ s.v{rv} := by\n\
                         \x20 cases s; simp only [evalBodyOp{i}] <;> {CLOSE_BRANCHES}\n"
                    );
                }
                let cond = body_op
                    .src_slice()
                    .iter()
                    .chain(body_op.guard_slice())
                    .map(|&v| format!("s.v{v} = 0"))
                    .collect::<Vec<_>>()
                    .join(" ∨ ");
                let _ = writeln!(
                    out,
                    "def cleared{i} (s : State) : Prop := {cond}\n\
                     theorem bodyOp{i}_clears (s : State) : cleared{i} (evalBodyOp{i} s) := by\n\
                     \x20 cases s; simp only [cleared{i}, evalBodyOp{i}] <;> {CLOSE_BRANCHES}\n\
                     theorem bodyOp{i}_noop (s : State) (h : cleared{i} s) : evalBodyOp{i} s = s := by\n\
                     \x20 cases s; simp only [cleared{i}, evalBodyOp{i}] at * <;> {CLOSE_BRANCHES}\n"
                );
                for j in 0..n_body {
                    let _ = writeln!(
                        out,
                        "theorem bodyOp{j}_pres_cl{i} (s : State) (h : cleared{i} s) : cleared{i} (evalBodyOp{j} s) := by\n\
                         \x20 simp only [cleared{i}] at *"
                    );
                    for &v in sp.body_ops[i]
                        .src_slice()
                        .iter()
                        .chain(sp.body_ops[i].guard_slice())
                    {
                        let _ = writeln!(out, "  have hm_{v} := bodyOp{j}_mono_v{v} s");
                    }
                    let _ = writeln!(out, "  omega\n");
                }
            }
            let _ = writeln!(
                out,
                "theorem stepBody_idempotent (s : State) : stepBody (stepBody s) = stepBody s := by"
            );
            let mut expr = "s".to_string();
            for i in 0..n_body {
                let next = format!("evalBodyOp{i} ({expr})");
                let _ = writeln!(
                    out,
                    "  have hc_{i} : cleared{i} ({next}) := bodyOp{i}_clears ({expr})"
                );
                for p in 0..i {
                    let _ = writeln!(
                        out,
                        "  have hc_{p} : cleared{p} ({next}) := bodyOp{i}_pres_cl{p} ({expr}) hc_{p}"
                    );
                }
                expr = next;
            }
            let _ = writeln!(
                out,
                "  change stepBody ({expr}) = {expr}\n  unfold stepBody"
            );
            for i in 0..n_body {
                let _ = writeln!(out, "  rw [bodyOp{i}_noop ({expr}) hc_{i}]");
            }
            let _ = writeln!(out);
        }
        IdempKind::MustZero => {
            let mz = compute_body_must_zero(&sp.body_ops, w);
            emit_mz_lemmas(&mut out, &sp.body_ops, w, "evalBodyOp", "bmz");
            let mut wits = Vec::with_capacity(n_body);
            for (i, &op) in sp.body_ops.iter().enumerate() {
                let wit = op
                    .src_slice()
                    .iter()
                    .chain(op.guard_slice())
                    .copied()
                    .find(|&u| mz[u as usize])?;
                wits.push(wit);
                let _ = writeln!(
                    out,
                    "theorem bodyOp{i}_noop_mz (s : State) (h : s.v{wit} = 0) : evalBodyOp{i} s = s := by\n\
                     \x20 cases s; simp only [evalBodyOp{i}] at * <;> {CLOSE_BRANCHES}\n"
                );
            }
            let _ = writeln!(
                out,
                "theorem stepBody_idempotent (s : State) : stepBody (stepBody s) = stepBody s := by"
            );
            let (mut z_now, mut expr) = (vec![false; w], "s".to_string());
            for (i, &op) in sp.body_ops.iter().enumerate() {
                emit_mz_step(
                    &mut out,
                    i,
                    op,
                    w,
                    "evalBodyOp",
                    "bmz",
                    &mut z_now,
                    &mut expr,
                );
            }
            let _ = writeln!(
                out,
                "  change stepBody ({expr}) = {expr}\n  unfold stepBody"
            );
            for (i, &wit) in wits.iter().enumerate() {
                let _ = writeln!(out, "  rw [bodyOp{i}_noop_mz ({expr}) hz_{wit}]");
            }
            let _ = writeln!(out);
        }
    }

    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "theorem iterBody_succ_pos (n d : Nat) (s : State) (hg : s.v{g} > 0) :\n\
             \x20 iterBody (n + 1) d s = (stepBody s, d + n + 1) := by\n\
             \x20 induction n generalizing d s with\n\
             \x20 | zero => simp [iterBody, hg]\n\
             \x20 | succ n ih =>\n\
             \x20   change (if s.v{g} > 0 then iterBody (n + 1) (d + 1) (stepBody s) else (s, d)) = _\n\
             \x20   simp only [hg, ite_true]\n\
             \x20   have hg' : (stepBody s).v{g} > 0 := by rw [stepBody_pres_v{g}]; exact hg\n\
             \x20   rw [ih (d + 1) (stepBody s) hg', stepBody_idempotent]\n\
             \x20   simp only [Prod.mk.injEq, true_and]; omega\n"
        );
    } else {
        let _ = writeln!(
            out,
            "theorem iterBody_succ (n : Nat) (s : State) : iterBody (n + 1) s = stepBody s := by\n\
             \x20 induction n generalizing s with\n\
             \x20 | zero => rfl\n\
             \x20 | succ n ih =>\n\
             \x20   change iterBody (n + 1) (stepBody s) = stepBody s\n\
             \x20   rw [ih (stepBody s), stepBody_idempotent]\n"
        );
    }

    let lift_simp = if relay.is_some() {
        "lift, liftWithR"
    } else {
        "lift"
    };
    for i in 0..n_pre {
        let _ = writeln!(
            out,
            "theorem pre{i}_comm (s : State) : evalL0Op{i} (lift s) = lift (evalPre{i} s) := by\n\
             \x20 cases s; simp only [evalL0Op{i}, evalPre{i}, {lift_simp}] <;> {CLOSE_BRANCHES}\n"
        );
    }
    let act_c = match g_opt {
        Some(g) => format!("(ht : s.v{t} > 0) (hg : s.v{g} > 0)"),
        None => format!("(ht : s.v{t} > 0)"),
    };
    let inact_c = match g_opt {
        Some(g) => format!("(h : s.v{t} = 0 ∨ s.v{g} = 0)"),
        None => format!("(h : s.v{t} = 0)"),
    };
    if let Some(plan) = relay {
        let g1 = plan.relay_src as usize;
        let (load_i, rest_i) = (n_pre, body_base + n_body);
        let _ = writeln!(
            out,
            "theorem load_act (s : State) {act_c} : evalL0Op{load_i} (lift s) = liftWithR (zeroG s) s.v{g1} := by\n\
             \x20 cases s; simp only [evalL0Op{load_i}, lift, liftWithR, zeroG] at * <;> {CLOSE_BRANCHES}\n\
             theorem load_inact (s : State) {inact_c} : evalL0Op{load_i} (lift s) = lift s := by\n\
             \x20 cases s; simp only [evalL0Op{load_i}, lift, liftWithR] at * <;> {CLOSE_BRANCHES}\n\
             theorem restore_act (s : State) : evalL0Op{rest_i} (liftWithR (zeroG s) s.v{g1}) = lift s := by\n\
             \x20 cases s; simp only [evalL0Op{rest_i}, lift, liftWithR, zeroG] <;> {CLOSE_BRANCHES}\n\
             theorem restore_inact (s : State) : evalL0Op{rest_i} (lift s) = lift s := by\n\
             \x20 cases s; simp only [evalL0Op{rest_i}, lift, liftWithR] <;> {CLOSE_BRANCHES}\n"
        );
    }
    for i in 0..n_body {
        let li = body_base + i;
        if let Some(plan) = relay {
            let g1 = plan.relay_src as usize;
            let _ = writeln!(
                out,
                "theorem gbody{i}_act (s : State) {act_c} : evalL0Op{li} (liftWithR (zeroG s) s.v{g1}) = liftWithR (zeroG (evalBodyOp{i} s)) (evalBodyOp{i} s).v{g1} := by\n\
                 \x20 cases s; simp only [evalL0Op{li}, evalBodyOp{i}, liftWithR, zeroG] at * <;> {CLOSE_BRANCHES}"
            );
        } else {
            let _ = writeln!(
                out,
                "theorem gbody{i}_act (s : State) {act_c} : evalL0Op{li} (lift s) = lift (evalBodyOp{i} s) := by\n\
                 \x20 cases s; simp only [evalL0Op{li}, evalBodyOp{i}, lift] at * <;> {CLOSE_BRANCHES}"
            );
        }
        let _ = writeln!(
            out,
            "theorem gbody{i}_inact (s : State) {inact_c} : evalL0Op{li} (lift s) = lift s := by\n\
             \x20 cases s; simp only [evalL0Op{li}, {lift_simp}] at * <;> {CLOSE_BRANCHES}\n"
        );
    }
    let hdr_fs: Vec<String> = (0..w)
        .map(|v| {
            if v == t {
                "0".into()
            } else if c_opt == Some(v) {
                format!("s.v{v} + s.v{t}")
            } else {
                format!("s.v{v}")
            }
        })
        .collect();
    let _ = writeln!(
        out,
        "def applyHdr (s : State) : State := {}\n\
         theorem hdr_act (s : State) {act_c} : evalL0Op{hdr_i} (lift s) = lift (applyHdr s) := by\n\
         \x20 cases s; simp only [evalL0Op{hdr_i}, applyHdr, {lift_simp}] at * <;> {CLOSE_BRANCHES}\n\
         theorem hdr_inact (s : State) {inact_c} : evalL0Op{hdr_i} (lift s) = lift s := by\n\
         \x20 cases s; simp only [evalL0Op{hdr_i}, {lift_simp}] at * <;> {CLOSE_BRANCHES}\n",
        mk_tup(&hdr_fs)
    );
    for i in 0..n_post {
        let li = post_base + i;
        let _ = writeln!(
            out,
            "theorem post{i}_comm (s : State) : evalL0Op{li} (lift s) = lift (evalPost{i} s) := by\n\
             \x20 cases s; simp only [evalL0Op{li}, evalPost{i}, {lift_simp}] <;> {CLOSE_BRANCHES}\n"
        );
    }

    let call_l0 = (n_pre..=hdr_i).fold("lift s".to_string(), |a, i| format!("evalL0Op{i} ({a})"));
    let _ = writeln!(
        out,
        "theorem call_equiv (s : State) : {call_l0} = lift (evalCall s) := by"
    );
    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "  by_cases htg : s.v{t} > 0 ∧ s.v{g} > 0\n  · obtain ⟨ht, hg⟩ := htg"
        );
    } else {
        let _ = writeln!(out, "  by_cases ht : s.v{t} > 0\n  ·");
    }
    let mut expr = "s".to_string();
    let args = if g_opt.is_some() { "ht_c hg_c" } else { "ht_c" };
    let _ = writeln!(out, "    have ht_c : s.v{t} > 0 := ht");
    if let Some(g) = g_opt {
        let _ = writeln!(out, "    have hg_c : s.v{g} > 0 := hg");
    }
    if relay.is_some() {
        let _ = writeln!(out, "    rw [load_act s {args}]");
    }
    for i in 0..n_body {
        let _ = writeln!(out, "    rw [gbody{i}_act ({expr}) {args}]");
        let next = format!("evalBodyOp{i} ({expr})");
        let _ = writeln!(
            out,
            "    have ht_c : ({next}).v{t} > 0 := by rw [bodyOp{i}_pres_v{t}]; exact ht_c"
        );
        if let Some(g) = g_opt {
            let _ = writeln!(
                out,
                "    have hg_c : ({next}).v{g} > 0 := by rw [bodyOp{i}_pres_v{g}]; exact hg_c"
            );
        }
        expr = next;
    }
    if relay.is_some() {
        let _ = writeln!(out, "    rw [restore_act ({expr})]");
    }
    let hpc = c_opt.map_or_else(String::new, |c| {
        format!("have hpc := stepBody_pres_v{c} s\n    ")
    });
    let _ = writeln!(
        out,
        "    rw [hdr_act ({expr}) {args}]\n\
         \x20   change lift (applyHdr (stepBody s)) = lift (evalCall s)\n\
         \x20   congr 1; unfold evalCall"
    );
    if let Some(g) = g_opt {
        let _ = writeln!(
            out,
            "    simp only [ht, hg, and_self, ite_true]\n\
             \x20   obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)\n\
             \x20   rw [hk, iterBody_succ_pos k 0 s hg]\n\
             \x20   have hpt := stepBody_pres_v{t} s\n\
             \x20   {hpc}dsimp only [applyHdr]; congr 1 <;> omega\n\
             \x20 · have hz : s.v{t} = 0 ∨ s.v{g} = 0 := by omega"
        );
    } else {
        let _ = writeln!(
            out,
            "    simp only [ht, ite_true]\n\
             \x20   obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)\n\
             \x20   rw [hk, iterBody_succ k s]\n\
             \x20   have hpt := stepBody_pres_v{t} s\n\
             \x20   {hpc}dsimp only [applyHdr]; congr 1 <;> omega\n\
             \x20 · have hz : s.v{t} = 0 := by omega"
        );
    }
    if relay.is_some() {
        let _ = writeln!(out, "    rw [load_inact s hz]");
    }
    for i in 0..n_body {
        let _ = writeln!(out, "    rw [gbody{i}_inact s hz]");
    }
    if relay.is_some() {
        let _ = writeln!(out, "    rw [restore_inact s]");
    }
    let _ = writeln!(
        out,
        "    rw [hdr_inact s hz]\n\
         \x20   unfold evalCall; simp only [{}ite_false]\n",
        if g_opt.is_some() { "htg, " } else { "ht, " }
    );
    let _ = writeln!(
        out,
        "theorem l1_reduce_equiv (s : State) : stepL1 s = project (stepL0 (lift s)) := by\n\
         \x20 unfold stepL1 stepL0"
    );
    for i in 0..n_pre {
        let _ = writeln!(out, "  rw [pre{i}_comm]");
    }
    let _ = writeln!(out, "  rw [call_equiv]");
    for i in 0..n_post {
        let _ = writeln!(out, "  rw [post{i}_comm]");
    }
    let _ = writeln!(out, "  rw [project_lift]");
    Some(out)
}

/// Emit a standalone, zero-`axiom`, zero-`sorry`, zero-`Mathlib`, zero-`native_decide` Lean 4.37.0
/// proof certifying the exact equivalence of `red` for `region`.
#[must_use]
pub fn emit_lean4_l1_reduce(region: &RegionIr, red: &L1Reduction) -> Option<String> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_LEAN_WIDTH
        || red.orig_to_flat.len() != region.width
    {
        return None;
    }
    match red.regime {
        L1ReduceRegime::DeadCallElim => {
            emit_lean4_dead_call(region, red).or_else(|| emit_lean4_multi_call(region, red))
        }
        L1ReduceRegime::IdempotentPreGuard => {
            if split_single_call(region).is_some() {
                emit_lean4_idempotent(region, red, None)
            } else {
                emit_lean4_multi_call(region, red)
            }
        }
        L1ReduceRegime::IdempotentGuardRelay => {
            let sp = split_single_call(region)?;
            let plan = choose_relay_plan(&sp)?;
            emit_lean4_idempotent(region, red, Some(plan))
        }
        L1ReduceRegime::StutteringFlatten => emit_lean4_stuttering(region, red),
    }
}

/// Dispatch Lean 4.37.0 emission for Pass-1 delta peeling or bottom-up level reduction.
#[must_use]
pub fn emit_lean4_peel_or_level(region: &RegionIr) -> Option<String> {
    peel_call_pass1(region)
        .and_then(|p| emit_lean4_call_peel(region, &p))
        .or_else(|| {
            reduce_level_bottom_up(region).and_then(|r| emit_lean4_level_reduce(region, &r))
        })
}
