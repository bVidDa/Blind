//! Lean 4.37.0 code emission for hierarchical `CALL` past certificates:
//! 1. `emit_call_infinite_ray_module`: `InDegreeKind::InfiniteRay` for depth-1 `CALL` regions.
//! 2. `emit_lean4_hier_backward_basin`: Hierarchical Axiom 18 (`HierBackwardBasinCert`),
//!    supporting both `StutteringFlatBasin` and `DirectCallPreservingBasin`.
//!
//! Pure Lean 4 core: zero `axiom`, zero `sorry`, zero `admit`, zero `Mathlib`, zero `native_decide`.
//! Zero floating-point arithmetic, `wasm32`-clean.

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr};
use core::fmt::Write;

use crate::hierarchy::l1_flatten::flatten_l1_to_l0;
use crate::hierarchy::l1_reduce::{emit_lean4_l1_reduce, L1ReduceRegime, L1Reduction};
use crate::l0::hier_past_basin::{
    emit_direct_hier_basin_lean4, verify_hier_backward_basin_cert, HierBackwardBasinCert,
    HierBackwardBasinKind,
};
use crate::lean4_export::common::{dedup_guards, target_mults};
use crate::proof_cert::hier_past_lean4::{
    compile_depth1_region, is_valid_lean_ident, AffineState, CallPlan, CompiledCall, CompiledItem,
    ItemPlan, OpStepTrace,
};
use crate::proof_cert::{export_lean4_theorem, ProofAxiom, ProofCertificate};

const CLOSE_LIST_EQ: &str =
    "first | rfl | ((try dsimp only); (try simp only [List.cons.injEq]); repeat (first | constructor | omega))";

fn fmt_list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}

fn fmt_var_pat(p: &str, w: usize) -> String {
    fmt_list((0..w).map(|i| format!("{p}{i}")))
}

fn fmt_affine_coord(s: &Nat, d: &Nat) -> String {
    if d.is_zero() {
        s.to_decimal_string()
    } else if d == &Nat::ONE {
        if s.is_zero() {
            "k".into()
        } else {
            format!("k + {}", s.to_decimal_string())
        }
    } else if s.is_zero() {
        format!("{} * k", d.to_decimal_string())
    } else {
        format!("{} * k + {}", d.to_decimal_string(), s.to_decimal_string())
    }
}

fn fmt_aff(st: &AffineState) -> String {
    fmt_list(
        st.0.iter()
            .zip(&st.1)
            .map(|(sv, dv)| fmt_affine_coord(sv, dv)),
    )
}

pub(crate) fn fmt_add_mult(base: &str, amt: &str, mult: usize) -> String {
    match (base, mult) {
        ("0", 0) => "0".into(),
        ("0", 1) => amt.into(),
        ("0", 2) => format!("{amt} + {amt}"),
        (b, 0) => b.into(),
        (b, 1) => format!("{b} + {amt}"),
        (b, 2) => format!("{b} + {amt} + {amt}"),
        (b, m) => format!("{b} + {m} * {amt}"),
    }
}

fn emit_eval_op(s: &mut String, width: usize, op_idx: usize, op: &CompactOp) {
    let pat = fmt_var_pat("x", width);
    let (guards, mults) = (dedup_guards(op), target_mults(op, width));
    let _ = writeln!(s, "def evalOp{op_idx} : List Nat → List Nat\n  | {pat} =>");
    let mut ind = "    ".to_string();
    if !guards.is_empty() {
        let cond = guards
            .iter()
            .map(|&g| format!("x{g} > 0"))
            .collect::<Vec<_>>()
            .join(" ∧ ");
        let _ = writeln!(s, "{ind}if {cond} then");
        ind.push_str("  ");
    }
    if op.nsrc == 1 {
        let s0 = op.sources[0] as usize;
        let amt = format!("x{s0}");
        let body = fmt_list((0..width).map(|v| {
            fmt_add_mult(
                &if v == s0 { "0".into() } else { format!("x{v}") },
                &amt,
                mults[v],
            )
        }));
        let _ = writeln!(s, "{ind}{body}");
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let branch = |lo: usize, hi: usize| {
            let amt = format!("x{lo}");
            fmt_list((0..width).map(|v| {
                let base = if v == lo {
                    "0".into()
                } else if v == hi {
                    format!("x{hi} - x{lo}")
                } else {
                    format!("x{v}")
                };
                fmt_add_mult(&base, &amt, mults[v])
            }))
        };
        let _ = writeln!(
            s,
            "{ind}if x{a} ≤ x{b} then\n{ind}  {}\n{ind}else\n{ind}  {}",
            branch(a, b),
            branch(b, a)
        );
    }
    if !guards.is_empty() {
        let _ = writeln!(s, "    else\n      {pat}");
    }
    let _ = writeln!(s, "  | st => st\n");
}

fn call_names(single: bool, id: usize) -> (String, String, String) {
    if single {
        ("stepBody".into(), "iterBody".into(), "evalCall".into())
    } else {
        (
            format!("stepBody{id}"),
            format!("iterBody{id}"),
            format!("evalCall{id}"),
        )
    }
}

fn emit_call_defs(s: &mut String, width: usize, call: &CompiledCall, single: bool) {
    for &(op_idx, op) in &call.body {
        emit_eval_op(s, width, op_idx, &op);
    }
    let (sb, ib, ec) = call_names(single, call.id);
    let body_e = call.body.iter().fold("st".to_string(), |acc, &(id, _)| {
        format!("evalOp{id} ({acc})")
    });
    let _ = writeln!(s, "def {sb} (st : List Nat) : List Nat :=\n  {body_e}\n");

    let (px, py, t) = (fmt_var_pat("x", width), fmt_var_pat("y", width), call.timer);
    let exit = |dn: &str| {
        fmt_list((0..width).map(|v| {
            let mut e = format!("y{v}");
            if v == t {
                e = format!("{e} - {dn}");
            }
            if call.counter == Some(v) {
                e = format!("{e} + {dn}");
            }
            e
        }))
    };
    if let Some(g) = call.guard {
        let _ = writeln!(
            s,
            "def {ib} : Nat → Nat → List Nat → List Nat × Nat\n\
             \x20 | 0, done, st => (st, done)\n\
             \x20 | n + 1, done, st => match st with\n\
             \x20   | {px} => if x{g} > 0 then {ib} n (done + 1) ({sb} {px}) else ({px}, done)\n\
             \x20   | _ => (st, done)\n\n\
             def {ec} : List Nat → List Nat\n\
             \x20 | {px} => if x{t} > 0 ∧ x{g} > 0 then match {ib} x{t} 0 {px} with\n\
             \x20     | ({py}, done) => {}\n\
             \x20     | (st, _) => st\n\
             \x20   else {px}\n\
             \x20 | st => st\n",
            exit("done")
        );
    } else {
        let _ = writeln!(
            s,
            "def {ib} : Nat → List Nat → List Nat\n\
             \x20 | 0, st => st\n\
             \x20 | n + 1, st => {ib} n ({sb} st)\n\n\
             def {ec} : List Nat → List Nat\n\
             \x20 | {px} => if x{t} > 0 then match {ib} x{t} {px} with\n\
             \x20     | {py} => {}\n\
             \x20     | st => st\n\
             \x20   else {px}\n\
             \x20 | st => st\n",
            exit(&format!("x{t}"))
        );
    }
}

fn emit_op_trace(s: &mut String, in_st: &AffineState, steps: &[OpStepTrace], ind: &str) {
    let mut cur = in_st.clone();
    for (idx, (op_idx, gt, dl, out)) in steps.iter().enumerate() {
        let (in_e, out_e) = (fmt_aff(&cur), fmt_aff(out));
        let _ = writeln!(
            s,
            "{ind}have hop{idx} : evalOp{op_idx} {in_e} = {out_e} := by"
        );
        if gt.is_none() && dl.is_none() {
            let _ = writeln!(
                s,
                "{ind}  simp only [evalOp{op_idx}] <;> (try dsimp only) <;> (try simp only [List.cons.injEq]) <;> repeat (first | constructor | omega)"
            );
        } else {
            let _ = writeln!(s, "{ind}  simp only [evalOp{op_idx}]");
            for taken in [*gt, *dl].into_iter().flatten() {
                let dead = if taken { "isFalse" } else { "isTrue" };
                let _ = writeln!(s, "{ind}  split; case {dead} => omega");
            }
            let _ = writeln!(s, "{ind}  {CLOSE_LIST_EQ}");
        }
        let _ = writeln!(s, "{ind}rw [hop{idx}]");
        cur = out.clone();
    }
}

fn emit_call_lemmas(s: &mut String, call: &CompiledCall, plan: &CallPlan, single: bool) {
    let (sb, ib, ec) = call_names(single, call.id);
    let op_names: Vec<String> = call
        .body
        .iter()
        .map(|&(id, _)| format!("evalOp{id}"))
        .collect();
    let simp_body = if op_names.is_empty() {
        format!("{ib}, {sb}")
    } else {
        format!("{ib}, {sb}, {}", op_names.join(", "))
    };
    match plan {
        CallPlan::Simple(has_k, in_st, out_st) => {
            let b = if *has_k { " (k : Nat)" } else { "" };
            let _ = writeln!(
                s,
                "private theorem {ec}_step_proof{b} : {ec} {} = {} := by\n  simp [{ec}, {simp_body}]\n",
                fmt_aff(in_st),
                fmt_aff(out_st)
            );
        }
        CallPlan::HeaderCycle(period, in_st, out_st) => {
            let st_tv = fmt_list(out_st.0.iter().enumerate().map(|(i, v)| {
                if i == call.timer {
                    "tv".into()
                } else {
                    v.to_decimal_string()
                }
            }));
            let (p, in_e, out_e) = (*period, fmt_aff(in_st), fmt_aff(out_st));
            let tv_e = fmt_affine_coord(&in_st.0[call.timer], &in_st.1[call.timer]);
            let (lemmas, hiter) = if call.guard.is_some() {
                (
                    format!("private theorem {ib}_p (rem done tv : Nat) : {ib} (rem + {p}) done {st_tv} = {ib} rem (done + {p}) {st_tv} := by simp [{simp_body}, Nat.add_assoc]\nprivate theorem {ib}_cyc (n done tv : Nat) : {ib} (n * {p}) done {st_tv} = ({st_tv}, done + n * {p}) := by\n  induction n generalizing done with\n  | zero => simp [{ib}]\n  | succ m ih => rw [Nat.succ_mul, {ib}_p, ih]; congr 1; omega"),
                    format!("have hiter : {ib} ({tv_e}) 0 {in_e} = ({in_e}, {tv_e}) := by\n    have hmul : {tv_e} = (k + 1) * {p} := by omega\n    have hc := {ib}_cyc (k + 1) 0 ({tv_e}); rw [← hmul] at hc; simpa using hc"),
                )
            } else {
                (
                    format!("private theorem {ib}_p (rem tv : Nat) : {ib} (rem + {p}) {st_tv} = {ib} rem {st_tv} := by simp [{simp_body}]\nprivate theorem {ib}_cyc (n tv : Nat) : {ib} (n * {p}) {st_tv} = {st_tv} := by\n  induction n with\n  | zero => rfl\n  | succ m ih => rw [Nat.succ_mul, {ib}_p]; exact ih"),
                    format!("have hiter : {ib} ({tv_e}) {in_e} = {in_e} := by\n    have hmul : {tv_e} = (k + 1) * {p} := by omega\n    have hc := {ib}_cyc (k + 1) ({tv_e}); rw [← hmul] at hc; exact hc"),
                )
            };
            let _ = writeln!(s, "{lemmas}\nprivate theorem {ec}_step_proof (k : Nat) : {ec} {in_e} = {out_e} := by\n  simp only [{ec}]; split; case isFalse => omega\n  {hiter}\n  rw [hiter]; {CLOSE_LIST_EQ}\n");
        }
        CallPlan::BodySink(iters, trace, after_first, in_st, out_st) => {
            let (in_e, out_e) = (fmt_aff(in_st), fmt_aff(out_st));
            let after_e = fmt_list(after_first.iter().map(Nat::to_decimal_string));
            let _ = writeln!(s, "private theorem {sb}_collapse (k : Nat) : {sb} {in_e} = {after_e} := by\n  unfold {sb}");
            emit_op_trace(s, in_st, trace, "  ");
            let rem = iters - 1;
            let fsimp = if rem == 0 {
                ib.as_str()
            } else {
                simp_body.as_str()
            };
            let h1 = if call.guard.is_some() {
                format!("have h1 : {ib} {iters} 0 {in_e} = {ib} {rem} 1 {after_e} := by\n    simp only [{ib}]; split; case isFalse => omega\n    rw [{sb}_collapse k]")
            } else {
                format!("have h1 : {ib} {iters} {in_e} = {ib} {rem} {after_e} := by simp only [{ib}]; rw [{sb}_collapse k]")
            };
            let _ = writeln!(s, "\nprivate theorem {ec}_step_proof (k : Nat) : {ec} {in_e} = {out_e} := by\n  simp only [{ec}]; split; case isFalse => omega\n  {h1}\n  rw [h1]; simp [{fsimp}]\n");
        }
    }
}

pub(super) fn emit_call_infinite_ray_module(
    width: usize,
    compiled: &[CompiledItem],
    target: &[Nat],
    base: &[Nat],
    dir: &[Nat],
    plans: &[ItemPlan],
    theorem_name: &str,
) -> String {
    let single = matches!(compiled, [CompiledItem::Call(_)]);
    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "-- Blind Zero-Axiom Lean 4.37.0 Certificate: Hierarchical CALL Past InfiniteRay\n\
         -- Pure Lean 4 core (zero axiom, zero sorry, zero admit, zero Mathlib, zero native_decide).\n\
         namespace BlindHierPast\n\nset_option linter.unusedVariables false\n\n\
         def target : List Nat := {}\n\ndef witness (k : Nat) : List Nat := {}\n",
        fmt_list(target.iter().map(Nat::to_decimal_string)),
        fmt_aff(&(base.to_vec(), dir.to_vec()))
    );
    for item in compiled {
        match item {
            CompiledItem::Flat(ops) => ops
                .iter()
                .for_each(|&(i, op)| emit_eval_op(&mut s, width, i, &op)),
            CompiledItem::Call(call) => emit_call_defs(&mut s, width, call, single),
        }
    }
    let top_fn = if single {
        "evalCall"
    } else {
        let mut expr = "st".to_string();
        for item in compiled {
            match item {
                CompiledItem::Flat(ops) => ops
                    .iter()
                    .for_each(|&(id, _)| expr = format!("evalOp{id} ({expr})")),
                CompiledItem::Call(call) => expr = format!("evalCall{} ({expr})", call.id),
            }
        }
        let _ = writeln!(
            s,
            "def evalRegion (st : List Nat) : List Nat :=\n  {expr}\n"
        );
        "evalRegion"
    };
    for (item, plan) in compiled.iter().zip(plans) {
        if let (CompiledItem::Call(call), ItemPlan::Call(_, cp)) = (item, plan) {
            emit_call_lemmas(&mut s, call, cp, single);
        }
    }
    let _ = writeln!(
        s,
        "theorem {theorem_name} (k : Nat) : {top_fn} (witness k) = target := by"
    );
    if single {
        let _ = writeln!(s, "  exact evalCall_step_proof k\n");
    } else {
        let _ = writeln!(s, "  unfold evalRegion witness target");
        for plan in plans {
            match plan {
                ItemPlan::Flat(in_st, steps) => emit_op_trace(&mut s, in_st, steps, "  "),
                ItemPlan::Call(id, CallPlan::Simple(false, _, _)) => {
                    let _ = writeln!(s, "  rw [evalCall{id}_step_proof]");
                }
                ItemPlan::Call(id, _) => {
                    let _ = writeln!(s, "  rw [evalCall{id}_step_proof k]");
                }
            }
        }
        let _ = writeln!(s);
    }
    let nz_idx = dir
        .iter()
        .position(|dv| !dv.is_zero())
        .expect("nonzero ray dir");
    let _ = writeln!(
        s,
        "theorem {theorem_name}_injective (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by\n\
         \x20 have hcoord := congrArg (fun l => l.getD {nz_idx} 0) h\n\
         \x20 simp only [witness, List.getD_cons_zero, List.getD_cons_succ] at hcoord\n\
         \x20 omega\n\nend BlindHierPast"
    );
    s
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof
/// for a verified Hierarchical Axiom 18 certificate ([`HierBackwardBasinCert`]).
#[must_use]
pub fn emit_lean4_hier_backward_basin(
    region: &RegionIr,
    initial: &[Nat],
    cert: &HierBackwardBasinCert,
    theorem_name: &str,
) -> Option<String> {
    if !is_valid_lean_ident(theorem_name) || !verify_hier_backward_basin_cert(region, initial, cert)
    {
        return None;
    }
    match &cert.kind {
        HierBackwardBasinKind::StutteringFlatBasin { flat_cert, .. } => {
            let flat = flatten_l1_to_l0(region)?;
            let flat_init = flat.map_initial(initial)?;
            let flat_sv = *flat.orig_to_flat.get(cert.stop_var)?;
            let red = L1Reduction {
                regime: L1ReduceRegime::StutteringFlatten,
                flat_ops: flat.flat_ops.clone(),
                flat_width: flat.flat_width,
                orig_to_flat: flat.orig_to_flat.clone(),
                extra_vars: 2,
                phase_one_var: Some(flat.phase_one_var),
                phase_active_var: Some(flat.phase_active_var),
                pid_dec: flat.pid_dec.clone(),
            };
            let stutter_src = emit_lean4_l1_reduce(region, &red)?;
            let pcert = ProofCertificate {
                pid: flat.pid_dec.clone(),
                width: flat.flat_width,
                stop_var: flat_sv,
                initial: flat_init.iter().map(Nat::to_decimal_string).collect(),
                ops_count: flat.flat_ops.len(),
                axiom: ProofAxiom::BackwardBasinSaturation(flat_cert.clone()),
            };
            let flat_src =
                export_lean4_theorem(&flat.flat_ops, flat.flat_width, &flat_init, &pcert);
            let flat_ns = flat_src
                .replacen("namespace BlindCert", "namespace FlatBasin", 1)
                .replacen("end BlindCert", "end FlatBasin", 1);

            let fw = flat.flat_width;
            let n_ops = flat.flat_ops.len();
            let to_basin_fs = (0..fw)
                .map(|v| format!("f.f{v}"))
                .collect::<Vec<_>>()
                .join(", ");
            let orig_init_fs = initial
                .iter()
                .map(Nat::to_decimal_string)
                .collect::<Vec<_>>()
                .join(", ");

            let mut out = String::with_capacity(stutter_src.len() + flat_ns.len() + 2048);
            let _ = writeln!(
                out,
                "-- Blind Hierarchical Axiom 18 (StutteringFlatBasin): original L1 runRegion proof\n\
                 -- Pure Lean 4.37.0 core (zero axiom, zero sorry, zero Mathlib, zero native_decide).\n\
                 namespace Stutter\n\n{stutter_src}\n\nend Stutter\n\n{flat_ns}\n\
                 namespace BlindHierStutterBasin\n\n\
                 def toBasin (f : Stutter.FlatState) : FlatBasin.State :=\n  ⟨{to_basin_fs}⟩\n"
            );
            for i in 0..n_ops {
                let _ = writeln!(
                    out,
                    "theorem toBasin_op{i} (f : Stutter.FlatState) :\n\
                     \x20 toBasin (Stutter.evalL0Op{i} f) = FlatBasin.stepOp{i} (toBasin f) := by\n\
                     \x20 cases f; simp only [toBasin, Stutter.evalL0Op{i}, FlatBasin.stepOp{i}] <;> grind\n"
                );
            }
            let rws = (0..n_ops)
                .rev()
                .map(|i| format!("toBasin_op{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let step_tac = if rws.is_empty() {
                "rfl".into()
            } else {
                format!("unfold Stutter.stepL0 FlatBasin.stepPass; rw [{rws}]")
            };
            let _ = writeln!(
                out,
                "theorem toBasin_stepL0 (f : Stutter.FlatState) :\n\
                 \x20 toBasin (Stutter.stepL0 f) = FlatBasin.stepPass (toBasin f) := by\n\
                 \x20 {step_tac}\n\n\
                 theorem toBasin_iterL0 (m : Nat) (f : Stutter.FlatState) :\n\
                 \x20 toBasin (Stutter.iterL0 m f) = FlatBasin.runSteps m (toBasin f) := by\n\
                 \x20 induction m generalizing f with\n\
                 \x20 | zero => rfl\n\
                 \x20 | succ k ih =>\n\
                 \x20   unfold Stutter.iterL0 FlatBasin.runSteps\n\
                 \x20   rw [ih (Stutter.stepL0 f), toBasin_stepL0]\n\n\
                 def origInit : Stutter.State := ⟨{orig_init_fs}⟩\n\n\
                 theorem toBasin_lift_init : toBasin (Stutter.lift origInit) = FlatBasin.initState := rfl\n\n\
                 theorem {theorem_name} (t : Nat) : (Stutter.runRegion t origInit).v{} > 0 := by\n\
                 \x20 have h1 := FlatBasin.never_zero (Stutter.totalL0Steps t origInit)\n\
                 \x20 rw [← toBasin_lift_init, ← toBasin_iterL0, Stutter.iterL0_runRegion] at h1\n\
                 \x20 simpa only [toBasin, Stutter.lift, Stutter.liftWithPhase] using h1\n",
                cert.stop_var
            );
            if theorem_name != "never_zero" {
                let _ = writeln!(
                    out,
                    "theorem never_zero (t : Nat) : (Stutter.runRegion t origInit).v{} > 0 :=\n\
                     \x20 {theorem_name} t\n",
                    cert.stop_var
                );
            }
            let _ = writeln!(out, "end BlindHierStutterBasin");
            Some(out)
        }
        HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
            let compiled = compile_depth1_region(region)?;
            emit_direct_hier_basin_lean4(
                region.width,
                cert.stop_var,
                initial,
                &compiled,
                basin_cert,
                theorem_name,
            )
        }
    }
}
