use core::fmt::Write as _;

use blind_bigint::Nat;
use blind_ir::past::{cone_subsumes, PastCone};

use super::{
    and_omega, emit_block_closed_lemmas, emit_disj_cases, emit_state_op_def, fmt_state_update,
    format_cone_clauses, spec_to_past_cone, wrap_disj, CompiledItem,
};
use crate::l0::past_basin::BackwardBasinCert;

pub(crate) fn emit_direct_hier_basin_lean4(
    width: usize,
    sv: usize,
    initial: &[Nat],
    compiled: &[CompiledItem],
    basin_cert: &BackwardBasinCert,
    theorem_name: &str,
) -> Option<String> {
    let basin_cones: Vec<PastCone> = basin_cert
        .cones
        .iter()
        .map(|spec| spec_to_past_cone(spec, width))
        .collect::<Option<Vec<_>>>()?;
    let n_cones = basin_cones.len();
    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "-- Blind v2.3.0 Zero-Axiom Lean 4.36.0 Certificate: Hierarchical Axiom 18 (DirectCallPreservingBasin)\n\
         -- Pure Lean 4 core (zero axiom, zero sorry, zero admit, zero Mathlib, zero native_decide).\n\
         namespace BlindHierBasin\n\nset_option linter.unusedVariables false\n\nstructure State where"
    );
    for v in 0..width {
        let _ = writeln!(s, "  x{v} : Nat");
    }
    let init_fields = (0..width)
        .map(|v| format!("x{v} := {}", initial[v].to_decimal_string()))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(s, "\ndef initState : State := {{ {init_fields} }}\n");

    let mut item_fns: Vec<String> = Vec::with_capacity(compiled.len());
    for (idx, item) in compiled.iter().enumerate() {
        match item {
            CompiledItem::Flat(ops) => {
                for &(op_id, op) in ops {
                    emit_state_op_def(&mut s, width, op_id, &op);
                }
                let e = ops.iter().fold("st".to_string(), |acc, &(id, _)| {
                    format!("stepOp{id} ({acc})")
                });
                let fname = format!("stepFlat{idx}");
                let _ = writeln!(s, "def {fname} (st : State) : State :=\n  {e}\n");
                item_fns.push(fname);
            }
            CompiledItem::Call(call) => {
                for &(op_id, op) in &call.body {
                    emit_state_op_def(&mut s, width, op_id, &op);
                }
                let (cid, t) = (call.id, call.timer);
                let be = call.body.iter().fold("st".to_string(), |acc, &(id, _)| {
                    format!("stepOp{id} ({acc})")
                });
                let _ = writeln!(s, "def stepBody{cid} (st : State) : State :=\n  {be}\n");
                let upd = |base: &str, dn: &str| {
                    let mut u = vec![(t, format!("{base}.x{t} - {dn}"))];
                    if let Some(c) = call.counter {
                        u.push((c, format!("{base}.x{c} + {dn}")));
                    }
                    fmt_state_update(base, &u)
                };
                if let Some(g) = call.guard {
                    let _ = writeln!(
                        s,
                        "def iterBody{cid} : Nat → Nat → State → State × Nat\n  | 0, done, st => (st, done)\n  | n + 1, done, st => if st.x{g} > 0 then iterBody{cid} n (done + 1) (stepBody{cid} st) else (st, done)\n\ndef stepCall{cid} (st : State) : State :=\n  if st.x{t} > 0 ∧ st.x{g} > 0 then\n    let res := iterBody{cid} st.x{t} 0 st\n    {}\n  else st\n",
                        upd("res.1", "res.2")
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "def iterBody{cid} : Nat → State → State\n  | 0, st => st\n  | n + 1, st => iterBody{cid} n (stepBody{cid} st)\n\ndef stepCall{cid} (st : State) : State :=\n  if st.x{t} > 0 then\n    let res := iterBody{cid} st.x{t} st\n    {}\n  else st\n",
                        upd("res", &format!("st.x{t}"))
                    );
                }
                item_fns.push(format!("stepCall{cid}"));
            }
        }
    }

    let reg_e = item_fns
        .iter()
        .fold("st".to_string(), |acc, f| format!("{f} ({acc})"));
    let _ = writeln!(s, "def stepRegion (st : State) : State :=\n  {reg_e}\n\ndef runRegion : Nat → State → State\n  | 0, st => st\n  | n + 1, st => runRegion n (stepRegion st)\n");

    let mut cone_lens = Vec::with_capacity(n_cones);
    for (q, spec) in basin_cert.cones.iter().enumerate() {
        let cl = format_cone_clauses("st", width, spec);
        cone_lens.push(cl.len());
        let _ = writeln!(
            s,
            "def basinCone{q} (st : State) : Prop :=\n  {}\n",
            cl.join(" ∧ ")
        );
    }
    let disj = (0..n_cones)
        .map(|q| format!("basinCone{q} st"))
        .collect::<Vec<_>>()
        .join(" ∨ ");
    let _ = writeln!(s, "def inBasin (st : State) : Prop :=\n  {disj}\n");
    let _ = writeln!(s, "theorem init_not_in_basin : ¬ inBasin initState := by\n  intro h\n  simp only [inBasin] at h");
    emit_disj_cases(&mut s, "h", n_cones, |q, hv| {
        format!("simp only [basinCone{q}, initState] at {hv}; omega")
    });

    let cone_names = (0..n_cones)
        .map(|q| format!("basinCone{q}"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut item_closed: Vec<String> = Vec::with_capacity(compiled.len());
    for (idx, item) in compiled.iter().enumerate() {
        match item {
            CompiledItem::Flat(ops) => {
                let tag = format!("flat{idx}");
                emit_block_closed_lemmas(
                    &mut s,
                    &tag,
                    &format!("stepFlat{idx}"),
                    ops,
                    width,
                    &basin_cones,
                    &cone_lens,
                );
                item_closed.push(format!("{tag}_closed"));
            }
            CompiledItem::Call(call) => {
                let (cid, tag) = (call.id, format!("body{}", call.id));
                emit_block_closed_lemmas(
                    &mut s,
                    &tag,
                    &format!("stepBody{cid}"),
                    &call.body,
                    width,
                    &basin_cones,
                    &cone_lens,
                );
                if call.guard.is_some() {
                    let _ = writeln!(
                        s,
                        "theorem iterBody{cid}_closed (n done : Nat) (st : State) (h : ¬ inBasin st) : ¬ inBasin (iterBody{cid} n done st).1 := by\n  induction n generalizing done st with\n  | zero => exact h\n  | succ m ih =>\n    unfold iterBody{cid}; split\n    · exact ih (done + 1) (stepBody{cid} st) ({tag}_closed st h)\n    · exact h\n\ntheorem stepCall{cid}_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepCall{cid} st) := by\n  unfold stepCall{cid}; split\n  · have hb := iterBody{cid}_closed st.x{} 0 st h\n    intro hpost; apply hb; simpa only [inBasin, {cone_names}] using hpost\n  · exact h\n",
                        call.timer
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "theorem iterBody{cid}_closed (n : Nat) (st : State) (h : ¬ inBasin st) : ¬ inBasin (iterBody{cid} n st) := by\n  induction n generalizing st with\n  | zero => exact h\n  | succ m ih => exact ih (stepBody{cid} st) ({tag}_closed st h)\n\ntheorem stepCall{cid}_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepCall{cid} st) := by\n  unfold stepCall{cid}; split\n  · have hb := iterBody{cid}_closed st.x{} st h\n    intro hpost; apply hb; simpa only [inBasin, {cone_names}] using hpost\n  · exact h\n",
                        call.timer
                    );
                }
                item_closed.push(format!("stepCall{cid}_closed"));
            }
        }
    }

    let _ = writeln!(s, "theorem stepRegion_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepRegion st) := by\n  unfold stepRegion");
    let (mut expr, mut hname) = ("st".to_string(), "h".to_string());
    for (idx, (fname, cname)) in item_fns.iter().zip(&item_closed).enumerate() {
        let next_h = format!("hi{idx}");
        let _ = writeln!(s, "  have {next_h} := {cname} ({expr}) {hname}");
        expr = format!("{fname} ({expr})");
        hname = next_h;
    }
    let _ = writeln!(s, "  exact {hname}\n");

    let root = PastCone::with_zero_var(width, sv);
    let r_idx = basin_cones.iter().position(|c| cone_subsumes(c, &root))?;
    let root_prf = format!(
        "by simp only [basinCone{r_idx}]; {}",
        and_omega(cone_lens[r_idx])
    );
    let _ = writeln!(
        s,
        "theorem not_in_basin_runRegion (t : Nat) (st : State) (h : ¬ inBasin st) : ¬ inBasin (runRegion t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepRegion st) (stepRegion_closed st h)\n\ntheorem not_in_basin_implies_pos (st : State) (h : ¬ inBasin st) : st.x{sv} > 0 := by\n  by_cases hz : st.x{sv} = 0\n  · exfalso; apply h; unfold inBasin; exact {}\n  · omega\n\ntheorem {theorem_name} (t : Nat) : (runRegion t initState).x{sv} > 0 :=\n  not_in_basin_implies_pos _ (not_in_basin_runRegion t initState init_not_in_basin)\n\nend BlindHierBasin",
        wrap_disj(&root_prf, r_idx, n_cones)
    );
    Some(s)
}
