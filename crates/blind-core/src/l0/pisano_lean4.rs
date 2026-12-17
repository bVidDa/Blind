//! Standalone Lean 4.37.0 / 4.37.0 (zero-`axiom`, zero-`sorry`, zero-`native_decide`,
//! zero-Mathlib) and pure-`LIA` SMT-LIB2 formal proof exporters for Axiom 19 (`PisanoDoublingCert`).

use blind_bigint::Nat;
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::periodic_stride::{DeltaBranch, StrideOpChoice};
use crate::l0::pisano_never::{bounce_aux_deltas, PisanoDoublingCert, PisanoRegTemplate};
use crate::lean4_export::common::{
    and_omega_strict, and_tac, dedup_guards, emit_init_state, emit_prefix_pos_full,
    emit_runsteps_lemmas, emit_state_eq_of_fields, emit_state_struct, emit_step_op_def,
    emit_step_pass_and_run_steps, op_branch_eq_prop_all, wrap_disj, OpBranch,
};
use crate::smt2_export::common::{emit_step_chain, emit_transition_system, fmt_and};

fn fmt_tmpl(t: &PisanoRegTemplate, j_var: &str, rem_var: &str) -> String {
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    if let Some(a) = t.aux {
        pos.push(format!("a{a}"));
    }
    let vars = [None, Some("r"), Some("rp"), Some(j_var), Some(rem_var)];
    for (&coeff, var) in t.k.iter().zip(vars) {
        if coeff == 0 {
            continue;
        }
        let term = match (var, coeff.unsigned_abs()) {
            (None, k) => k.to_string(),
            (Some(v), 1) => v.to_string(),
            (Some(v), k) => format!("{k} * {v}"),
        };
        if coeff > 0 {
            pos.push(term);
        } else {
            neg.push(term);
        }
    }
    let mut out = if pos.is_empty() {
        "0".into()
    } else {
        pos.join(" + ")
    };
    for nt in neg {
        let _ = write!(out, " - {nt}");
    }
    out
}

fn fmt_lin_rr(a_r: u64, a_rp: u64, a_c: u64, pfx: Option<String>) -> String {
    let mut parts: Vec<String> = pfx.into_iter().collect();
    for (c, v) in [(a_r, Some("r")), (a_rp, Some("rp")), (a_c, None)] {
        match (v, c) {
            (_, 0) => {}
            (None, k) => parts.push(k.to_string()),
            (Some(n), 1) => parts.push(n.into()),
            (Some(n), k) => parts.push(format!("{k} * {n}")),
        }
    }
    if parts.is_empty() {
        "0".into()
    } else {
        parts.join(" + ")
    }
}

fn emit_splits(
    s: &mut String,
    h: &str,
    rem: usize,
    zero_at: Option<usize>,
    ind: usize,
    leaf: &str,
) {
    let pad = " ".repeat(ind);
    if rem == 0 {
        let _ = writeln!(s, "{pad}{leaf}");
        return;
    }
    let _ = writeln!(s, "{pad}split at {h}");
    if zero_at == Some(0) {
        let _ = writeln!(s, "{pad}· omega\n{pad}· {leaf}");
    } else {
        let _ = writeln!(s, "{pad}·");
        emit_splits(s, h, rem - 1, zero_at.map(|z| z - 1), ind + 2, leaf);
        let _ = writeln!(
            s,
            "{pad}· {}",
            if zero_at.is_some() { leaf } else { "omega" }
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_pass_proof(
    s: &mut String,
    ops: &[CompactOp],
    w: usize,
    choices: &[StrideOpChoice],
    src: &str,
    src_def: &str,
    src_f: &[String],
    dst_def: &str,
    extra: Option<&str>,
) {
    let (rfl_t, om_t) = (and_tac(w, "rfl", "rfl"), and_omega_strict(w));
    let s0_eqs: Vec<String> = src_f
        .iter()
        .enumerate()
        .map(|(v, e)| format!("s0.x{v} = {e}"))
        .collect();
    let _ = writeln!(
        s,
        "  unfold stepPass\n  generalize hs0 : {src} = s0\n  have hs0_eq : {} := by\n    rw [← hs0]; dsimp only [{src_def}]; {rfl_t}\n  clear hs0",
        s0_eqs.join(" ∧ ")
    );
    for i in 0..ops.len() {
        let _ = writeln!(s, "  generalize h{i} : stepOp{i} s{i} = s{}", i + 1);
    }
    for (i, (op, &ch)) in ops.iter().zip(choices).enumerate() {
        let (p, nx, h, g) = (
            format!("s{i}"),
            format!("s{}", i + 1),
            format!("h{i}"),
            dedup_guards(op),
        );
        let rfl_l = format!("rw [← {h}]; (try dsimp only); {rfl_t}");
        let om_l = format!("rw [← {h}]; (try dsimp only); {om_t}");
        let pad = " ".repeat(4 + 2 * g.len());
        let (br, zero_at, leaf) = match ch {
            StrideOpChoice::GuardZero { guard_idx } => {
                let zp = g
                    .iter()
                    .position(|&gv| gv == op.guard_slice()[guard_idx] as usize)
                    .unwrap_or(0);
                (OpBranch::Unchanged, Some(zp), rfl_l)
            }
            StrideOpChoice::FireLinear => (OpBranch::FireOne(op.sources[0] as usize), None, rfl_l),
            StrideOpChoice::FireDelta(db) => {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let (sm, bg, b1, b2) = if db == DeltaBranch::LeftLeRight {
                    (a, b, rfl_l.as_str(), "omega")
                } else {
                    (b, a, om_l.as_str(), rfl_l.as_str())
                };
                (
                    OpBranch::FireDelta(sm, bg),
                    None,
                    format!("split at {h}\n{pad}· {b1}\n{pad}· {b2}"),
                )
            }
        };
        let eqs = op_branch_eq_prop_all(op, w, &p, &nx, br);
        let _ = writeln!(
            s,
            "  have h{i}_eq : {eqs} := by\n    unfold stepOp{i} at {h}"
        );
        emit_splits(s, &h, g.len(), zero_at, 4, &leaf);
    }
    if let Some(ex) = extra {
        let _ = writeln!(s, "{ex}");
    }
    let eq_args = vec![format!("(by dsimp only [{dst_def}]; try omega)"); w].join(" ");
    let _ = writeln!(s, "  exact State.eq_of_fields {eq_args}\n");
}

/// Emit the proof body (matching `lean4_export/mod.rs`) for `PisanoDoublingCert`.
#[must_use]
pub fn emit_lean4_pisano_doubling_body(
    ops: &[CompactOp],
    w: usize,
    _initial: &[Nat],
    sv: usize,
    cert: &PisanoDoublingCert,
) -> String {
    let mut s = String::with_capacity(6144);
    let (m, na) = (cert.modulus, cert.aux_vars.len());
    let ad = bounce_aux_deltas(ops, cert).expect("verified PisanoDoublingCert");
    let an: Vec<String> = (0..na).map(|a| format!("a{a}")).collect();
    let adecl = if na == 0 {
        String::new()
    } else {
        format!(" ({} : Nat)", an.join(" "))
    };
    let aargs = if na == 0 {
        String::new()
    } else {
        format!(" {}", an.join(" "))
    };
    let (mut ah, mut ahn, mut aarr, mut aih) =
        (Vec::new(), Vec::new(), String::new(), String::new());
    for (a, &pos) in cert.aux_min_pos.iter().enumerate() {
        if pos {
            ah.push(format!("(_ha{a} : a{a} ≥ 1)"));
            ahn.push(format!("_ha{a}"));
            let _ = write!(aarr, "a{a} ≥ 1 → ");
            aih.push_str(" (by omega)");
        }
    }
    let ahdecl = if ah.is_empty() {
        String::new()
    } else {
        format!(" {}", ah.join(" "))
    };
    let ahargs = if ahn.is_empty() {
        String::new()
    } else {
        format!(" {}", ahn.join(" "))
    };
    let mut anext = String::new();
    for (a, dt) in ad.iter().enumerate() {
        let ds = fmt_tmpl(dt, "q1", "0");
        let _ = if ds == "0" {
            write!(anext, " a{a}")
        } else {
            write!(anext, " (a{a} + ({ds}))")
        };
    }

    emit_state_eq_of_fields(&mut s, w);
    if cert.prefix_steps > 0 {
        let _ = writeln!(s, "def pisanoPrefix : Nat := {}\n", cert.prefix_steps);
        emit_prefix_pos_full(&mut s, sv, "pisanoPrefix");
    }
    let ef: Vec<String> = cert
        .entry_template
        .iter()
        .enumerate()
        .map(|(v, t)| format!("x{v} := {}", fmt_tmpl(t, "q1", "0")))
        .collect();
    let df: Vec<String> = cert
        .drain_template
        .iter()
        .enumerate()
        .map(|(v, t)| format!("x{v} := {}", fmt_tmpl(t, "j", "rem")))
        .collect();
    let _ = writeln!(
        s,
        "def entryState (r q1 rp : Nat){adecl} : State :=\n  {{ {} }}\n",
        ef.join(", ")
    );
    let _ = writeln!(
        s,
        "def drainState (r rp j rem : Nat){adecl} : State :=\n  {{ {} }}\n",
        df.join(", ")
    );

    let orb_c: Vec<String> = cert
        .orbit
        .iter()
        .map(|&(r, rp)| format!("(r = {r} ∧ rp = {rp})"))
        .collect();
    let rpat = vec!["⟨rfl, rfl⟩"; cert.orbit.len()].join(" | ");
    let nri = fmt_lin_rr(cert.next_x_r, cert.next_x_rp, cert.next_x_c, None);
    let qm = cert.next_x_q * m;
    let nx = fmt_lin_rr(
        cert.next_x_r,
        cert.next_x_rp,
        cert.next_x_c,
        Some(format!("{qm} * q1 + {qm}")),
    );
    let _ = writeln!(
        s,
        "def InOrbit (r rp : Nat) : Prop :=\n  {}\n\n\
         theorem orbit_bounds (r rp : Nat) (h : InOrbit r rp) : 1 ≤ r ∧ r < {m} ∧ 1 ≤ rp ∧ rp < {m} := by\n  \
           unfold InOrbit at h\n  rcases h with {rpat}\n  all_goals omega\n\n\
         theorem orbit_step (r rp : Nat) (h : InOrbit r rp) : InOrbit rp (({nri}) % {m}) := by\n  \
           unfold InOrbit at h ⊢\n  rcases h with {rpat}",
        orb_c.join(" ∨ ")
    );
    for &(r, rp) in &cert.orbit {
        let nr = ((u128::from(cert.next_x_r) * u128::from(r)
            + u128::from(cert.next_x_rp) * u128::from(rp)
            + u128::from(cert.next_x_c))
            % u128::from(m)) as u64;
        let idx = cert
            .orbit
            .iter()
            .position(|&p| p == (rp, nr))
            .expect("verified closed orbit");
        let _ = writeln!(
            s,
            "  · exact {}",
            wrap_disj("⟨rfl, rfl⟩", idx, cert.orbit.len())
        );
    }
    let (r0, rp0) = cert.orbit[0];
    let ia = if cert.init_aux.is_empty() {
        String::new()
    } else {
        format!(" {}", cert.init_aux.join(" "))
    };
    let bl = if cert.prefix_steps == 0 {
        "initState"
    } else {
        "runSteps pisanoPrefix initState"
    };
    let _ = writeln!(
        s,
        "\ntheorem pisano_base : {bl} = entryState {r0} {} {rp0}{ia} := by\n  decide\n",
        cert.init_q1
    );

    let bh = format!("(_hr1 : 1 ≤ r) (_hrM : r < {m}) (_hrp1 : 1 ≤ rp) (_hrpM : rp < {m})");
    if cert.lead_len == 0 {
        let eq = vec!["(by dsimp only [entryState, drainState]; try omega)"; w].join(" ");
        let _ = writeln!(s, "theorem entry_eq_drain (r q1 rp : Nat){adecl} :\n    entryState r q1 rp{aargs} = drainState r rp 0 (q1 + 1){aargs} := by\n  exact State.eq_of_fields {eq}\n");
    } else {
        let sf: Vec<String> = cert
            .entry_template
            .iter()
            .map(|t| fmt_tmpl(t, "q1", "0"))
            .collect();
        let _ = writeln!(s, "theorem lead_step (r q1 rp : Nat){adecl} {bh}{ahdecl} :\n    stepPass (entryState r q1 rp{aargs}) = drainState r rp 0 q1{aargs} := by");
        emit_pass_proof(
            &mut s,
            ops,
            w,
            &cert.lead_choices[0],
            &format!("entryState r q1 rp{aargs}"),
            "entryState",
            &sf,
            "drainState",
            None,
        );
    }

    let dsf: Vec<String> = cert
        .drain_template
        .iter()
        .map(|t| fmt_tmpl(t, "j", "(rem + 1)"))
        .collect();
    let _ = writeln!(s, "theorem drain_step (r rp j rem : Nat){adecl} {bh}{ahdecl} :\n    stepPass (drainState r rp j (rem + 1){aargs}) = drainState r rp (j + 1) rem{aargs} := by");
    emit_pass_proof(
        &mut s,
        ops,
        w,
        &cert.drain_choices,
        &format!("drainState r rp j (rem + 1){aargs}"),
        "drainState",
        &dsf,
        "drainState",
        None,
    );
    let _ = writeln!(
        s,
        "theorem drain_partial (k j rem r rp : Nat){adecl} (hk : k ≤ rem) {bh}{ahdecl} :\n    \
           runSteps k (drainState r rp j rem{aargs}) = drainState r rp (j + k) (rem - k){aargs} := by\n  \
           induction k generalizing j rem with\n  | zero => simp only [runSteps, Nat.add_zero, Nat.sub_zero]\n  \
           | succ d ih =>\n    cases rem with\n    | zero => omega\n    | succ rem' =>\n      \
             simp only [runSteps]\n      rw [drain_step r rp j rem'{aargs} _hr1 _hrM _hrp1 _hrpM{ahargs}, ih (j + 1) rem' (by omega)]\n      \
             have hj : j + 1 + d = j + (d + 1) := by omega\n      have hrem : rem' - d = rem' + 1 - (d + 1) := by omega\n      rw [hj, hrem]\n"
    );

    let je = if cert.lead_len == 0 { "(q1 + 1)" } else { "q1" };
    let bsf: Vec<String> = cert
        .drain_template
        .iter()
        .map(|t| fmt_tmpl(t, je, "0"))
        .collect();
    let _ = writeln!(s, "theorem bounce_step (r q1 rp : Nat){adecl} {bh}{ahdecl} :\n    stepPass (drainState r rp {je} 0{aargs}) = entryState rp (({nx}) / {m} - 1) (({nri}) % {m}){anext} := by");
    let exd = format!(
        "  have hdiv : {m} * (({nx}) / {m}) + ({nx}) % {m} = {nx} := Nat.div_add_mod ({nx}) {m}\n  \
         have hmod : ({nx}) % {m} = ({nri}) % {m} := by omega\n  have hqpos : ({nx}) / {m} ≥ 1 := by omega"
    );
    emit_pass_proof(
        &mut s,
        ops,
        w,
        &cert.bounce_choices,
        &format!("drainState r rp {je} 0{aargs}"),
        "drainState",
        &bsf,
        "entryState",
        Some(&exd),
    );

    let af = aargs.clone();
    let _ = writeln!(
        s,
        "theorem epoch_pos (bound : Nat) :\n    \
           ∀ (t r q1 rp{af} : Nat), t ≤ bound → InOrbit r rp → {aarr}(runSteps t (entryState r q1 rp{aargs})).x{sv} > 0 := by\n  \
           induction bound with\n  | zero =>\n    \
             intro t r q1 rp{aargs} ht horb{ahargs}\n    have ht0 : t = 0 := by omega\n    subst ht0\n    \
             have ⟨_hr1, _hrM, _hrp1, _hrpM⟩ := orbit_bounds r rp horb\n    simp only [runSteps, entryState]; omega\n  \
           | succ b ih =>\n    intro t r q1 rp{aargs} ht horb{ahargs}\n    have ⟨_hr1, _hrM, _hrp1, _hrpM⟩ := orbit_bounds r rp horb"
    );
    if cert.lead_len == 0 {
        let _ = writeln!(
            s,
            "    by_cases hle : t ≤ q1 + 1\n    \
               · rw [entry_eq_drain, drain_partial t 0 (q1 + 1) r rp{aargs} hle _hr1 _hrM _hrp1 _hrpM{ahargs}]\n      dsimp only [drainState]; omega\n    \
               · have hsp : t = (q1 + 1) + 1 + (t - (q1 + 2)) := by omega\n      \
                 rw [hsp, runSteps_add, runSteps_add, entry_eq_drain, drain_partial (q1 + 1) 0 (q1 + 1) r rp{aargs} (Nat.le_refl _) _hr1 _hrM _hrp1 _hrpM{ahargs}]\n      \
                 have h0 : 0 + (q1 + 1) = q1 + 1 := by omega\n      have h1 : q1 + 1 - (q1 + 1) = 0 := by omega\n      \
                 rw [h0, h1]; simp only [runSteps]; rw [bounce_step r q1 rp{aargs} _hr1 _hrM _hrp1 _hrpM{ahargs}]\n      \
                 exact ih (t - (q1 + 2)) rp (({nx}) / {m} - 1) (({nri}) % {m}){anext} (by omega) (orbit_step r rp horb){aih}\n"
        );
    } else {
        let _ = writeln!(
            s,
            "    by_cases h0t : t = 0\n    · subst h0t; simp only [runSteps, entryState]; omega\n    \
               · by_cases hle : t ≤ q1 + 1\n      \
                 · have hsp : t = 1 + (t - 1) := by omega\n        rw [hsp, runSteps_add]\n        \
                   have hlead : runSteps 1 (entryState r q1 rp{aargs}) = drainState r rp 0 q1{aargs} := by\n          \
                     simp only [runSteps]; exact lead_step r q1 rp{aargs} _hr1 _hrM _hrp1 _hrpM{ahargs}\n        \
                   rw [hlead, drain_partial (t - 1) 0 q1 r rp{aargs} (by omega) _hr1 _hrM _hrp1 _hrpM{ahargs}]\n        dsimp only [drainState]; omega\n      \
                 · have hsp : t = 1 + q1 + 1 + (t - (q1 + 2)) := by omega\n        rw [hsp, runSteps_add, runSteps_add, runSteps_add]\n        \
                   have hlead : runSteps 1 (entryState r q1 rp{aargs}) = drainState r rp 0 q1{aargs} := by\n          \
                     simp only [runSteps]; exact lead_step r q1 rp{aargs} _hr1 _hrM _hrp1 _hrpM{ahargs}\n        \
                   rw [hlead, drain_partial q1 0 q1 r rp{aargs} (Nat.le_refl _) _hr1 _hrM _hrp1 _hrpM{ahargs}]\n        \
                   have hz0 : 0 + q1 = q1 := by omega\n        have hz1 : q1 - q1 = 0 := by omega\n        \
                   rw [hz0, hz1]; simp only [runSteps]; rw [bounce_step r q1 rp{aargs} _hr1 _hrM _hrp1 _hrpM{ahargs}]\n        \
                   exact ih (t - (q1 + 2)) rp (({nx}) / {m} - 1) (({nri}) % {m}){anext} (by omega) (orbit_step r rp horb){aih}\n"
        );
    }

    let iop = wrap_disj("⟨rfl, rfl⟩", 0, cert.orbit.len());
    let _ = writeln!(
        s,
        "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by"
    );
    if cert.prefix_steps == 0 {
        let _ = writeln!(s, "  rw [pisano_base]\n  exact epoch_pos t t {r0} {} {rp0}{ia} (Nat.le_refl t) ({iop}){aih}", cert.init_q1);
    } else {
        let _ = writeln!(s, "  by_cases h : t < pisanoPrefix\n  · exact prefix_pos t h\n  · have ht : t = pisanoPrefix + (t - pisanoPrefix) := by omega\n    rw [ht, runSteps_add, pisano_base]\n    exact epoch_pos (t - pisanoPrefix) (t - pisanoPrefix) {r0} {} {rp0}{ia} (Nat.le_refl _) ({iop}){aih}", cert.init_q1);
    }
    s
}

/// Emit a complete standalone Lean 4.37.0 / 4.37.0 proof module for `PisanoDoublingCert`.
#[must_use]
pub fn emit_lean4_pisano_doubling(
    ops: &[CompactOp],
    w: usize,
    initial: &[Nat],
    sv: usize,
    cert: &PisanoDoublingCert,
) -> String {
    let mut s = String::with_capacity(8192);
    let _ = writeln!(s, "-- Standalone Blind Axiom 19 (PisanoDoublingOrbit) Lean 4 Proof Certificate\nnamespace BlindCert\n");
    emit_state_struct(&mut s, w);
    emit_init_state(&mut s, w, initial);
    for (i, op) in ops.iter().enumerate() {
        emit_step_op_def(&mut s, &format!("stepOp{i}"), w, op);
        let _ = writeln!(s);
    }
    let pe = (0..ops.len()).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    emit_step_pass_and_run_steps(&mut s, &pe);
    emit_runsteps_lemmas(&mut s);
    s.push_str(&emit_lean4_pisano_doubling_body(ops, w, initial, sv, cert));
    let _ = writeln!(s, "\nend BlindCert");
    s
}

/// Emit a pure-`LIA` SMT-LIB2 verification script for `PisanoDoublingCert`.
#[must_use]
pub fn emit_smt2_pisano_doubling_module(
    ops: &[CompactOp],
    w: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    cert: &PisanoDoublingCert,
) -> String {
    let mut s = String::with_capacity(2048);
    let _ = writeln!(s, "; PID: {} | width: {w} | stop_var: {sv} | axiom: PisanoDoubling(M={}, orbit={})\n(set-logic LIA)\n", pid.unwrap_or("unknown"), cert.modulus, cert.orbit.len());
    emit_transition_system(&mut s, ops, w);
    let _ = writeln!(s, "; VC1 (Prefix positivity)\n(push 1)");
    if cert.prefix_steps == 0 {
        let _ = writeln!(
            s,
            "(assert (not (> {} 0)))",
            initial[sv].to_decimal_string()
        );
    } else {
        let ie: Vec<String> = (0..w)
            .map(|v| {
                format!(
                    "(= p0_{v} {})",
                    initial
                        .get(v)
                        .map_or_else(|| "0".into(), Nat::to_decimal_string)
                )
            })
            .collect();
        emit_step_chain(&mut s, w, "p", cert.prefix_steps, &ie);
        let ck: Vec<String> = (0..=cert.prefix_steps)
            .map(|t| format!("(> p{t}_{sv} 0)"))
            .collect();
        let _ = writeln!(s, "(assert (not {}))", fmt_and(&ck));
    }
    let _ = writeln!(s, "(check-sat)\n(pop 1)");
    s
}
