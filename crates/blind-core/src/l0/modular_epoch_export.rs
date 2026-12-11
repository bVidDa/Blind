//! Formal proof exporters for Axiom 15 (`ModularEpochReturn`):
//! 1. `emit_lean4_modular_epoch_body`: zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core
//!    proof matching `lean4_export/mod.rs` with zero `Nat` underflow subtraction.
//! 2. `emit_smt2_modular_epoch_module`: pure `(set-logic LIA)` SMT-LIB2 module verifying
//!    prefix, per-mode sweep step & positivity, and per-mode bounce transition & safety.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::modular_epoch::{
    parse_canonical_nat, parse_mode, trace_bounce_boundaries, ModularEpochCert, ParsedMode,
};
use crate::l0::periodic_stride::{DeltaBranch, StrideOpChoice};

const EXPORT_BIT_CAP: u64 = 65_536;

#[derive(Clone, Copy)]
enum OpBranch {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
}

fn s_u64(v: u64) -> SignedInt {
    SignedInt::from_i128(i128::from(v))
}
fn nat_dec(v: &SignedInt) -> String {
    v.to_nat().unwrap_or(Nat::ZERO).to_decimal_string()
}
fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::new();
    for &g in op.guard_slice() {
        if !out.contains(&(g as usize)) {
            out.push(g as usize);
        }
    }
    out
}
fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() {
        if (t as usize) < width {
            m[t as usize] += 1;
        }
    }
    m
}
fn and_tac(n: usize, single: &str, elem: &str) -> String {
    match n {
        0 => "trivial".into(),
        1 => single.into(),
        k => format!("exact ⟨{}⟩", vec![elem; k].join(", ")),
    }
}
fn fmt_nat_affine1(var: &str, u: &SignedInt, c: &SignedInt) -> String {
    let (us, cs) = (nat_dec(u), nat_dec(c));
    match (u.is_zero(), c.is_zero()) {
        (true, _) => cs,
        (false, true) => {
            if us == "1" {
                var.into()
            } else {
                format!("{us} * {var}")
            }
        }
        (false, false) => {
            if us == "1" {
                format!("{cs} + {var}")
            } else {
                format!("{cs} + {us} * {var}")
            }
        }
    }
}
fn fmt_nat_sum(parts: &[String]) -> String {
    let nz: Vec<&str> = parts
        .iter()
        .map(String::as_str)
        .filter(|&p| p != "0")
        .collect();
    if nz.is_empty() {
        "0".into()
    } else {
        nz.join(" + ")
    }
}
fn fmt_nat_term(var: &str, c: &SignedInt) -> String {
    if c.is_zero() {
        "0".into()
    } else {
        let cs = nat_dec(c);
        if cs == "1" {
            var.into()
        } else {
            format!("{cs} * {var}")
        }
    }
}

fn op_branch_eq_prop(op: &CompactOp, width: usize, prev: &str, next: &str, br: OpBranch) -> String {
    let mults = target_mults(op, width);
    let sc = |v: usize, m: usize| match m {
        0 => "0".into(),
        1 => format!("{prev}.x{v}"),
        k => format!("{k} * {prev}.x{v}"),
    };
    let add = |d: usize, s: usize, m: usize| match m {
        0 => format!("{prev}.x{d}"),
        1 => format!("{prev}.x{d} + {prev}.x{s}"),
        k => format!("{prev}.x{d} + {k} * {prev}.x{s}"),
    };
    let mut up = Vec::new();
    match br {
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
                    up.push((v, format!("{prev}.x{bg} - {prev}.x{sm}")));
                } else if v == bg && m >= 2 {
                    up.push((v, add(bg, sm, m - 1)));
                } else if v != sm && v != bg && m > 0 {
                    up.push((v, add(v, sm, m)));
                }
            }
        }
    }
    (0..width)
        .map(|v| {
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

fn emit_guard_splits_fire(
    s: &mut String,
    h: &str,
    rem: usize,
    ind_n: usize,
    body: &dyn Fn(&mut String, usize),
) {
    let ind = " ".repeat(ind_n);
    if rem == 0 {
        body(s, ind_n);
        return;
    }
    let _ = writeln!(s, "{ind}split at {h}\n{ind}·");
    emit_guard_splits_fire(s, h, rem - 1, ind_n + 2, body);
    let _ = writeln!(s, "{ind}· omega");
}
fn emit_guard_splits_zero(
    s: &mut String,
    h: &str,
    gp: usize,
    z_pos: usize,
    ind_n: usize,
    leaf: &str,
) {
    let ind = " ".repeat(ind_n);
    let _ = writeln!(s, "{ind}split at {h}");
    if gp == z_pos {
        let _ = writeln!(s, "{ind}· omega\n{ind}· {leaf}");
    } else {
        let _ = writeln!(s, "{ind}·");
        emit_guard_splits_zero(s, h, gp + 1, z_pos, ind_n + 2, leaf);
        let _ = writeln!(s, "{ind}· {leaf}");
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_lean4_pass_proof(
    s: &mut String,
    ops: &[CompactOp],
    width: usize,
    choices: &[StrideOpChoice],
    src_expr: &str,
    src_def: &str,
    src_fields: &[String],
    dst_def: &str,
    extra_dsimp: Option<&str>,
) {
    let (rfl_tac, omega_tac) = (
        and_tac(width, "rfl", "rfl"),
        and_tac(width, "omega", "by omega"),
    );
    if let Some(ex) = extra_dsimp {
        let _ = writeln!(s, "  {ex}");
    }
    let s0_eqs: Vec<String> = src_fields
        .iter()
        .enumerate()
        .map(|(v, e)| format!("s0.x{v} = {e}"))
        .collect();
    let _ = writeln!(s, "  unfold stepPass\n  generalize hs0 : {src_expr} = s0\n  have hs0_eq : {} := by\n    rw [← hs0]; dsimp only [{src_def}]; {rfl_tac}\n  clear hs0", s0_eqs.join(" ∧ "));
    for i in 0..ops.len() {
        let _ = writeln!(s, "  generalize h{i} : stepOp{i} s{i} = s{}", i + 1);
    }
    for (i, (op, &choice)) in ops.iter().zip(choices).enumerate() {
        let (prev, next, h, guards) = (
            format!("s{i}"),
            format!("s{}", i + 1),
            format!("h{i}"),
            dedup_guards(op),
        );
        let (rfl_leaf, omega_leaf) = (
            format!("rw [← {h}]; (try dsimp only); {rfl_tac}"),
            format!("rw [← {h}]; (try dsimp only); {omega_tac}"),
        );
        match choice {
            StrideOpChoice::GuardZero { guard_idx } => {
                let eqs = op_branch_eq_prop(op, width, &prev, &next, OpBranch::Unchanged);
                let z_pos = guards
                    .iter()
                    .position(|&g| g == op.guard_slice()[guard_idx] as usize)
                    .unwrap_or(0);
                let _ = writeln!(
                    s,
                    "  have h{i}_eq : {eqs} := by\n    unfold stepOp{i} at {h}"
                );
                emit_guard_splits_zero(s, &h, 0, z_pos, 4, &rfl_leaf);
            }
            StrideOpChoice::FireLinear => {
                let eqs = op_branch_eq_prop(
                    op,
                    width,
                    &prev,
                    &next,
                    OpBranch::FireOne(op.sources[0] as usize),
                );
                let _ = writeln!(
                    s,
                    "  have h{i}_eq : {eqs} := by\n    unfold stepOp{i} at {h}"
                );
                emit_guard_splits_fire(s, &h, guards.len(), 4, &|out, ind| {
                    let _ = writeln!(out, "{}{rfl_leaf}", " ".repeat(ind));
                });
            }
            StrideOpChoice::FireDelta(br) => {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let (sm, bg) = if br == DeltaBranch::LeftLeRight {
                    (a, b)
                } else {
                    (b, a)
                };
                let eqs = op_branch_eq_prop(op, width, &prev, &next, OpBranch::FireDelta(sm, bg));
                let _ = writeln!(
                    s,
                    "  have h{i}_eq : {eqs} := by\n    unfold stepOp{i} at {h}"
                );
                emit_guard_splits_fire(s, &h, guards.len(), 4, &|out, ind| {
                    let pad = " ".repeat(ind);
                    match br {
                        DeltaBranch::LeftLeRight => {
                            let _ =
                                writeln!(out, "{pad}split at {h}\n{pad}· {rfl_leaf}\n{pad}· omega");
                        }
                        DeltaBranch::RightLeLeft => {
                            let _ = writeln!(
                                out,
                                "{pad}split at {h}\n{pad}· {omega_leaf}\n{pad}· {rfl_leaf}"
                            );
                        }
                    }
                });
            }
        }
        let _ = writeln!(s, "  clear {h}");
    }
    let _ = writeln!(
        s,
        "  exact State.eq_of_fields {}\n",
        vec![format!("(by (try dsimp only [{dst_def}]) <;> omega)"); width].join(" ")
    );
}

/// Emit a complete zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 proof body matching
/// `lean4_export/mod.rs` with ZERO `Nat` underflow subtraction.
#[must_use]
pub fn emit_lean4_modular_epoch_body(
    ops: &[CompactOp],
    width: usize,
    _initial: &[Nat],
    sv: usize,
    cert: &ModularEpochCert,
) -> String {
    let (mut s, pfx, n_modes, q_min_s) = (
        String::with_capacity(8192),
        cert.prefix_steps,
        cert.modes.len(),
        s_u64(cert.q_min),
    );
    let init_q = parse_canonical_nat(&cert.init_q, EXPORT_BIT_CAP).unwrap_or(Nat::ONE);
    let init_m_dec = init_q
        .sub_checked(&Nat::from_u64(cert.q_min))
        .unwrap_or(Nat::ZERO)
        .to_decimal_string();
    let parsed: Vec<ParsedMode> = cert
        .modes
        .iter()
        .map(|m| parse_mode(m, width, EXPORT_BIT_CAP).expect("verified mode"))
        .collect();

    let fp: Vec<String> = (0..width)
        .map(|v| format!("(h{v} : a.x{v} = b.x{v})"))
        .collect();
    let rws: Vec<String> = (0..width).map(|v| format!("h{v}")).collect();
    let _ = writeln!(s, "theorem State.eq_of_fields {{a b : State}} {} : a = b := by\n  cases a; cases b; dsimp only at *; rw [{}]\n", fp.join(" "), rws.join(", "));
    if pfx > 0 {
        let _ = writeln!(
            s,
            "def epochPrefix : Nat := {pfx}\n\ndef checkPrefixPos : Nat -> State -> Bool\n  | 0, _ => true\n  | n + 1, st => if st.x{sv} > 0 then checkPrefixPos n (stepPass st) else false\n\n\
             theorem checkPrefixPos_sound (k : Nat) (st : State) (h : checkPrefixPos k st = true) (t : Nat) (ht : t < k) : (runSteps t st).x{sv} > 0 := by\n  \
               induction k generalizing st t with\n  | zero => omega\n  | succ m ih =>\n    simp only [checkPrefixPos] at h\n    split at h\n    · cases t with\n      | zero => assumption\n      | succ t' => exact ih (stepPass st) h t' (by omega)\n    · cases h\n\n\
             theorem prefix_pos (t : Nat) (ht : t < epochPrefix) : (runSteps t initState).x{sv} > 0 :=\n  checkPrefixPos_sound epochPrefix initState (by decide) t ht\n"
        );
    }

    let (mut sweep_fields_all, mut bounce_bounds_all, mut next_m_exprs) = (
        Vec::with_capacity(n_modes),
        Vec::with_capacity(n_modes),
        Vec::with_capacity(n_modes),
    );
    let fmt_st = |fs: &[String]| {
        format!(
            "{{ {} }}",
            fs.iter()
                .enumerate()
                .map(|(w, e)| format!("x{w} := {e}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };

    for (rho, (mode, pm)) in cert.modes.iter().zip(&parsed).enumerate() {
        let (sa, sb) = (s_u64(mode.sweep_a), SignedInt::from_i64(mode.sweep_b));
        let (alpha, beta) = (
            s_u64(mode.next_q_alpha),
            SignedInt::from_i64(mode.next_q_beta),
        );
        let _ = writeln!(
            s,
            "def sweepLen_{rho} (q : Nat) : Nat := {}",
            fmt_nat_affine1("q", &sa, &sa.mul_ref(&q_min_s).add_ref(&sb))
        );
        next_m_exprs.push(fmt_nat_affine1(
            "q",
            &alpha,
            &alpha.mul_ref(&q_min_s).add_ref(&beta).sub_ref(&q_min_s),
        ));

        let (mut ef, mut sf) = (Vec::with_capacity(width), Vec::with_capacity(width));
        for w in 0..width {
            let e_c0 = pm.a[w].mul_ref(&q_min_s).add_ref(&pm.b[w]);
            ef.push(fmt_nat_affine1("q", &pm.a[w], &e_c0));
            if pm.sweep_delta[w].is_negative() {
                let b_u = pm.a[w].add_ref(&sa.mul_ref(&pm.sweep_delta[w]));
                let b_c0 = b_u
                    .mul_ref(&q_min_s)
                    .add_ref(&pm.b[w])
                    .add_ref(&sb.mul_ref(&pm.sweep_delta[w]));
                sf.push(fmt_nat_sum(&[
                    fmt_nat_affine1("q", &b_u, &b_c0),
                    fmt_nat_term("rem", &pm.sweep_delta[w].neg_ref()),
                ]));
            } else {
                sf.push(fmt_nat_sum(&[
                    fmt_nat_affine1("q", &pm.a[w], &e_c0),
                    fmt_nat_term("j", &pm.sweep_delta[w]),
                ]));
            }
        }
        let _ = writeln!(s, "def epochEntry_{rho} (q : Nat) : State := {}\ndef sweepState_{rho} (q j rem : Nat) : State := {}", fmt_st(&ef), fmt_st(&sf));
        let bounds = trace_bounce_boundaries(ops, width, mode, pm).expect("verified bounce traces");
        for (k, st_k) in bounds.iter().enumerate().take(mode.bounce_len) {
            let bf: Vec<String> = st_k
                .iter()
                .map(|(u, c)| fmt_nat_affine1("q", u, &u.mul_ref(&q_min_s).add_ref(c)))
                .collect();
            let nm = if k == 0 {
                format!("bounceState_{rho}")
            } else {
                format!("bounceMid_{rho}_{k}")
            };
            let _ = writeln!(s, "def {nm} (q : Nat) : State := {}", fmt_st(&bf));
        }
        let _ = writeln!(s);
        sweep_fields_all.push(sf);
        bounce_bounds_all.push(bounds);
    }

    let _ = writeln!(
        s,
        "def epochEntry (rho q : Nat) : State :=\n  match rho with"
    );
    for rho in 0..n_modes {
        let _ = writeln!(s, "  | {rho} => epochEntry_{rho} q");
    }
    let _ = writeln!(
        s,
        "  | _ => initState\n\ndef sweepState (rho q j rem : Nat) : State :=\n  match rho with"
    );
    for rho in 0..n_modes {
        let _ = writeln!(s, "  | {rho} => sweepState_{rho} q j rem");
    }
    let init_lhs = if pfx > 0 {
        "runSteps epochPrefix initState"
    } else {
        "initState"
    };
    let _ = writeln!(s, "  | _ => initState\n\ntheorem epoch_init : {init_lhs} = epochEntry {} {init_m_dec} := by\n  decide\n", cert.init_mode);

    for (rho, mode) in cert.modes.iter().enumerate() {
        let eq_e = vec![format!("(by (try dsimp only [epochEntry_{rho}, sweepState_{rho}, sweepLen_{rho}]) <;> omega)"); width].join(" ");
        let eq_b = vec![format!("(by (try dsimp only [sweepState_{rho}, bounceState_{rho}, sweepLen_{rho}]) <;> omega)"); width].join(" ");
        let _ = writeln!(
            s,
            "theorem entry_eq_sweep_{rho} (q : Nat) : epochEntry_{rho} q = sweepState_{rho} q 0 (sweepLen_{rho} q) := by\n  exact State.eq_of_fields {eq_e}\n\n\
             theorem sweep_end_eq_bounce_{rho} (q : Nat) : sweepState_{rho} q (sweepLen_{rho} q) 0 = bounceState_{rho} q := by\n  exact State.eq_of_fields {eq_b}\n"
        );
        if mode.sweep_a > 0 || mode.sweep_b > 0 {
            let _ = writeln!(s, "theorem sweep_step_{rho} (q j r : Nat) (h_sum : j + (r + 1) = sweepLen_{rho} q) :\n    stepPass (sweepState_{rho} q j (r + 1)) = sweepState_{rho} q (j + 1) r := by");
            let s_sub: Vec<String> = sweep_fields_all[rho]
                .iter()
                .map(|e| e.replace("rem", "(r + 1)"))
                .collect();
            emit_lean4_pass_proof(
                &mut s,
                ops,
                width,
                &mode.sweep_choices,
                &format!("sweepState_{rho} q j (r + 1)"),
                &format!("sweepState_{rho}"),
                &s_sub,
                &format!("sweepState_{rho}"),
                Some(&format!("dsimp only [sweepLen_{rho}] at h_sum")),
            );
            let _ = writeln!(
                s,
                "theorem sweep_run_{rho} (q j0 j r : Nat) (h_sum : j0 + j + r = sweepLen_{rho} q) :\n    runSteps j (sweepState_{rho} q j0 (j + r)) = sweepState_{rho} q (j0 + j) r := by\n  \
                   induction j generalizing j0 with\n  | zero => simp only [runSteps, Nat.zero_add, Nat.add_zero]\n  | succ k ih =>\n    \
                   have h1 : k + 1 + r = (k + r) + 1 := by omega\n    rw [h1]; simp only [runSteps]\n    rw [sweep_step_{rho} q j0 (k + r) (by omega)]\n    \
                   have h2 := ih (j0 + 1) (by omega)\n    have h3 : j0 + 1 + k = j0 + (k + 1) := by omega\n    rw [h3] at h2; exact h2\n\n\
                 theorem sweep_pos_{rho} (q j r : Nat) (h_sum : j + (r + 1) = sweepLen_{rho} q) : (sweepState_{rho} q j (r + 1)).x{sv} > 0 := by\n  (try dsimp only [sweepState_{rho}, sweepLen_{rho}] at *) <;> omega\n\n\
                 theorem sweep_full_{rho} (q : Nat) : runSteps (sweepLen_{rho} q) (epochEntry_{rho} q) = bounceState_{rho} q := by\n  \
                   rw [entry_eq_sweep_{rho} q]\n  have h := sweep_run_{rho} q 0 (sweepLen_{rho} q) 0 (by omega)\n  simp only [Nat.add_zero, Nat.zero_add] at h\n  rw [h, sweep_end_eq_bounce_{rho} q]\n"
            );
        } else {
            let _ = writeln!(s, "theorem sweep_full_{rho} (q : Nat) : runSteps (sweepLen_{rho} q) (epochEntry_{rho} q) = bounceState_{rho} q := by\n  dsimp only [sweepLen_{rho}, runSteps]; rw [entry_eq_sweep_{rho} q]; dsimp only [sweepLen_{rho}]; exact sweep_end_eq_bounce_{rho} q\n");
        }
        let (nm, blen) = (mode.next_mode, mode.bounce_len);
        for k in 0..blen {
            let src_def = if k == 0 {
                format!("bounceState_{rho}")
            } else {
                format!("bounceMid_{rho}_{k}")
            };
            let (dst_expr, dst_def) = if k + 1 == blen {
                (
                    format!("epochEntry_{nm} ({})", next_m_exprs[rho]),
                    format!("epochEntry_{nm}"),
                )
            } else {
                (
                    format!("bounceMid_{rho}_{} q", k + 1),
                    format!("bounceMid_{rho}_{}", k + 1),
                )
            };
            let sf: Vec<String> = bounce_bounds_all[rho][k]
                .iter()
                .map(|(u, c)| fmt_nat_affine1("q", u, &u.mul_ref(&q_min_s).add_ref(c)))
                .collect();
            let _ = writeln!(s, "theorem bounce_pass_{rho}_{k} (q : Nat) : stepPass ({src_def} q) = {dst_expr} := by");
            emit_lean4_pass_proof(
                &mut s,
                ops,
                width,
                &mode.bounce_choices[k],
                &format!("{src_def} q"),
                &src_def,
                &sf,
                &dst_def,
                None,
            );
        }
        let pass_rws: Vec<String> = (0..blen)
            .map(|k| format!("bounce_pass_{rho}_{k} q"))
            .collect();
        let _ = writeln!(s, "theorem bounce_step_{rho} (q : Nat) : runSteps {blen} (bounceState_{rho} q) = epochEntry_{nm} ({}) := by\n  simp only [runSteps]; rw [{}]\n", next_m_exprs[rho], pass_rws.join(", "));
        let _ = writeln!(s, "theorem bounce_pos_{rho} (q k : Nat) (hk : k < {blen}) : (runSteps k (bounceState_{rho} q)).x{sv} > 0 := by\n  match k, hk with");
        for k in 0..blen {
            if k == 0 {
                let _ = writeln!(
                    s,
                    "  | 0, _ => simp only [runSteps, bounceState_{rho}]; omega"
                );
            } else {
                let rws_k: Vec<String> =
                    (0..k).map(|j| format!("bounce_pass_{rho}_{j} q")).collect();
                let _ = writeln!(s, "  | {k}, _ => simp only [runSteps]; rw [{}]; simp only [bounceMid_{rho}_{k}]; omega", rws_k.join(", "));
            }
        }
        let _ = writeln!(s, "  | _ + {blen}, hk => omega\n\ntheorem epoch_step_{rho} (q : Nat) : runSteps (sweepLen_{rho} q + {blen}) (epochEntry_{rho} q) = epochEntry_{nm} ({}) := by\n  rw [runSteps_add, sweep_full_{rho} q, bounce_step_{rho} q]\n", next_m_exprs[rho]);
    }

    let _ = writeln!(s, "theorem epoch_never_zero_aux (bound : Nat) :\n    ∀ (dt rho q : Nat), dt ≤ bound → rho < {n_modes} → (runSteps dt (epochEntry rho q)).x{sv} > 0 := by\n  induction bound with\n  | zero =>\n    intro dt rho q hle hrho\n    have hdt : dt = 0 := by omega\n    subst hdt; simp only [runSteps]\n    match rho, hrho with");
    for rho in 0..n_modes {
        let _ = writeln!(
            s,
            "    | {rho}, _ => simp only [epochEntry, epochEntry_{rho}]; omega"
        );
    }
    let _ = writeln!(s, "    | _ + {n_modes}, hrho => omega\n  | succ lim ih =>\n    intro dt rho q hle hrho\n    match rho, hrho with");
    for (rho, mode) in cert.modes.iter().enumerate() {
        let (blen, nm) = (mode.bounce_len, mode.next_mode);
        let _ = writeln!(s, "    | {rho}, _ =>\n      simp only [epochEntry]\n      by_cases h1 : dt < sweepLen_{rho} q");
        if mode.sweep_a > 0 || mode.sweep_b > 0 {
            let _ = writeln!(s, "      · have h := sweep_run_{rho} q 0 dt ((sweepLen_{rho} q - dt - 1) + 1) (by omega)\n        have heq : dt + ((sweepLen_{rho} q - dt - 1) + 1) = sweepLen_{rho} q := by omega\n        rw [heq] at h; rw [entry_eq_sweep_{rho} q, h]\n        exact sweep_pos_{rho} q (0 + dt) (sweepLen_{rho} q - dt - 1) (by omega)");
        } else {
            let _ = writeln!(s, "      · dsimp only [sweepLen_{rho}] at h1; omega");
        }
        let _ = writeln!(
            s,
            "      · by_cases h2 : dt < sweepLen_{rho} q + {blen}\n        · have hsp : dt = sweepLen_{rho} q + (dt - sweepLen_{rho} q) := by omega\n          rw [hsp, runSteps_add, sweep_full_{rho} q]\n          exact bounce_pos_{rho} q (dt - sweepLen_{rho} q) (by omega)\n        \
             · have hsp : dt = (sweepLen_{rho} q + {blen}) + (dt - (sweepLen_{rho} q + {blen})) := by omega\n          rw [hsp, runSteps_add, epoch_step_{rho} q]\n          exact ih (dt - (sweepLen_{rho} q + {blen})) {nm} ({}) (by omega) (by omega)",
            next_m_exprs[rho]
        );
    }
    let _ = writeln!(s, "    | _ + {n_modes}, hrho => omega\n\ntheorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by");
    if pfx == 0 {
        let _ = writeln!(s, "  rw [epoch_init]\n  exact epoch_never_zero_aux t t {} {init_m_dec} (Nat.le_refl t) (by omega)", cert.init_mode);
    } else {
        let _ = writeln!(s, "  by_cases h : t < epochPrefix\n  · exact prefix_pos t h\n  · have ht : t = epochPrefix + (t - epochPrefix) := by omega\n    rw [ht, runSteps_add, epoch_init]\n    exact epoch_never_zero_aux (t - epochPrefix) (t - epochPrefix) {} {init_m_dec} (Nat.le_refl _) (by omega)", cert.init_mode);
    }
    s
}

// --- Pure-LIA SMT-LIB2 Formal Proof Exporter ---

fn fmt_smt_signed(v: &SignedInt) -> String {
    if v.is_negative() {
        format!("(- {})", nat_dec(&v.neg_ref()))
    } else {
        nat_dec(v)
    }
}
fn fmt_smt_op(op: &str, empty: &str, cl: &[String]) -> String {
    match cl.len() {
        0 => empty.into(),
        1 => cl[0].clone(),
        _ => format!("({op} {})", cl.join(" ")),
    }
}
fn fmt_smt_aff(u: &SignedInt, v_opt: Option<&SignedInt>, c: &SignedInt) -> String {
    let term = |var: &str, k: &SignedInt| -> Option<String> {
        if k.is_zero() {
            None
        } else if *k == SignedInt::ONE {
            Some(var.into())
        } else if *k == SignedInt::from_i64(-1) {
            Some(format!("(- {var})"))
        } else {
            Some(format!("(* {} {var})", fmt_smt_signed(k)))
        }
    };
    let mut parts: Vec<String> = [term("q", u), v_opt.and_then(|vv| term("j", vv))]
        .into_iter()
        .flatten()
        .collect();
    if !c.is_zero() {
        parts.push(fmt_smt_signed(c));
    }
    fmt_smt_op("+", "0", &parts)
}

fn emit_smt2_transitions(s: &mut String, ops: &[CompactOp], width: usize) {
    let params = (0..width)
        .map(|v| format!("(x{v} Int)"))
        .collect::<Vec<_>>()
        .join(" ");
    let sc = |v: usize, m: usize| match m {
        0 => "0".into(),
        1 => format!("x{v}"),
        k => format!("(* {k} x{v})"),
    };
    let add = |d: usize, r: usize, m: usize| match m {
        0 => format!("x{d}"),
        1 => format!("(+ x{d} x{r})"),
        k => format!("(+ x{d} (* {k} x{r}))"),
    };
    for (idx, op) in ops.iter().enumerate() {
        let (guards, mults) = (dedup_guards(op), target_mults(op, width));
        let gcond = (!guards.is_empty()).then(|| {
            fmt_smt_op(
                "and",
                "true",
                &guards
                    .iter()
                    .map(|&g| format!("(> x{g} 0)"))
                    .collect::<Vec<_>>(),
            )
        });
        for v in 0..width {
            let fire = if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let src = op.sources[0] as usize;
                if v == src {
                    sc(src, mults[src])
                } else {
                    add(v, src, mults[v])
                }
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let br = |sm: usize, bg: usize| {
                    if v == sm {
                        sc(sm, mults[sm])
                    } else if v == bg {
                        match mults[bg] {
                            0 => format!("(- x{bg} x{sm})"),
                            1 => format!("x{bg}"),
                            m => add(bg, sm, m - 1),
                        }
                    } else {
                        add(v, sm, mults[v])
                    }
                };
                format!("(ite (>= x{a} x{b}) {} {})", br(b, a), br(a, b))
            };
            let body = gcond
                .as_ref()
                .map_or(fire.clone(), |gc| format!("(ite {gc} {fire} x{v})"));
            let _ = writeln!(s, "(define-fun stepOp_{idx}_{v} ({params}) Int {body})");
        }
    }
    let _ = writeln!(s);
    for v in 0..width {
        let (mut cur, mut body) = (
            (0..width).map(|u| format!("x{u}")).collect::<Vec<_>>(),
            String::new(),
        );
        for i in 0..ops.len() {
            let args = cur.join(" ");
            let binds: Vec<String> = (0..width)
                .map(|u| format!("(s{i}_{u} (stepOp_{i}_{u} {args}))"))
                .collect();
            let _ = write!(body, "(let ({}) ", binds.join(" "));
            for (u, slot) in cur.iter_mut().enumerate() {
                *slot = format!("s{i}_{u}");
            }
        }
        let _ = writeln!(
            s,
            "(define-fun stepPass_{v} ({params}) Int {body}{}{})\n",
            cur[v],
            ")".repeat(ops.len())
        );
    }
}

fn emit_smt2_step_chain(
    s: &mut String,
    width: usize,
    pfx: &str,
    count: usize,
    init_eqs: Vec<String>,
) {
    for k in 0..=count {
        for v in 0..width {
            let _ = writeln!(s, "(declare-const {pfx}{k}_{v} Int)");
        }
        let eqs = if k == 0 {
            init_eqs.clone()
        } else {
            let prev = (0..width)
                .map(|v| format!("{pfx}{}_{v}", k - 1))
                .collect::<Vec<_>>()
                .join(" ");
            (0..width)
                .map(|v| format!("(= {pfx}{k}_{v} (stepPass_{v} {prev}))"))
                .collect()
        };
        let _ = writeln!(s, "(assert {})", fmt_smt_op("and", "true", &eqs));
    }
}

/// Emit a self-contained pure-`(set-logic LIA)` SMT-LIB2 proof module for `ModularEpochCert`.
#[must_use]
pub fn emit_smt2_modular_epoch_module(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    cert: &ModularEpochCert,
) -> String {
    let mut s = String::with_capacity(8192);
    let parsed: Vec<ParsedMode> = cert
        .modes
        .iter()
        .map(|m| parse_mode(m, width, EXPORT_BIT_CAP).expect("verified mode"))
        .collect();
    let _ = writeln!(
        s,
        "; Auto-generated by Blind SMT-LIB2 Formal Proof Exporter (zero-float, pure LIA)\n\
         ; PID: {} | width: {width} | stop_var: {sv} | axiom: ModularEpochReturn(prefix={}, modes={}, q_min={})\n(set-logic LIA)\n",
        pid.unwrap_or("custom"), cert.prefix_steps, cert.modes.len(), cert.q_min
    );
    emit_smt2_transitions(&mut s, ops, width);
    for (rho, (mode, pm)) in cert.modes.iter().zip(&parsed).enumerate() {
        let _ = writeln!(
            s,
            "(define-fun sweepLen_{rho} ((q Int)) Int {})",
            fmt_smt_aff(
                &s_u64(mode.sweep_a),
                None,
                &SignedInt::from_i64(mode.sweep_b)
            )
        );
        let _ = writeln!(
            s,
            "(define-fun nextQ_{rho} ((q Int)) Int {})",
            fmt_smt_aff(
                &s_u64(mode.next_q_alpha),
                None,
                &SignedInt::from_i64(mode.next_q_beta)
            )
        );
        for v in 0..width {
            let _ = writeln!(
                s,
                "(define-fun epochEntry_{rho}_{v} ((q Int)) Int {})",
                fmt_smt_aff(&pm.a[v], None, &pm.b[v])
            );
            let _ = writeln!(
                s,
                "(define-fun sweepState_{rho}_{v} ((q Int) (j Int)) Int {})",
                fmt_smt_aff(&pm.a[v], Some(&pm.sweep_delta[v]), &pm.b[v])
            );
        }
    }
    let _ = writeln!(
        s,
        "\n; VC_prefix: prefix_steps={}\n(push 1)",
        cert.prefix_steps
    );
    let init_eqs = (0..width)
        .map(|v| {
            format!(
                "(= p0_{v} {})",
                initial
                    .get(v)
                    .map_or_else(|| "0".into(), Nat::to_decimal_string)
            )
        })
        .collect();
    emit_smt2_step_chain(&mut s, width, "p", cert.prefix_steps, init_eqs);
    let goal: Vec<String> = core::iter::once(format!("(>= {} {})", cert.init_q, cert.q_min))
        .chain((0..cert.prefix_steps).map(|t| format!("(> p{t}_{sv} 0)")))
        .chain((0..width).map(|v| {
            format!(
                "(= p{}_{v} (epochEntry_{}_{v} {}))",
                cert.prefix_steps, cert.init_mode, cert.init_q
            )
        }))
        .collect();
    let _ = writeln!(
        s,
        "(assert (not {}))\n(check-sat) ; expected: unsat\n(pop 1)\n",
        fmt_smt_op("and", "true", &goal)
    );

    for (rho, mode) in cert.modes.iter().enumerate() {
        let _ = writeln!(
            s,
            "; VC_sweep_mode_{rho}\n(push 1)\n(declare-const q Int)\n(declare-const j Int)"
        );
        let sw_args_s = (0..width)
            .map(|v| format!("(sweepState_{rho}_{v} q j)"))
            .collect::<Vec<_>>()
            .join(" ");
        let sw_step: Vec<String> = (0..width)
            .map(|v| format!("(>= (sweepState_{rho}_{v} q j) 0)"))
            .chain(core::iter::once(format!(
                "(> (sweepState_{rho}_{sv} q j) 0)"
            )))
            .chain((0..width).map(|v| {
                format!("(= (stepPass_{v} {sw_args_s}) (sweepState_{rho}_{v} q (+ j 1)))")
            }))
            .collect();
        let sw_all: Vec<String> = [
            format!("(>= (sweepLen_{rho} q) 0)"),
            format!("(>= (+ (sweepLen_{rho} q) {}) 1)", mode.bounce_len),
        ]
        .into_iter()
        .chain((0..width).flat_map(|v| {
            [
                format!("(>= (epochEntry_{rho}_{v} q) 0)"),
                format!("(= (sweepState_{rho}_{v} q 0) (epochEntry_{rho}_{v} q))"),
            ]
        }))
        .chain(core::iter::once(format!(
            "(=> (and (>= j 0) (< j (sweepLen_{rho} q))) {})",
            fmt_smt_op("and", "true", &sw_step)
        )))
        .collect();
        let _ = writeln!(
            s,
            "(assert (and (>= q {}) (not {})))\n(check-sat) ; expected: unsat\n(pop 1)\n",
            cert.q_min,
            fmt_smt_op("and", "true", &sw_all)
        );

        let _ = writeln!(
            s,
            "; VC_bounce_mode_{rho}\n(push 1)\n(declare-const q Int)\n(assert (>= q {}))",
            cert.q_min
        );
        let b0_eqs = (0..width)
            .map(|v| format!("(= b0_{v} (sweepState_{rho}_{v} q (sweepLen_{rho} q)))"))
            .collect();
        emit_smt2_step_chain(&mut s, width, "b", mode.bounce_len, b0_eqs);
        let b_goal: Vec<String> = (0..width)
            .map(|v| format!("(>= b0_{v} 0)"))
            .chain((0..mode.bounce_len).map(|k| format!("(> b{k}_{sv} 0)")))
            .chain(core::iter::once(format!(
                "(>= (nextQ_{rho} q) {})",
                cert.q_min
            )))
            .chain((0..width).map(|v| {
                format!(
                    "(= b{}_{v} (epochEntry_{}_{v} (nextQ_{rho} q)))",
                    mode.bounce_len, mode.next_mode
                )
            }))
            .collect();
        let _ = writeln!(
            s,
            "(assert (not {}))\n(check-sat) ; expected: unsat\n(pop 1)\n",
            fmt_smt_op("and", "true", &b_goal)
        );
    }
    s
}
