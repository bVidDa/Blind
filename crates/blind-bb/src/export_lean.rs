//! Standalone Lean 4.37.0 formal proof exporter directly over real `tmStep` / `tmRun`.
//!
//! All emitted proofs:
//! - Live in `namespace BlindBB ... end BlindBB`
//! - Contain ZERO `axiom`, ZERO `sorry`, ZERO `admit`, ZERO `import Mathlib`, ZERO `native_decide`
//! - Define exact `TMState`, `Dir`, `TMConfig`, `tmStep`, and `tmRun` directly from `TuringMachine`
//! - Prove `theorem tm_never_halts : ∀ n : Nat, (tmRun n).halted = false`
//!
//! Strictly zero-float.

use std::collections::BTreeMap;
use std::fmt::Write;

use super::ctl::{verify_ctl_certificate, CtlCertificate};
use super::sim::{
    verify_periodic_cycler, verify_translated_cycler, zipper_at_step, Dir, TuringMachine,
    ZipperConfig,
};

const LEAN_CHUNK_SIZE: u64 = 128;

fn sym_lit(sym: u8, num_symbols: u8) -> String {
    if num_symbols == 2 {
        if sym == 0 {
            "false".to_owned()
        } else {
            "true".to_owned()
        }
    } else {
        format!("⟨{sym}, by decide⟩")
    }
}

fn sym_list_lit(syms: &[u8], num_symbols: u8) -> String {
    if syms.is_empty() {
        return "[]".to_owned();
    }
    let items: Vec<String> = syms.iter().map(|&s| sym_lit(s, num_symbols)).collect();
    format!("[{}]", items.join(", "))
}

fn cfg_lit(cfg: &ZipperConfig, num_symbols: u8) -> String {
    format!(
        "{{ state := ⟨{}, by decide⟩, left := {}, head := {}, right := {}, halted := {} }}",
        cfg.state,
        sym_list_lit(&cfg.left, num_symbols),
        sym_lit(cfg.head, num_symbols),
        sym_list_lit(&cfg.right, num_symbols),
        cfg.halted,
    )
}

fn emit_preamble(out: &mut String, tm: &TuringMachine, proof_kind: &str) {
    let q = tm.num_states;
    let k = tm.num_symbols;
    let sym_ty = if k == 2 {
        "Bool".to_owned()
    } else {
        format!("Fin {k}")
    };
    let blank = sym_lit(0, k);

    let _ = writeln!(
        out,
        "-- Standalone Lean 4.37.0 non-halting proof ({proof_kind})"
    );
    let _ = writeln!(out, "-- Machine: {}", tm.canonical_spec());
    let _ = writeln!(
        out,
        "-- Pure Lean 4.37.0 kernel proof (self-contained, no external imports)."
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace BlindBB");
    let _ = writeln!(out);
    let _ = writeln!(out, "abbrev TMState := Fin {q}");
    let _ = writeln!(out, "abbrev TMSym := {sym_ty}");
    let _ = writeln!(out);
    let _ = writeln!(out, "inductive Dir where");
    let _ = writeln!(out, "  | L");
    let _ = writeln!(out, "  | R");
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);
    let _ = writeln!(out, "structure TMConfig where");
    let _ = writeln!(out, "  state : TMState");
    let _ = writeln!(out, "  left : List TMSym");
    let _ = writeln!(out, "  head : TMSym");
    let _ = writeln!(out, "  right : List TMSym");
    let _ = writeln!(out, "  halted : Bool");
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);
    let _ = writeln!(out, "def popTape : List TMSym → TMSym × List TMSym");
    let _ = writeln!(out, "  | [] => ({blank}, [])");
    let _ = writeln!(out, "  | b :: bs => (b, bs)");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "def stepAction (q : TMState) (h : TMSym) : Option (TMSym × Dir × TMState) :="
    );
    if k == 2 {
        let _ = writeln!(out, "  match q.val, h with");
    } else {
        let _ = writeln!(out, "  match q.val, h.val with");
    }
    for (s_idx, row) in tm.table.iter().enumerate() {
        for (sym_idx, tr) in row.iter().enumerate() {
            let sym_pat = if k == 2 {
                if sym_idx == 0 {
                    "false".to_owned()
                } else {
                    "true".to_owned()
                }
            } else {
                sym_idx.to_string()
            };
            match tr.next_state {
                None => {
                    let _ = writeln!(out, "  | {s_idx}, {sym_pat} => none");
                }
                Some(ns) => {
                    let d_str = match tr.dir {
                        Dir::Left => "Dir.L",
                        Dir::Right => "Dir.R",
                    };
                    let w_str = sym_lit(tr.write, k);
                    let _ = writeln!(
                        out,
                        "  | {s_idx}, {sym_pat} => some ({w_str}, {d_str}, ⟨{ns}, by decide⟩)"
                    );
                }
            }
        }
    }
    let _ = writeln!(out, "  | _, _ => none");
    let _ = writeln!(out);
    let _ = writeln!(out, "def tmStep : TMConfig → TMConfig");
    let _ = writeln!(out, "  | ⟨q, l, h, r, true⟩ => ⟨q, l, h, r, true⟩");
    let _ = writeln!(out, "  | ⟨q, l, h, r, false⟩ =>");
    let _ = writeln!(out, "    match stepAction q h with");
    let _ = writeln!(out, "    | none => ⟨q, l, h, r, true⟩");
    let _ = writeln!(out, "    | some (w, Dir.L, ns) =>");
    let _ = writeln!(out, "      match popTape l with");
    let _ = writeln!(out, "      | (h', l') => ⟨ns, l', h', w :: r, false⟩");
    let _ = writeln!(out, "    | some (w, Dir.R, ns) =>");
    let _ = writeln!(out, "      match popTape r with");
    let _ = writeln!(out, "      | (h', r') => ⟨ns, w :: l, h', r', false⟩");
    let _ = writeln!(out);
    let _ = writeln!(out, "def tmInit : TMConfig :=");
    let _ = writeln!(
        out,
        "  {{ state := ⟨0, by decide⟩, left := [], head := {blank}, right := [], halted := false }}"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "def tmIter : Nat → TMConfig → TMConfig");
    let _ = writeln!(out, "  | 0, c => c");
    let _ = writeln!(out, "  | n + 1, c => tmIter n (tmStep c)");
    let _ = writeln!(out);
    let _ = writeln!(out, "def tmRun (n : Nat) : TMConfig := tmIter n tmInit");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem tmIter_add (a b : Nat) (c : TMConfig) : tmIter (a + b) c = tmIter b (tmIter a c) := by"
    );
    let _ = writeln!(out, "  induction a generalizing c with");
    let _ = writeln!(out, "  | zero => simp [tmIter]");
    let _ = writeln!(out, "  | succ k ih =>");
    let _ = writeln!(out, "    rw [Nat.succ_add]");
    let _ = writeln!(out, "    exact ih (tmStep c)");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem tmIter_succ_right (n : Nat) (c : TMConfig) : tmIter (n + 1) c = tmStep (tmIter n c) := by"
    );
    let _ = writeln!(out, "  induction n generalizing c with");
    let _ = writeln!(out, "  | zero => rfl");
    let _ = writeln!(out, "  | succ k ih => exact ih (tmStep c)");
    let _ = writeln!(out);
}

fn emit_check_no_halt_helpers(out: &mut String) {
    let _ = writeln!(out, "def checkNoHalt : Nat → TMConfig → Bool");
    let _ = writeln!(out, "  | 0, _ => true");
    let _ = writeln!(out, "  | _ + 1, ⟨_, _, _, _, true⟩ => false");
    let _ = writeln!(
        out,
        "  | k + 1, ⟨q, l, h, r, false⟩ => checkNoHalt k (tmStep ⟨q, l, h, r, false⟩)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem checkNoHalt_sound (k : Nat) (c : TMConfig) (h : checkNoHalt k c = true) :"
    );
    let _ = writeln!(out, "    ∀ i, i < k → (tmIter i c).halted = false := by");
    let _ = writeln!(out, "  induction k generalizing c with");
    let _ = writeln!(
        out,
        "  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)"
    );
    let _ = writeln!(out, "  | succ m ih =>");
    let _ = writeln!(out, "    rcases c with ⟨q, l, hd, r, hal⟩");
    let _ = writeln!(out, "    cases hal with");
    let _ = writeln!(out, "    | true => simp [checkNoHalt] at h");
    let _ = writeln!(out, "    | false =>");
    let _ = writeln!(out, "      simp only [checkNoHalt] at h");
    let _ = writeln!(out, "      intro i hi");
    let _ = writeln!(out, "      cases i with");
    let _ = writeln!(out, "      | zero => rfl");
    let _ = writeln!(
        out,
        "      | succ j => exact ih (tmStep ⟨q, l, hd, r, false⟩) h j (Nat.lt_of_succ_lt_succ hi)"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "theorem checkNoHalt_add (a b : Nat) (c : TMConfig)");
    let _ = writeln!(
        out,
        "    (ha : checkNoHalt a c = true) (hb : checkNoHalt b (tmIter a c) = true) :"
    );
    let _ = writeln!(out, "    checkNoHalt (a + b) c = true := by");
    let _ = writeln!(out, "  induction a generalizing c with");
    let _ = writeln!(out, "  | zero => simpa [tmIter] using hb");
    let _ = writeln!(out, "  | succ k ih =>");
    let _ = writeln!(out, "    rcases c with ⟨q, l, hd, r, hal⟩");
    let _ = writeln!(out, "    cases hal with");
    let _ = writeln!(out, "    | true => simp [checkNoHalt] at ha");
    let _ = writeln!(out, "    | false =>");
    let _ = writeln!(out, "      rw [Nat.succ_add]");
    let _ = writeln!(out, "      simp only [checkNoHalt] at ha ⊢");
    let _ = writeln!(out, "      exact ih (tmStep ⟨q, l, hd, r, false⟩) ha hb");
    let _ = writeln!(out);
}

/// Emit chunked concrete evaluation lemmas proving `tmIter total start = target` and
/// `checkNoHalt total start = true`, avoiding deep kernel recursion on long preperiods/periods.
fn emit_chunked_concrete(
    out: &mut String,
    tm: &TuringMachine,
    prefix: &str,
    start_step: u64,
    total_steps: u64,
    start_expr: &str,
    target_expr: &str,
) -> Result<(), String> {
    if total_steps <= LEAN_CHUNK_SIZE {
        let _ = writeln!(
            out,
            "theorem {prefix}_reach : tmIter {total_steps} {start_expr} = {target_expr} := by rfl"
        );
        let _ = writeln!(
            out,
            "theorem {prefix}_no_halt : checkNoHalt {total_steps} {start_expr} = true := by rfl"
        );
        let _ = writeln!(out);
        return Ok(());
    }

    let mut chunks: Vec<(u64, u64)> = Vec::new();
    let mut done = 0u64;
    while done < total_steps {
        let step = (total_steps - done).min(LEAN_CHUNK_SIZE);
        chunks.push((done, step));
        done += step;
    }

    for (idx, &(off, step)) in chunks.iter().enumerate() {
        let next_off = off + step;
        let cfg = zipper_at_step(tm, start_step + next_off)
            .ok_or_else(|| "machine halted during chunked Lean export".to_owned())?;
        if idx + 1 < chunks.len() {
            let _ = writeln!(
                out,
                "def {prefix}_c{idx} : TMConfig := {}",
                cfg_lit(&cfg, tm.num_symbols)
            );
        }
        let prev_expr = if idx == 0 {
            start_expr.to_owned()
        } else {
            format!("{prefix}_c{}", idx - 1)
        };
        let next_expr = if idx + 1 < chunks.len() {
            format!("{prefix}_c{idx}")
        } else {
            target_expr.to_owned()
        };
        let _ = writeln!(
            out,
            "theorem {prefix}_step{idx} : tmIter {step} {prev_expr} = {next_expr} := by rfl"
        );
        let _ = writeln!(
            out,
            "theorem {prefix}_nh{idx} : checkNoHalt {step} {prev_expr} = true := by rfl"
        );
    }

    let _ = writeln!(
        out,
        "theorem {prefix}_reach : tmIter {total_steps} {start_expr} = {target_expr} := by"
    );
    let mut acc = chunks[0].1;
    let _ = writeln!(
        out,
        "  have h0 : tmIter {acc} {start_expr} = {prefix}_c0 := {prefix}_step0"
    );
    for (idx, &(_, step)) in chunks.iter().enumerate().skip(1) {
        let next_acc = acc + step;
        let next_expr = if idx + 1 < chunks.len() {
            format!("{prefix}_c{idx}")
        } else {
            target_expr.to_owned()
        };
        let _ = writeln!(
            out,
            "  have h{idx} : tmIter {next_acc} {start_expr} = {next_expr} := by"
        );
        let _ = writeln!(
            out,
            "    have hsplit : ({next_acc} : Nat) = {acc} + {step} := rfl"
        );
        let _ = writeln!(
            out,
            "    rw [hsplit, tmIter_add, h{}, {prefix}_step{idx}]",
            idx - 1
        );
        acc = next_acc;
    }
    let _ = writeln!(out, "  exact h{}", chunks.len() - 1);

    let _ = writeln!(
        out,
        "theorem {prefix}_no_halt : checkNoHalt {total_steps} {start_expr} = true := by"
    );
    let mut nh_acc = chunks[0].1;
    let _ = writeln!(
        out,
        "  have h0 : checkNoHalt {nh_acc} {start_expr} = true := {prefix}_nh0"
    );
    let _ = writeln!(
        out,
        "  have r0 : tmIter {nh_acc} {start_expr} = {prefix}_c0 := {prefix}_step0"
    );
    for (idx, &(_, step)) in chunks.iter().enumerate().skip(1) {
        let next_acc = nh_acc + step;
        let _ = writeln!(
            out,
            "  have h{idx} : checkNoHalt {next_acc} {start_expr} = true := by"
        );
        let _ = writeln!(
            out,
            "    have hsplit : ({next_acc} : Nat) = {nh_acc} + {step} := rfl"
        );
        let _ = writeln!(
            out,
            "    rw [hsplit]; exact checkNoHalt_add {nh_acc} {step} {start_expr} h{} (by rw [r{}]; exact {prefix}_nh{idx})",
            idx - 1,
            idx - 1
        );
        if idx + 1 < chunks.len() {
            let _ = writeln!(
                out,
                "  have r{idx} : tmIter {next_acc} {start_expr} = {prefix}_c{idx} := by"
            );
            let _ = writeln!(
                out,
                "    have hsplit : ({next_acc} : Nat) = {nh_acc} + {step} := rfl"
            );
            let _ = writeln!(
                out,
                "    rw [hsplit, tmIter_add, r{}, {prefix}_step{idx}]",
                idx - 1
            );
        }
        nh_acc = next_acc;
    }
    let _ = writeln!(out, "  exact h{}", chunks.len() - 1);
    let _ = writeln!(out);
    Ok(())
}

/// Export a standalone Lean 4.37.0 proof for a certified [`PeriodicCycler`].
pub fn export_periodic_lean4(
    tm: &TuringMachine,
    preperiod: u64,
    period: u64,
) -> Result<String, String> {
    if !verify_periodic_cycler(tm, preperiod, period) {
        return Err("periodic cycler failed independent verification".to_owned());
    }

    // Ensure exact unnormalized ZipperConfig repetition (at `preperiod` or `preperiod + period`).
    let pre = {
        let z0 = zipper_at_step(tm, preperiod).ok_or("halted before preperiod")?;
        let z1 = zipper_at_step(tm, preperiod + period).ok_or("halted during period")?;
        if z0 == z1 {
            preperiod
        } else {
            let z2 =
                zipper_at_step(tm, preperiod + 2 * period).ok_or("halted during 2nd period")?;
            if z1 == z2 {
                preperiod + period
            } else {
                return Err("unnormalized zipper did not stabilize after one period".to_owned());
            }
        }
    };
    let c_pre = zipper_at_step(tm, pre).ok_or("halted before stabilized preperiod")?;

    let mut out = String::with_capacity(4096);
    emit_preamble(
        &mut out,
        tm,
        &format!("PeriodicCycler pre={pre} P={period}"),
    );
    emit_check_no_halt_helpers(&mut out);

    let _ = writeln!(
        out,
        "def cPre : TMConfig := {}",
        cfg_lit(&c_pre, tm.num_symbols)
    );
    let _ = writeln!(out);

    emit_chunked_concrete(&mut out, tm, "pre", 0, pre, "tmInit", "cPre")?;
    emit_chunked_concrete(&mut out, tm, "cyc", pre, period, "cPre", "cPre")?;

    let _ = writeln!(
        out,
        "theorem cyc_mul (m : Nat) : tmIter (m * {period}) cPre = cPre := by"
    );
    let _ = writeln!(out, "  induction m with");
    let _ = writeln!(out, "  | zero => rfl");
    let _ = writeln!(out, "  | succ k ih =>");
    let _ = writeln!(out, "    rw [Nat.succ_mul, tmIter_add, ih, cyc_reach]");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem tm_never_halts : ∀ n : Nat, (tmRun n).halted = false := by"
    );
    let _ = writeln!(out, "  intro n");
    let _ = writeln!(out, "  cases Nat.lt_or_ge n {pre} with");
    let _ = writeln!(out, "  | inl hlt =>");
    let _ = writeln!(
        out,
        "    exact checkNoHalt_sound {pre} tmInit pre_no_halt n hlt"
    );
    let _ = writeln!(out, "  | inr hge =>");
    let _ = writeln!(out, "    have hpos : 0 < {period} := by decide");
    let _ = writeln!(out, "    let d := n - {pre}");
    let _ = writeln!(
        out,
        "    have hn : n = {pre} + ((d / {period}) * {period} + d % {period}) := by"
    );
    let _ = writeln!(out, "      have hdm : {period} * (d / {period}) + d % {period} = d := Nat.div_add_mod d {period}");
    let _ = writeln!(out, "      rw [Nat.mul_comm (d / {period}) {period}, hdm]");
    let _ = writeln!(out, "      exact (Nat.add_sub_of_le hge).symm");
    let _ = writeln!(
        out,
        "    rw [tmRun, hn, tmIter_add, pre_reach, tmIter_add, cyc_mul]"
    );
    let _ = writeln!(
        out,
        "    exact checkNoHalt_sound {period} cPre cyc_no_halt (d % {period}) (Nat.mod_lt d hpos)"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "end BlindBB");
    Ok(out)
}

/// Export a standalone Lean 4.37.0 proof for a certified [`TranslatedCycler`].
pub fn export_translated_lean4(
    tm: &TuringMachine,
    preperiod: u64,
    period: u64,
    shift: i64,
) -> Result<String, String> {
    let window = verify_translated_cycler(tm, preperiod, period, shift)
        .ok_or_else(|| "translated cycler failed independent verification".to_owned())?;
    let shift_abs = usize::try_from(shift.unsigned_abs())
        .map_err(|_| "translated cycler shift overflow".to_owned())?;

    // Advance `pre` by whole periods until the active growing side has length >= window
    // and the blank side matches identically after one period.
    let mut pre = preperiod;
    let (z_pre, z_after) = loop {
        let zp = zipper_at_step(tm, pre).ok_or("halted before translated preperiod")?;
        let za = zipper_at_step(tm, pre + period).ok_or("halted during translated period")?;
        let ready = if shift > 0 {
            zp.right == za.right
                && zp.left.len() >= window
                && za.left.len() == zp.left.len() + shift_abs
                && za.left[..window] == zp.left[..window]
                && za.left[window + shift_abs..] == zp.left[window..]
        } else {
            zp.left == za.left
                && zp.right.len() >= window
                && za.right.len() == zp.right.len() + shift_abs
                && za.right[..window] == zp.right[..window]
                && za.right[window + shift_abs..] == zp.right[window..]
        };
        if ready {
            break (zp, za);
        }
        pre += period;
        if pre > preperiod + period * (u64::try_from(window).unwrap_or(0) + 4) {
            return Err("translated cycler unnormalized zipper did not stabilize".to_owned());
        }
    };

    let k = tm.num_symbols;
    let (prefix_slice, init_tail_slice, emit_slice, fixed_side_slice) = if shift > 0 {
        (
            &z_pre.left[..window],
            &z_pre.left[window..],
            &z_after.left[window..window + shift_abs],
            &z_pre.right[..],
        )
    } else {
        (
            &z_pre.right[..window],
            &z_pre.right[window..],
            &z_after.right[window..window + shift_abs],
            &z_pre.left[..],
        )
    };

    let mut out = String::with_capacity(4096);
    emit_preamble(
        &mut out,
        tm,
        &format!("TranslatedCycler pre={pre} P={period} shift={shift} W={window}"),
    );
    emit_check_no_halt_helpers(&mut out);

    let _ = writeln!(
        out,
        "def emitBlock : List TMSym := {}",
        sym_list_lit(emit_slice, k)
    );
    let _ = writeln!(
        out,
        "def initTail : List TMSym := {}",
        sym_list_lit(init_tail_slice, k)
    );
    let _ = writeln!(out, "def makeCfg (tail : List TMSym) : TMConfig :=");
    if shift > 0 {
        let _ = writeln!(
            out,
            "  {{ state := ⟨{}, by decide⟩, left := {} ++ tail, head := {}, right := {}, halted := false }}",
            z_pre.state,
            sym_list_lit(prefix_slice, k),
            sym_lit(z_pre.head, k),
            sym_list_lit(fixed_side_slice, k),
        );
    } else {
        let _ = writeln!(
            out,
            "  {{ state := ⟨{}, by decide⟩, left := {}, head := {}, right := {} ++ tail, halted := false }}",
            z_pre.state,
            sym_list_lit(fixed_side_slice, k),
            sym_lit(z_pre.head, k),
            sym_list_lit(prefix_slice, k),
        );
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "def repeatBlock : Nat → List TMSym → List TMSym");
    let _ = writeln!(out, "  | 0, acc => acc");
    let _ = writeln!(out, "  | m + 1, acc => repeatBlock m (emitBlock ++ acc)");
    let _ = writeln!(out);

    emit_chunked_concrete(&mut out, tm, "pre", 0, pre, "tmInit", "(makeCfg initTail)")?;

    let _ = writeln!(
        out,
        "theorem period_step (tail : List TMSym) : tmIter {period} (makeCfg tail) = makeCfg (emitBlock ++ tail) := by rfl"
    );
    let _ = writeln!(
        out,
        "theorem period_no_halt (tail : List TMSym) : checkNoHalt {period} (makeCfg tail) = true := by rfl"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "theorem period_mul (m : Nat) (tail : List TMSym) :");
    let _ = writeln!(
        out,
        "    tmIter (m * {period}) (makeCfg tail) = makeCfg (repeatBlock m tail) := by"
    );
    let _ = writeln!(out, "  induction m generalizing tail with");
    let _ = writeln!(out, "  | zero => rfl");
    let _ = writeln!(out, "  | succ k ih =>");
    let _ = writeln!(
        out,
        "    rw [Nat.succ_mul, Nat.add_comm, tmIter_add, period_step]"
    );
    let _ = writeln!(out, "    exact ih (emitBlock ++ tail)");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem tm_never_halts : ∀ n : Nat, (tmRun n).halted = false := by"
    );
    let _ = writeln!(out, "  intro n");
    let _ = writeln!(out, "  cases Nat.lt_or_ge n {pre} with");
    let _ = writeln!(out, "  | inl hlt =>");
    let _ = writeln!(
        out,
        "    exact checkNoHalt_sound {pre} tmInit pre_no_halt n hlt"
    );
    let _ = writeln!(out, "  | inr hge =>");
    let _ = writeln!(out, "    have hpos : 0 < {period} := by decide");
    let _ = writeln!(out, "    let d := n - {pre}");
    let _ = writeln!(
        out,
        "    have hn : n = {pre} + ((d / {period}) * {period} + d % {period}) := by"
    );
    let _ = writeln!(
        out,
        "      have hdm : {period} * (d / {period}) + d % {period} = d := Nat.div_add_mod d {period}"
    );
    let _ = writeln!(out, "      rw [Nat.mul_comm (d / {period}) {period}, hdm]");
    let _ = writeln!(out, "      exact (Nat.add_sub_of_le hge).symm");
    let _ = writeln!(
        out,
        "    rw [tmRun, hn, tmIter_add, pre_reach, tmIter_add, period_mul]"
    );
    let _ = writeln!(
        out,
        "    exact checkNoHalt_sound {period} _ (period_no_halt _) (d % {period}) (Nat.mod_lt d hpos)"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "end BlindBB");
    Ok(out)
}

fn emit_dfa_fn(out: &mut String, name: &str, dfa: &[Vec<u16>], num_symbols: u8) {
    let n = dfa.len();
    let _ = writeln!(out, "def {name} (s : Fin {n}) (b : TMSym) : Fin {n} :=");
    if num_symbols == 2 {
        let _ = writeln!(out, "  match s.val, b with");
    } else {
        let _ = writeln!(out, "  match s.val, b.val with");
    }
    for (s, row) in dfa.iter().enumerate() {
        for (sym, &dst) in row.iter().enumerate() {
            let sym_pat = if num_symbols == 2 {
                if sym == 0 {
                    "false".to_owned()
                } else {
                    "true".to_owned()
                }
            } else {
                sym.to_string()
            };
            let _ = writeln!(out, "  | {s}, {sym_pat} => ⟨{dst}, by decide⟩");
        }
    }
    let _ = writeln!(out, "  | _, _ => ⟨0, by decide⟩");
    let _ = writeln!(out);
}

/// Emit `allowed` as a fast nested decision tree (`q` -> `h` -> `l` -> `r`) so kernel reduction
/// of `checkAll = true := by rfl` runs in O(1) per lookup.
fn emit_allowed_fn(out: &mut String, cert: &CtlCertificate) {
    let nl = cert.left_dfa.len();
    let nr = cert.right_dfa.len();
    let k = cert.num_symbols;

    // Group allowed tuples: (q, h) -> l -> Vec<r>
    let mut tree: BTreeMap<(u8, u8), BTreeMap<u16, Vec<u16>>> = BTreeMap::new();
    for &(q, l, h, r) in &cert.allowed {
        tree.entry((q, h))
            .or_default()
            .entry(l)
            .or_default()
            .push(r);
    }

    let _ = writeln!(
        out,
        "def allowed (q : TMState) (l : Fin {nl}) (h : TMSym) (r : Fin {nr}) : Bool :="
    );
    if k == 2 {
        let _ = writeln!(out, "  match q.val, h with");
    } else {
        let _ = writeln!(out, "  match q.val, h.val with");
    }
    for ((q, h), l_map) in &tree {
        let h_pat = if k == 2 {
            if *h == 0 {
                "false".to_owned()
            } else {
                "true".to_owned()
            }
        } else {
            h.to_string()
        };
        let _ = writeln!(out, "  | {q}, {h_pat} =>");
        let _ = writeln!(out, "    match l.val with");
        for (l, r_list) in l_map {
            let r_pats: Vec<String> = r_list.iter().map(ToString::to_string).collect();
            if r_pats.len() == 1 {
                let _ = writeln!(out, "    | {l} => r.val == {}", r_pats[0]);
            } else {
                let _ = writeln!(
                    out,
                    "    | {l} => match r.val with | {} => true | _ => false",
                    r_pats.join(" | ")
                );
            }
        }
        let _ = writeln!(out, "    | _ => false");
    }
    let _ = writeln!(out, "  | _, _ => false");
    let _ = writeln!(out);
}

/// Export a standalone Lean 4.37.0 proof for a micro-verified [`CtlCertificate`].
pub fn export_ctl_lean4(tm: &TuringMachine, cert: &CtlCertificate) -> Result<String, String> {
    if !verify_ctl_certificate(tm, cert) {
        return Err("CTL certificate failed independent micro-verification".to_owned());
    }

    let q = tm.num_states;
    let k = tm.num_symbols;
    let nl = cert.left_dfa.len();
    let nr = cert.right_dfa.len();
    let blank = sym_lit(0, k);

    let mut out = String::with_capacity(6144);
    emit_preamble(
        &mut out,
        tm,
        &format!(
            "CTL strategy={} b={} NL={nl} NR={nr} |allowed|={}",
            cert.strategy,
            cert.block_size,
            cert.allowed.len()
        ),
    );

    emit_dfa_fn(&mut out, "deltaL", &cert.left_dfa, k);
    emit_dfa_fn(&mut out, "deltaR", &cert.right_dfa, k);

    let _ = writeln!(out, "def evalL : List TMSym → Fin {nl}");
    let _ = writeln!(out, "  | [] => ⟨0, by decide⟩");
    let _ = writeln!(out, "  | b :: bs => deltaL (evalL bs) b");
    let _ = writeln!(out);
    let _ = writeln!(out, "def evalR : List TMSym → Fin {nr}");
    let _ = writeln!(out, "  | [] => ⟨0, by decide⟩");
    let _ = writeln!(out, "  | b :: bs => deltaR (evalR bs) b");
    let _ = writeln!(out);

    emit_allowed_fn(&mut out, cert);

    let _ = writeln!(out, "def inCTL (c : TMConfig) : Bool :=");
    let _ = writeln!(
        out,
        "  !c.halted && allowed c.state (evalL c.left) c.head (evalR c.right)"
    );
    let _ = writeln!(out);

    // Generic kernel-checked finite universal quantifiers (ZERO native_decide, ZERO axiom).
    let _ = writeln!(out, "def allFin (n : Nat) (p : Fin n → Bool) : Bool :=");
    let _ = writeln!(out, "  go n (Nat.le_refl n)");
    let _ = writeln!(out, "where");
    let _ = writeln!(out, "  go : (k : Nat) → k ≤ n → Bool");
    let _ = writeln!(out, "    | 0, _ => true");
    let _ = writeln!(
        out,
        "    | k + 1, hk => p ⟨k, hk⟩ && go k (Nat.le_of_succ_le hk)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem allFin_sound (n : Nat) (p : Fin n → Bool) (h : allFin n p = true) :"
    );
    let _ = writeln!(out, "    ∀ x : Fin n, p x = true := by");
    let _ = writeln!(
        out,
        "  have hgo : ∀ (k : Nat) (hk : k ≤ n), allFin.go n p k hk = true →"
    );
    let _ = writeln!(out, "      ∀ (x : Fin n), x.val < k → p x = true := by");
    let _ = writeln!(out, "    intro k");
    let _ = writeln!(out, "    induction k with");
    let _ = writeln!(
        out,
        "    | zero => intro _ _ x hx; exact absurd hx (Nat.not_lt_zero _)"
    );
    let _ = writeln!(out, "    | succ m ih =>");
    let _ = writeln!(out, "      intro hk hval x hx");
    let _ = writeln!(out, "      simp only [allFin.go, Bool.and_eq_true] at hval");
    let _ = writeln!(
        out,
        "      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with"
    );
    let _ = writeln!(
        out,
        "      | inl hlt => exact ih (Nat.le_of_succ_le hk) hval.2 x hlt"
    );
    let _ = writeln!(out, "      | inr heq =>");
    let _ = writeln!(out, "        have hxeq : x = ⟨m, hk⟩ := Fin.ext heq");
    let _ = writeln!(out, "        rw [hxeq]");
    let _ = writeln!(out, "        exact hval.1");
    let _ = writeln!(out, "  intro x");
    let _ = writeln!(out, "  exact hgo n (Nat.le_refl n) h x x.isLt");
    let _ = writeln!(out);

    if k == 2 {
        let _ = writeln!(
            out,
            "def allSym (p : TMSym → Bool) : Bool := p false && p true"
        );
        let _ = writeln!(
            out,
            "theorem allSym_sound (p : TMSym → Bool) (h : allSym p = true) : ∀ b, p b = true := by"
        );
        let _ = writeln!(out, "  simp only [allSym, Bool.and_eq_true] at h");
        let _ = writeln!(out, "  intro b; cases b");
        let _ = writeln!(out, "  · exact h.1");
        let _ = writeln!(out, "  · exact h.2");
    } else {
        let _ = writeln!(out, "def allSym (p : TMSym → Bool) : Bool := allFin {k} p");
        let _ = writeln!(
            out,
            "theorem allSym_sound (p : TMSym → Bool) (h : allSym p = true) : ∀ b, p b = true :="
        );
        let _ = writeln!(out, "  allFin_sound {k} p h");
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "def checkEntry (q : TMState) (l : Fin {nl}) (h : TMSym) (r : Fin {nr}) : Bool :="
    );
    let _ = writeln!(out, "  if !allowed q l h r then true");
    let _ = writeln!(out, "  else");
    let _ = writeln!(out, "    match stepAction q h with");
    let _ = writeln!(out, "    | none => false");
    let _ = writeln!(out, "    | some (w, Dir.L, ns) =>");
    let _ = writeln!(out, "      let r' := deltaR r w");
    let _ = writeln!(
        out,
        "      (if l.val == 0 then allowed ns ⟨0, by decide⟩ {blank} r' else true) &&"
    );
    let _ = writeln!(
        out,
        "      allFin {nl} (fun lp => allSym (fun b => if deltaL lp b == l then allowed ns lp b r' else true))"
    );
    let _ = writeln!(out, "    | some (w, Dir.R, ns) =>");
    let _ = writeln!(out, "      let l' := deltaL l w");
    let _ = writeln!(
        out,
        "      (if r.val == 0 then allowed ns l' {blank} ⟨0, by decide⟩ else true) &&"
    );
    let _ = writeln!(
        out,
        "      allFin {nr} (fun rp => allSym (fun b => if deltaR rp b == r then allowed ns l' b rp else true))"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "def checkAll : Bool :=");
    let _ = writeln!(
        out,
        "  allFin {q} (fun q => allFin {nl} (fun l => allSym (fun h => allFin {nr} (fun r => checkEntry q l h r))))"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "theorem checkAll_ok : checkAll = true := by rfl");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem init_in_ctl : inCTL (tmRun 0) = true := by rfl"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem ctl_closed : ∀ c : TMConfig, inCTL c = true → inCTL (tmStep c) = true ∧ (tmStep c).halted = false := by"
    );
    let _ = writeln!(out, "  intro c hc");
    let _ = writeln!(out, "  rcases c with ⟨q, l, hd, r, hal⟩");
    let _ = writeln!(
        out,
        "  simp only [inCTL, Bool.and_eq_true, Bool.not_eq_true'] at hc"
    );
    let _ = writeln!(out, "  rcases hc with ⟨hnh, hall⟩");
    let _ = writeln!(out, "  subst hnh");
    let _ = writeln!(out, "  have h1 := allFin_sound {q} _ checkAll_ok q");
    let _ = writeln!(out, "  have h2 := allFin_sound {nl} _ h1 (evalL l)");
    let _ = writeln!(out, "  have h3 := allSym_sound _ h2 hd");
    let _ = writeln!(out, "  have hen := allFin_sound {nr} _ h3 (evalR r)");
    let _ = writeln!(
        out,
        "  simp only [checkEntry, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hen"
    );
    let _ = writeln!(out, "  cases hsa : stepAction q hd with");
    let _ = writeln!(out, "  | none => simp [hsa] at hen");
    let _ = writeln!(out, "  | some act =>");
    let _ = writeln!(out, "    rcases act with ⟨w, d, ns⟩");
    let _ = writeln!(out, "    cases d with");
    let _ = writeln!(out, "    | L =>");
    let _ = writeln!(out, "      simp only [hsa, Bool.and_eq_true] at hen");
    let _ = writeln!(out, "      cases l with");
    let _ = writeln!(out, "      | nil =>");
    let _ = writeln!(out, "        have h0 := hen.1");
    let _ = writeln!(
        out,
        "        simp only [evalL, beq_self_eq_true, ↓reduceIte] at h0"
    );
    let _ = writeln!(
        out,
        "        simp only [tmStep, hsa, popTape, inCTL, evalL, evalR, Bool.not_false, Bool.true_and]"
    );
    let _ = writeln!(out, "        exact ⟨h0, trivial⟩");
    let _ = writeln!(out, "      | cons b bs =>");
    let _ = writeln!(
        out,
        "        have hp := allSym_sound _ (allFin_sound {nl} _ hen.2 (evalL bs)) b"
    );
    let _ = writeln!(
        out,
        "        simp only [evalL, beq_self_eq_true, ↓reduceIte] at hp"
    );
    let _ = writeln!(
        out,
        "        simp only [tmStep, hsa, popTape, inCTL, evalR, Bool.not_false, Bool.true_and]"
    );
    let _ = writeln!(out, "        exact ⟨hp, trivial⟩");
    let _ = writeln!(out, "    | R =>");
    let _ = writeln!(out, "      simp only [hsa, Bool.and_eq_true] at hen");
    let _ = writeln!(out, "      cases r with");
    let _ = writeln!(out, "      | nil =>");
    let _ = writeln!(out, "        have h0 := hen.1");
    let _ = writeln!(
        out,
        "        simp only [evalR, beq_self_eq_true, ↓reduceIte] at h0"
    );
    let _ = writeln!(
        out,
        "        simp only [tmStep, hsa, popTape, inCTL, evalL, evalR, Bool.not_false, Bool.true_and]"
    );
    let _ = writeln!(out, "        exact ⟨h0, trivial⟩");
    let _ = writeln!(out, "      | cons b bs =>");
    let _ = writeln!(
        out,
        "        have hp := allSym_sound _ (allFin_sound {nr} _ hen.2 (evalR bs)) b"
    );
    let _ = writeln!(
        out,
        "        simp only [evalR, beq_self_eq_true, ↓reduceIte] at hp"
    );
    let _ = writeln!(
        out,
        "        simp only [tmStep, hsa, popTape, inCTL, evalL, Bool.not_false, Bool.true_and]"
    );
    let _ = writeln!(out, "        exact ⟨hp, trivial⟩");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem tmRun_in_ctl (n : Nat) : inCTL (tmRun n) = true := by"
    );
    let _ = writeln!(out, "  induction n with");
    let _ = writeln!(out, "  | zero => exact init_in_ctl");
    let _ = writeln!(out, "  | succ k ih =>");
    let _ = writeln!(out, "    rw [tmRun, tmIter_succ_right]");
    let _ = writeln!(out, "    exact (ctl_closed (tmRun k) ih).1");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem tm_never_halts : ∀ n : Nat, (tmRun n).halted = false := by"
    );
    let _ = writeln!(out, "  intro n");
    let _ = writeln!(out, "  have h := tmRun_in_ctl n");
    let _ = writeln!(
        out,
        "  simp only [inCTL, Bool.and_eq_true, Bool.not_eq_true'] at h"
    );
    let _ = writeln!(out, "  exact h.1");
    let _ = writeln!(out);
    let _ = writeln!(out, "end BlindBB");
    Ok(out)
}
