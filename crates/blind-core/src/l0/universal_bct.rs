//! Wave 1 (v2.6.0): Ultra-Compact Guarded Native Bitwise Cyclic Tag (BCT) Universal `L0` Machine.
//!
//! Compiles a native Bitwise Cyclic Tag (Cook 2004 / Neary-Woods 2006) universal interpreter
//! directly into ONE fixed guarded `L0` TIPL program (`max_depth == 0`, `544` bits, `36` ops,
//! `19` vars, `26` guards) using:
//! - A single shared 4-op zero-shadow `divmod2(X -> T, rem -> B)` engine reused across
//!   program cursor `C`, data length mask `M = 2^L`, and data register `D`.
//! - Sentinel-via-`T == 0` cyclic program reload (`P -> X` in O(1) passes, consuming `B` inside
//!   `(qrel, B) -> (Rc, qd0)`).
//! - Merged `A`/`Rm` flag (disjoint by `F`), reducing total variable width to `19`.
//! - Split `Q0` (`Q0H` at op 0, `Q0T` at ops 33..35) with progressive-width block ordering
//!   `[Q0H, QRET, QREST, DIV, QD2, QREL, TRC, Q0T]`, achieving `544` bits while keeping every
//!   BCT step boundary cleanly observable at `(q0 == 1 && F == 0)`.

use crate::literal::step_ops_nat;
use crate::Pool;
use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::{lower_tree, CompactOp};
use smallvec::SmallVec;
use std::collections::HashMap;

/// Raw variable indices for the 19-variable Guarded Native BCT Universal `L0` machine.
pub const BCT_RAW_D: u32 = 0;
pub const BCT_RAW_M: u32 = 1;
pub const BCT_RAW_P: u32 = 2;
pub const BCT_RAW_C: u32 = 3;
pub const BCT_RAW_T: u32 = 4;
pub const BCT_RAW_X: u32 = 5;
pub const BCT_RAW_F: u32 = 6;
pub const BCT_RAW_A: u32 = 7;
pub const BCT_RAW_B: u32 = 8;
pub const BCT_RAW_RC: u32 = 9;
pub const BCT_RAW_Q0: u32 = 10;
pub const BCT_RAW_Q1: u32 = 11;
pub const BCT_RAW_Q2: u32 = 12;
pub const BCT_RAW_QREL: u32 = 13;
pub const BCT_RAW_QD0: u32 = 14;
pub const BCT_RAW_QD1: u32 = 15;
pub const BCT_RAW_QD2: u32 = 16;
pub const BCT_RAW_QRET: u32 = 17;
pub const BCT_RAW_QREST: u32 = 18;
pub const BCT_NUM_RAW_VARS: usize = 19;

/// Compiled Ultra-Compact Guarded Native BCT Universal `L0` Machine (`544` bits, `36` ops, `19` vars).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalBctL0 {
    pub ops: Vec<CompactOp>,
    pub width: usize,
    pub pid_dec: String,
    pub pid_bits: usize,
    pub ops_count: usize,
    pub guard_count: usize,
    /// Canonical variable index for each raw variable `0..19` (`BCT_RAW_*`).
    pub var_of: [usize; BCT_NUM_RAW_VARS],
}

/// Reference evaluation result for literal Bitwise Cyclic Tag (BCT) execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BctRefResult {
    pub final_data: String,
    pub pc: usize,
    pub steps: usize,
    pub halted: bool,
}

/// End-to-end execution result of `UniversalBctL0` inside Blind `L0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BctEvalResult {
    pub halted: bool,
    pub at_bct_boundary: bool,
    pub bct_steps_completed: usize,
    pub tipl_passes: usize,
    pub final_data: Option<String>,
    pub final_d: Nat,
    pub final_m: Nat,
    pub final_c: Nat,
    pub control_token_sum: Nat,
    pub pool_agreed: bool,
    pub exact_match: bool,
    pub reference: BctRefResult,
}

fn make_row(srcs: &[u32], guards: &[u32], tgts: &[u32]) -> Result<Row, String> {
    let row = Row::new(
        SmallVec::<[u32; 2]>::from_slice(srcs),
        SmallVec::<[u32; 2]>::from_slice(guards),
        SmallVec::<[u32; 2]>::from_slice(tgts),
    );
    row.validate_disjoint()
        .map_err(|e| format!("role clash in universal BCT op: {e}"))?;
    Ok(row)
}

/// Encode a nonempty BCT program bitstring (`'0'`/`'1'`) with leading sentinel `1`:
/// `P = 2^L + sum_{i=0}^{L-1} bit_i * 2^i`.
pub fn encode_bct_program(prog_bits: &str) -> Result<Nat, String> {
    if prog_bits.is_empty() {
        return Err("BCT program must be nonempty".into());
    }
    let mut acc = Nat::ZERO;
    let mut pow = Nat::ONE;
    for ch in prog_bits.chars() {
        match ch {
            '0' => {}
            '1' => acc = acc.add_ref(&pow),
            other => {
                return Err(format!(
                    "BCT program contains invalid char '{other}' (expected '0' or '1')"
                ));
            }
        }
        pow = pow.add_ref(&pow);
    }
    Ok(acc.add_ref(&pow))
}

/// Encode the BCT program suffix starting at `pc` (with leading sentinel `1`).
pub fn encode_bct_cursor(prog_bits: &str, pc: usize) -> Result<Nat, String> {
    if prog_bits.is_empty() {
        return Err("BCT program must be nonempty".into());
    }
    let idx = pc % prog_bits.len();
    encode_bct_program(&prog_bits[idx..])
}

/// Encode a binary BCT data string (head at index `0`) into `(D, M)` where
/// `D = sum_{i=0}^{L-1} b_i * 2^i` and `M = 2^L`.
pub fn encode_bct_data(data: &str) -> Result<(Nat, Nat), String> {
    let mut d = Nat::ZERO;
    let mut m = Nat::ONE;
    for ch in data.chars() {
        match ch {
            '0' => {}
            '1' => d = d.add_ref(&m),
            other => {
                return Err(format!(
                    "BCT data contains invalid char '{other}' (expected '0' or '1')"
                ));
            }
        }
        m = m.add_ref(&m);
    }
    Ok((d, m))
}

/// Decode `(D, M)` (`M = 2^L`) back into a binary BCT data string.
pub fn decode_bct_data(d: &Nat, m: &Nat) -> Result<String, String> {
    if m.is_zero() {
        return Err("M must be a positive power of 2 (got 0)".into());
    }
    let mut cur_m = m.clone();
    let mut len = 0usize;
    while cur_m != Nat::ONE {
        let (q, rem) = cur_m.div_rem_u64(2);
        if rem != 0 {
            return Err("M is not a power of 2".into());
        }
        cur_m = q;
        len += 1;
    }
    let mut cur_d = d.clone();
    let mut out = String::with_capacity(len);
    for _ in 0..len {
        let (q, rem) = cur_d.div_rem_u64(2);
        out.push(if rem == 1 { '1' } else { '0' });
        cur_d = q;
    }
    if !cur_d.is_zero() {
        return Err("D >= M in BCT data encoding".into());
    }
    Ok(out)
}

/// Translate a Cyclic Tag System production list into an equivalent BCT program string:
/// each CTS production `b_0 ... b_{r-1}` becomes `1 b_0 ... 1 b_{r-1} 0`.
pub fn compile_cts_to_bct(productions: &[&str]) -> Result<String, String> {
    if productions.is_empty() {
        return Err("CTS program must have at least one production".into());
    }
    let mut out = String::new();
    for (idx, prod) in productions.iter().enumerate() {
        for ch in prod.chars() {
            match ch {
                '0' | '1' => {
                    out.push('1');
                    out.push(ch);
                }
                other => {
                    return Err(format!(
                        "CTS production {idx} contains invalid char '{other}' (expected '0' or '1')"
                    ));
                }
            }
        }
        out.push('0');
    }
    Ok(out)
}

/// Literal reference interpreter for Bitwise Cyclic Tag (BCT).
pub fn eval_bct_ref(
    prog_bits: &str,
    init_data: &str,
    max_steps: usize,
) -> Result<BctRefResult, String> {
    let _ = encode_bct_program(prog_bits)?;
    let _ = encode_bct_data(init_data)?;
    let prog = prog_bits.as_bytes();
    let n = prog.len();
    let mut data: Vec<u8> = init_data.bytes().collect();
    let mut pc = 0usize;
    let mut steps = 0usize;
    while !data.is_empty() && steps < max_steps {
        let cmd = prog[pc];
        pc = (pc + 1) % n;
        if cmd == b'0' {
            data.remove(0);
        } else {
            let arg = prog[pc];
            pc = (pc + 1) % n;
            if data[0] == b'1' {
                data.push(arg);
            }
        }
        steps += 1;
    }
    let halted = data.is_empty();
    let final_data = String::from_utf8(data).map_err(|e| format!("utf8 error: {e}"))?;
    Ok(BctRefResult {
        final_data,
        pc,
        steps,
        halted,
    })
}

/// Build the 36-op, 19-var Ultra-Compact Guarded Native BCT Universal `L0` Machine (`544` bits).
pub fn build_universal_bct_l0() -> Result<UniversalBctL0, String> {
    let (d, m, p, c, t, x) = (
        BCT_RAW_D, BCT_RAW_M, BCT_RAW_P, BCT_RAW_C, BCT_RAW_T, BCT_RAW_X,
    );
    let (f, a, b, rc) = (BCT_RAW_F, BCT_RAW_A, BCT_RAW_B, BCT_RAW_RC);
    let (q0, q1, q2, qrel) = (BCT_RAW_Q0, BCT_RAW_Q1, BCT_RAW_Q2, BCT_RAW_QREL);
    let (qd0, qd1, qd2, qret, qrest) = (
        BCT_RAW_QD0,
        BCT_RAW_QD1,
        BCT_RAW_QD2,
        BCT_RAW_QRET,
        BCT_RAW_QREST,
    );

    // Semantically optimal progressive-width block order:
    // [Q0H(0), QRET(1..6), QREST(7..15), DIV(16..19), QD2(20..28), QREL(29..31), TRC(32), Q0T(33..35)]
    let rows = vec![
        // 0: Q0H — decrement M; if M was 1, token halts in q1 (M == 0)
        make_row(&[q0, m], &[], &[q1])?,
        // 1..6: QRET — dispatch fetched program bit B with expecting-arg flag F
        make_row(&[d], &[qret, f], &[x])?,
        make_row(&[qret, b], &[f], &[a, qd0])?,
        make_row(&[qret], &[f], &[qd0])?,
        make_row(&[qret, b], &[], &[f, q0])?,
        make_row(&[m], &[qret], &[x])?,
        make_row(&[qret], &[], &[a, qd0])?,
        // 7..15: QREST — O(1) restore D := 2*T + B (+ A*B*M), if B: M := 2*M
        make_row(&[t], &[qrest], &[d, x])?,
        make_row(&[x], &[qrest], &[d])?,
        make_row(&[m], &[b, a], &[d, x])?,
        make_row(&[a], &[qrest], &[])?,
        make_row(&[m], &[b], &[x])?,
        make_row(&[x], &[b], &[m, t])?,
        make_row(&[t], &[b], &[m])?,
        make_row(&[b], &[qrest], &[d])?,
        make_row(&[qrest], &[], &[q0])?,
        // 16..19: DIV — single shared zero-shadow divmod2(X -> T, rem -> B)
        make_row(&[qd0, x], &[], &[qd1])?,
        make_row(&[qd0], &[], &[qd2])?,
        make_row(&[qd1, x], &[], &[t, qd0])?,
        make_row(&[qd1], &[], &[b, qd2])?,
        // 20..28: QD2 — shared return dispatcher (Rc -> F -> A(Rm) -> default D-delete)
        make_row(&[qd2, rc], &[c], &[qret])?,
        make_row(&[qd2, rc], &[], &[qrel])?,
        make_row(&[qd2, f], &[], &[qrest])?,
        make_row(&[t], &[qd2, a], &[m])?,
        make_row(&[d], &[qd2, a], &[x])?,
        make_row(&[qd2, a], &[], &[qd0])?,
        make_row(&[t], &[qd2], &[d])?,
        make_row(&[b], &[qd2], &[])?,
        make_row(&[qd2], &[], &[q0])?,
        // 29..31: QREL — O(1) cyclic reload P -> X (preserving P), consuming sentinel B == 1
        make_row(&[p], &[qrel], &[x, t])?,
        make_row(&[t], &[qrel], &[p])?,
        make_row(&[qrel, b], &[], &[rc, qd0])?,
        // 32: TRC — stream quotient T -> C during divmod2(C)
        make_row(&[t], &[rc], &[c])?,
        // 33..35: Q0T — when M > 0 (original M >= 2), restore M, set Rc := 1, load C -> X -> qd0
        make_row(&[q1], &[m], &[rc, q2])?,
        make_row(&[c], &[q2], &[x])?,
        make_row(&[q2], &[], &[m, qd0])?,
    ];

    let nodes: Vec<Node> = rows.into_iter().map(Node::Ordinary).collect();
    let lim = Limits::l0();
    let (pid, order) = encode(&nodes, &lim).map_err(|e| format!("BCT L0 encode error: {e}"))?;
    let canon_nodes = decode(&pid, &lim, None).map_err(|e| format!("BCT L0 decode error: {e}"))?;
    let ir = lower_tree(&canon_nodes).map_err(|e| format!("BCT L0 lower error: {e}"))?;
    let ops = ir
        .flat_ops()
        .ok_or_else(|| "compiled BCT L0 must be flat".to_string())?
        .to_vec();

    let raw_to_canon: HashMap<u32, usize> = order
        .iter()
        .enumerate()
        .map(|(ci, &raw)| (raw, ci))
        .collect();
    let mut var_of = [0usize; BCT_NUM_RAW_VARS];
    for (raw, slot) in var_of.iter_mut().enumerate() {
        *slot = *raw_to_canon
            .get(&(raw as u32))
            .ok_or_else(|| format!("missing raw var {raw} in encoded BCT program"))?;
    }

    let guard_count: usize = ops.iter().map(|op| op.nguard as usize).sum();
    let ops_count = ops.len();
    Ok(UniversalBctL0 {
        ops,
        width: ir.width,
        pid_dec: pid.to_decimal_string(),
        pid_bits: pid.bit_len() as usize,
        ops_count,
        guard_count,
        var_of,
    })
}

impl UniversalBctL0 {
    /// Parse the canonical decimal PID into a `Nat`.
    pub fn pid(&self) -> Result<Nat, String> {
        Nat::from_decimal_str(&self.pid_dec).map_err(|e| format!("invalid BCT pid: {e}"))
    }

    /// Construct the initial TIPL state for running `prog_bits` on `init_data`.
    pub fn initial_state(&self, prog_bits: &str, init_data: &str) -> Result<Vec<Nat>, String> {
        let p = encode_bct_program(prog_bits)?;
        let (d, m) = encode_bct_data(init_data)?;
        let mut st = vec![Nat::ZERO; self.width];
        st[self.var_of[BCT_RAW_D as usize]] = d;
        st[self.var_of[BCT_RAW_M as usize]] = m;
        st[self.var_of[BCT_RAW_P as usize]] = p.clone();
        st[self.var_of[BCT_RAW_C as usize]] = p;
        st[self.var_of[BCT_RAW_Q0 as usize]] = Nat::ONE;
        Ok(st)
    }

    /// Sum of all 9 control-state tokens (`q0..qrest`), conserved at `1` at every pass boundary.
    #[must_use]
    pub fn control_token_sum(&self, state: &[Nat]) -> Nat {
        (BCT_RAW_Q0 as usize..=BCT_RAW_QREST as usize)
            .map(|r| &state[self.var_of[r]])
            .fold(Nat::ZERO, |acc, v| acc.add_ref(v))
    }

    /// Return whether the machine is in its halting fixed point (`q1 == 1 && M == 0`).
    #[must_use]
    pub fn is_halted(&self, state: &[Nat]) -> bool {
        state[self.var_of[BCT_RAW_Q1 as usize]] == Nat::ONE
            && state[self.var_of[BCT_RAW_M as usize]].is_zero()
    }

    /// Execute `(prog_bits, init_data)` for up to `max_bct_steps` BCT steps via literal
    /// `step_ops_nat` AND cross-check against `Pool::evaluate` + `eval_bct_ref`.
    pub fn eval_bct(
        &self,
        prog_bits: &str,
        init_data: &str,
        max_bct_steps: usize,
        max_passes: usize,
    ) -> Result<BctEvalResult, String> {
        let init_state = self.initial_state(prog_bits, init_data)?;
        let v_d = self.var_of[BCT_RAW_D as usize];
        let v_m = self.var_of[BCT_RAW_M as usize];
        let v_c = self.var_of[BCT_RAW_C as usize];
        let v_f = self.var_of[BCT_RAW_F as usize];
        let v_q0 = self.var_of[BCT_RAW_Q0 as usize];

        let mut state = init_state.clone();
        let mut passes = 0usize;
        let mut bct_steps = 0usize;
        let mut at_boundary = true;

        while passes < max_passes && !self.is_halted(&state) {
            if at_boundary
                && bct_steps >= max_bct_steps
                && !(state[v_d].is_zero() && state[v_m] == Nat::ONE)
            {
                break;
            }
            step_ops_nat(&self.ops, &mut state);
            passes += 1;
            if state[v_q0] == Nat::ONE && state[v_f].is_zero() {
                bct_steps += 1;
                at_boundary = true;
            } else {
                at_boundary = self.is_halted(&state);
            }
        }

        let halted = self.is_halted(&state);
        let control_token_sum = self.control_token_sum(&state);
        let final_d = state[v_d].clone();
        let final_m = state[v_m].clone();
        let final_c = state[v_c].clone();
        let reference = eval_bct_ref(prog_bits, init_data, bct_steps)?;

        let final_data = if halted {
            (final_d.is_zero() && final_m.is_zero()).then(String::new)
        } else if at_boundary {
            decode_bct_data(&final_d, &final_m).ok()
        } else {
            None
        };

        let pid = self.pid()?;
        let mut pool = Pool::default();
        let ir = pool
            .analyze(&pid, &Limits::l0(), None)
            .map_err(|e| format!("Pool::analyze error: {e}"))?;
        let pool_res = pool
            .evaluate(&ir, &init_state, &Nat::from_u64(passes as u64), None)
            .map_err(|e| format!("Pool::evaluate error: {e}"))?;
        let pool_agreed = pool_res.values == state;

        let cursor_matches = if reference.pc == 0 && !final_c.is_zero() {
            // Cursor at pc == 0 is either P (initial) or 1 (sentinel reloaded on next fetch).
            encode_bct_program(prog_bits).is_ok_and(|p| final_c == p) || final_c == Nat::ONE
        } else {
            encode_bct_cursor(prog_bits, reference.pc).is_ok_and(|exp_c| final_c == exp_c)
        };
        let regs_match = if halted {
            final_d.is_zero() && final_m.is_zero()
        } else {
            encode_bct_data(&reference.final_data)
                .is_ok_and(|(exp_d, exp_m)| final_d == exp_d && final_m == exp_m)
        };
        let exact_match = pool_agreed
            && at_boundary
            && control_token_sum == Nat::ONE
            && halted == reference.halted
            && final_data.as_deref() == Some(reference.final_data.as_str())
            && cursor_matches
            && regs_match;

        Ok(BctEvalResult {
            halted,
            at_bct_boundary: at_boundary,
            bct_steps_completed: bct_steps,
            tipl_passes: passes,
            final_data,
            final_d,
            final_m,
            final_c,
            control_token_sum,
            pool_agreed,
            exact_match,
            reference,
        })
    }
}

/// Convenience helper: build `UniversalBctL0` and evaluate `(prog_bits, init_data)` for up to
/// `max_bct_steps` BCT steps, cross-checked against `Pool::evaluate` and `eval_bct_ref`.
pub fn eval_universal_bct_l0(
    prog_bits: &str,
    init_data: &str,
    max_bct_steps: usize,
) -> Result<BctEvalResult, String> {
    let univ = build_universal_bct_l0()?;
    univ.eval_bct(prog_bits, init_data, max_bct_steps, 5_000_000)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l0::universal_cts::{compile_two_tag_to_cts, eval_cts_reference, TwoTagSystem};

    #[test]
    fn universal_bct_l0_metrics_and_canonical_roundtrip() {
        let mach = build_universal_bct_l0().unwrap();
        assert_eq!(mach.ops_count, 36);
        assert_eq!(mach.width, 19);
        assert_eq!(mach.guard_count, 26);
        assert_eq!(mach.pid_bits, 544);
        assert!(mach.pid_bits <= 560);
        assert!(mach.width <= 20);
        assert!(mach.ops_count <= 38);

        let pid = mach.pid().unwrap();
        let nodes = decode(&pid, &Limits::l0(), None).unwrap();
        let (re_pid, _) = encode(&nodes, &Limits::l0()).unwrap();
        assert_eq!(pid, re_pid);
    }

    #[test]
    fn universal_bct_l0_exact_parity_on_15_cases() {
        let mach = build_universal_bct_l0().unwrap();

        // 13 native BCT cases covering immediate halt, halting, non-halting bounded,
        // growth+shrink, cyclic reload, and mid-command wrap-around (`cmd=1` at last bit).
        let native_cases: &[(&str, &str, usize, bool)] = &[
            ("0", "", 10, true),
            ("0", "1", 50, true),
            ("0", "101", 50, true),
            ("0011", "1", 50, true),
            ("00111", "101", 25, false),
            ("101100", "110", 50, false),
            ("110010", "1011", 25, false),
            ("101100", "10", 50, true),
            ("11000", "101", 50, true),
            ("10101100", "1101", 30, true),
            ("11100", "1", 25, false),
            ("10", "1", 20, false),
            ("01", "11", 20, false),
        ];

        for &(prog, data, max_steps, expect_halt) in native_cases {
            let res = mach.eval_bct(prog, data, max_steps, 1_000_000).unwrap();
            assert!(
                res.pool_agreed && res.exact_match,
                "parity failed on ({prog}, {data}): {res:?}"
            );
            assert_eq!(res.halted, expect_halt, "halt mismatch on ({prog}, {data})");
            if !expect_halt {
                assert_eq!(res.bct_steps_completed, max_steps);
            }
        }

        // Case 14: CTS-encoded halting BCT program cross-checked against BOTH eval_bct_ref & eval_cts_reference.
        let cts_prods = ["10", ""];
        let bct_prog = compile_cts_to_bct(&cts_prods).unwrap();
        assert_eq!(bct_prog, "111000");
        let cts_ref = eval_cts_reference(&cts_prods, "110", 100).unwrap();
        assert!(cts_ref.halted);
        let bct_res = eval_universal_bct_l0(&bct_prog, "110", 100).unwrap();
        assert!(bct_res.pool_agreed && bct_res.exact_match && bct_res.halted);

        // Case 15: Cook 2-Tag -> CTS -> BCT end-to-end halting verification.
        let two_tag = TwoTagSystem {
            productions: vec![vec![1, 1], vec![]],
        };
        let (tt_cts, tt_init) = compile_two_tag_to_cts(&two_tag, &[0, 0, 0, 0]).unwrap();
        let tt_refs: Vec<&str> = tt_cts.iter().map(String::as_str).collect();
        let tt_bct = compile_cts_to_bct(&tt_refs).unwrap();
        let tt_cts_ref = eval_cts_reference(&tt_refs, &tt_init, 100).unwrap();
        assert!(tt_cts_ref.halted);
        let tt_bct_res = eval_universal_bct_l0(&tt_bct, &tt_init, 200).unwrap();
        assert!(tt_bct_res.pool_agreed && tt_bct_res.exact_match && tt_bct_res.halted);
    }

    #[test]
    fn universal_bct_halt_is_fixed_point_and_errors_rejected() {
        let mach = build_universal_bct_l0().unwrap();
        let mut st = mach.initial_state("0", "").unwrap();
        step_ops_nat(&mach.ops, &mut st);
        assert!(mach.is_halted(&st));
        let halted_snapshot = st.clone();
        step_ops_nat(&mach.ops, &mut st);
        assert_eq!(st, halted_snapshot);

        assert!(encode_bct_program("").is_err());
        assert!(encode_bct_program("102").is_err());
        assert!(encode_bct_data("01a").is_err());
        assert!(decode_bct_data(&Nat::ZERO, &Nat::ZERO).is_err());
        assert!(decode_bct_data(&Nat::ZERO, &Nat::from_u64(3)).is_err());
        assert!(decode_bct_data(&Nat::from_u64(4), &Nat::from_u64(4)).is_err());
        assert!(compile_cts_to_bct(&[]).is_err());
    }

    #[test]
    fn universal_bct_long_nonhalting_no_stack_overflow() {
        let res = eval_universal_bct_l0("11010", "1011", 5_000).unwrap();
        assert!(!res.halted);
        assert_eq!(res.bct_steps_completed, 5_000);
        assert!(res.at_bct_boundary);
        assert!(res.pool_agreed);
        assert!(res.exact_match);
    }
}
