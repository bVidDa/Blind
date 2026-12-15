//! Wave 4 (v2.7.0): Ultra-Compact 340-Bit Guarded Native Bitwise Cyclic Tag (BCT) Universal `L0` Machine.
//!
//! Compiles a native Bitwise Cyclic Tag (Cook 2004 / Neary-Woods 2006) universal interpreter
//! directly into ONE fixed guarded `L0` TIPL program (`max_depth == 0`, `340` bits in `L0`,
//! `347` bits in General Canonical `Limits()`, `24` ops, `12` vars, `8` deltas, `29` guards)
//! using:
//! - Head-bit split `(H, D, M)` data representation (`M = 0` for empty, else `H = bit_0`,
//!   `D = sum_{i=1}^{L-1} bit_i * 2^{i-1}`, `M = 2^{L-1}`), giving O(1) immediate fixed-point halt
//!   when `M == 0`.
//! - Shared 2-token (`u`, `p`) phase-interleaved `divmod2(X -> {C, M, D})` engine multiplexed by
//!   return flags `(rc, rm, rd)`.
//! - `P_reg = P - 1` cyclic reload trick (`[P] [p, rc] -> [X, rd]; [rd] [p] -> [P]`) that folds
//!   the first quotient step directly into `([X, p], [], [C, u])`.

use crate::literal::{step_ops_nat, try_step_ops_u64};
use crate::Pool;
use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::{lower_tree, CompactOp};
use smallvec::SmallVec;
use std::collections::HashMap;

/// Raw variable indices for the 12-variable 340-bit Guarded Native BCT Universal `L0` machine.
pub const BCT_RAW_D: u32 = 0;
pub const BCT_RAW_M: u32 = 1;
pub const BCT_RAW_H: u32 = 2;
pub const BCT_RAW_P: u32 = 3;
pub const BCT_RAW_C: u32 = 4;
pub const BCT_RAW_X: u32 = 5;
pub const BCT_RAW_F: u32 = 6;
pub const BCT_RAW_RC: u32 = 7;
pub const BCT_RAW_RM: u32 = 8;
pub const BCT_RAW_RD: u32 = 9;
pub const BCT_RAW_U: u32 = 10;
pub const BCT_RAW_P_TOK: u32 = 11;
pub const BCT_NUM_RAW_VARS: usize = 12;

/// Expected `L0` PID decimal for the 340-bit Universal BCT L0 champion.
pub const UNIVERSAL_BCT_L0_PID: &str =
    "1408056720194459493761159284197177399692697393089985652290716238455560487414236013681223495879550035923";

/// Compiled 340-bit Guarded Native BCT Universal `L0` Machine (`24` ops, `12` vars, `8` deltas, `29` guards).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalBctL0 {
    pub ops: Vec<CompactOp>,
    pub width: usize,
    pub pid_dec: String,
    pub pid_bits: usize,
    pub canonical_pid_dec: String,
    pub canonical_pid_bits: usize,
    pub ops_count: usize,
    pub delta_count: usize,
    pub guard_count: usize,
    /// Canonical variable index for each raw variable `0..12` (`BCT_RAW_*`).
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

/// Encode a binary BCT data string into `(H, D, M)` where empty -> `(0, 0, 0)` and
/// nonempty `b_0 b_1 ... b_{L-1}` -> `(b_0, sum_{i=0}^{L-2} b_{i+1} * 2^i, 2^{L-1})`.
pub fn encode_bct_data_hdm(data: &str) -> Result<(Nat, Nat, Nat), String> {
    if data.is_empty() {
        return Ok((Nat::ZERO, Nat::ZERO, Nat::ZERO));
    }
    let mut chars = data.chars();
    let h = match chars.next().unwrap() {
        '0' => Nat::ZERO,
        '1' => Nat::ONE,
        other => {
            return Err(format!(
                "BCT data contains invalid char '{other}' (expected '0' or '1')"
            ));
        }
    };
    let (d, m) = encode_bct_data(chars.as_str())?;
    Ok((h, d, m))
}

/// Decode `(H, D, M)` back into a binary BCT data string.
pub fn decode_bct_data_hdm(h: &Nat, d: &Nat, m: &Nat) -> Result<String, String> {
    if m.is_zero() {
        if !h.is_zero() || !d.is_zero() {
            return Err("non-zero H or D when M == 0 in HDM encoding".into());
        }
        return Ok(String::new());
    }
    let head = if h.is_zero() {
        '0'
    } else if *h == Nat::ONE {
        '1'
    } else {
        return Err("H must be 0 or 1 in HDM encoding".into());
    };
    let tail = decode_bct_data(d, m)?;
    let mut out = String::with_capacity(1 + tail.len());
    out.push(head);
    out.push_str(&tail);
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

/// Build the raw 24-op AST nodes for the 340-bit Universal BCT L0 champion.
pub(crate) fn universal_bct_l0_raw_nodes() -> Result<Vec<Node>, String> {
    let (d, m, h, p_reg, c, x) = (
        BCT_RAW_D, BCT_RAW_M, BCT_RAW_H, BCT_RAW_P, BCT_RAW_C, BCT_RAW_X,
    );
    let (f, rc, rm, rd, u, p) = (
        BCT_RAW_F,
        BCT_RAW_RC,
        BCT_RAW_RM,
        BCT_RAW_RD,
        BCT_RAW_U,
        BCT_RAW_P_TOK,
    );
    let rows = vec![
        // 0..5: APPEND (arg0 -> rd, arg1 -> (rd, rm); X temp)
        make_row(&[m], &[rm, h], &[d, x])?,
        make_row(&[m], &[rd, h], &[x])?,
        make_row(&[rm], &[rd], &[])?,
        make_row(&[x], &[rd, f], &[m, rm])?,
        make_row(&[rm], &[rd], &[m])?,
        make_row(&[rd, f], &[], &[p])?,
        // 6..12: DIV_B + D/M even/odd divmod2 handlers
        make_row(&[x, u], &[], &[p])?,
        make_row(&[u, rd], &[], &[p])?,
        make_row(&[x, p], &[rd], &[d, u])?,
        make_row(&[rd], &[p], &[h])?,
        make_row(&[d], &[u, rm], &[x])?,
        make_row(&[rm], &[u], &[rd])?,
        make_row(&[x, p], &[rm], &[m, u])?,
        // 13..16: C even-exit (arg=0 / cmd=0 DELETE)
        make_row(&[u, rc], &[f], &[rd])?,
        make_row(&[h], &[u], &[])?,
        make_row(&[m], &[u, rc], &[x])?,
        make_row(&[rc], &[u], &[rm])?,
        // 17..21: DIV_A(C) + C odd-exit + Q0
        make_row(&[x, p], &[], &[c, u])?,
        make_row(&[p, rc], &[c, f], &[rd, rm])?,
        make_row(&[rc], &[p, c], &[f])?,
        make_row(&[c], &[p, m], &[x])?,
        make_row(&[p], &[x], &[rc, u])?,
        // 22..23: RELOAD (P_reg = P - 1 -> X, rd; restore P)
        make_row(&[p_reg], &[p, rc], &[x, rd])?,
        make_row(&[rd], &[p], &[p_reg])?,
    ];
    Ok(rows.into_iter().map(Node::Ordinary).collect())
}

/// Build the 24-op, 12-var Ultra-Compact Guarded Native BCT Universal `L0` Machine
/// (`340` bits in `L0`, `347` bits in General Canonical `Limits()`).
pub fn build_universal_bct_l0() -> Result<UniversalBctL0, String> {
    let nodes = universal_bct_l0_raw_nodes()?;
    let lim = Limits::l0();
    let (pid, order) = encode(&nodes, &lim).map_err(|e| format!("BCT L0 encode error: {e}"))?;
    let (canon_pid, _) =
        encode(&nodes, &Limits::default()).map_err(|e| format!("BCT Canon encode error: {e}"))?;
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

    let delta_count = ops.iter().filter(|op| op.is_delta()).count();
    let guard_count: usize = ops.iter().map(|op| op.nguard as usize).sum();
    let ops_count = ops.len();
    Ok(UniversalBctL0 {
        ops,
        width: ir.width,
        pid_dec: pid.to_decimal_string(),
        pid_bits: pid.bit_len() as usize,
        canonical_pid_dec: canon_pid.to_decimal_string(),
        canonical_pid_bits: canon_pid.bit_len() as usize,
        ops_count,
        delta_count,
        guard_count,
        var_of,
    })
}

impl UniversalBctL0 {
    /// Parse the canonical `L0` decimal PID into a `Nat`.
    pub fn pid(&self) -> Result<Nat, String> {
        Nat::from_decimal_str(&self.pid_dec).map_err(|e| format!("invalid BCT pid: {e}"))
    }

    /// Construct the initial TIPL state for running `prog_bits` on `init_data`.
    pub fn initial_state(&self, prog_bits: &str, init_data: &str) -> Result<Vec<Nat>, String> {
        let p_val = encode_bct_program(prog_bits)?;
        let mut p_reg = p_val.clone();
        p_reg.sub_assign_ref(&Nat::ONE);
        let (h, d, m) = encode_bct_data_hdm(init_data)?;
        let mut st = vec![Nat::ZERO; self.width];
        st[self.var_of[BCT_RAW_D as usize]] = d;
        st[self.var_of[BCT_RAW_M as usize]] = m;
        st[self.var_of[BCT_RAW_H as usize]] = h;
        st[self.var_of[BCT_RAW_P as usize]] = p_reg;
        st[self.var_of[BCT_RAW_C as usize]] = p_val;
        st[self.var_of[BCT_RAW_P_TOK as usize]] = Nat::ONE;
        Ok(st)
    }

    /// Sum of the two phase control tokens (`u + p`), equal to `1` at every BCT step boundary
    /// and halting fixed point.
    #[must_use]
    pub fn control_token_sum(&self, state: &[Nat]) -> Nat {
        state[self.var_of[BCT_RAW_U as usize]].add_ref(&state[self.var_of[BCT_RAW_P_TOK as usize]])
    }

    /// Return whether the machine is in its halting fixed point (`M == 0`, `p == 1`, idle flags).
    #[must_use]
    pub fn is_halted(&self, state: &[Nat]) -> bool {
        state[self.var_of[BCT_RAW_P_TOK as usize]] == Nat::ONE
            && state[self.var_of[BCT_RAW_M as usize]].is_zero()
            && state[self.var_of[BCT_RAW_RC as usize]].is_zero()
            && state[self.var_of[BCT_RAW_RD as usize]].is_zero()
            && state[self.var_of[BCT_RAW_U as usize]].is_zero()
            && state[self.var_of[BCT_RAW_F as usize]].is_zero()
            && state[self.var_of[BCT_RAW_X as usize]].is_zero()
    }

    /// Return whether the machine is at an active BCT command-fetch boundary
    /// (`u == 1, rc == 1, F == 0, C == 0, X > 0, rm == 0, rd == 0, p == 0`).
    #[must_use]
    pub fn is_active_boundary(&self, state: &[Nat]) -> bool {
        state[self.var_of[BCT_RAW_U as usize]] == Nat::ONE
            && state[self.var_of[BCT_RAW_RC as usize]] == Nat::ONE
            && state[self.var_of[BCT_RAW_F as usize]].is_zero()
            && state[self.var_of[BCT_RAW_C as usize]].is_zero()
            && !state[self.var_of[BCT_RAW_X as usize]].is_zero()
            && state[self.var_of[BCT_RAW_RM as usize]].is_zero()
            && state[self.var_of[BCT_RAW_RD as usize]].is_zero()
            && state[self.var_of[BCT_RAW_P_TOK as usize]].is_zero()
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
        let v_h = self.var_of[BCT_RAW_H as usize];
        let v_c = self.var_of[BCT_RAW_C as usize];
        let v_x = self.var_of[BCT_RAW_X as usize];

        let mut state = init_state.clone();
        let mut passes = 0usize;
        let mut bct_steps = 0usize;
        let mut seen_step0 = self.is_halted(&state);
        let mut at_boundary = true;

        if self.width == BCT_NUM_RAW_VARS && state.iter().all(|v| v.to_u64().is_some()) {
            let mut u = [0u64; BCT_NUM_RAW_VARS];
            for (d, s) in u.iter_mut().zip(&state) {
                *d = s.to_u64().unwrap();
            }
            let vo = &self.var_of;
            let (vp, vrc, vrm, vrd, vu, vf) = (
                vo[BCT_RAW_P_TOK as usize],
                vo[BCT_RAW_RC as usize],
                vo[BCT_RAW_RM as usize],
                vo[BCT_RAW_RD as usize],
                vo[BCT_RAW_U as usize],
                vo[BCT_RAW_F as usize],
            );
            let halted_u = |s: &[u64; BCT_NUM_RAW_VARS]| {
                s[vp] == 1 && (s[v_m] | s[vrc] | s[vrd] | s[vu] | s[vf] | s[v_x]) == 0
            };
            let active_u = |s: &[u64; BCT_NUM_RAW_VARS]| {
                s[vu] == 1
                    && s[vrc] == 1
                    && s[v_x] != 0
                    && (s[vf] | s[v_c] | s[vrm] | s[vrd] | s[vp]) == 0
            };
            while passes < max_passes && !halted_u(&u) {
                if bct_steps >= max_bct_steps && (seen_step0 && at_boundary || max_bct_steps == 0) {
                    break;
                }
                let saved = u;
                if !try_step_ops_u64(&self.ops, &mut u) {
                    u = saved;
                    break;
                }
                passes += 1;
                if halted_u(&u) {
                    (bct_steps, at_boundary) = (bct_steps + 1, true);
                    break;
                }
                if active_u(&u) {
                    if !seen_step0 {
                        seen_step0 = true;
                    } else {
                        bct_steps += 1;
                    }
                    at_boundary = true;
                } else {
                    at_boundary = false;
                }
            }
            for (d, &s) in state.iter_mut().zip(&u) {
                *d = Nat::from_u64(s);
            }
        }

        while passes < max_passes && !self.is_halted(&state) {
            if bct_steps >= max_bct_steps && (seen_step0 && at_boundary || max_bct_steps == 0) {
                break;
            }
            step_ops_nat(&self.ops, &mut state);
            passes += 1;
            if self.is_halted(&state) {
                bct_steps += 1;
                at_boundary = true;
                break;
            }
            if self.is_active_boundary(&state) {
                if !seen_step0 {
                    seen_step0 = true;
                } else {
                    bct_steps += 1;
                }
                at_boundary = true;
            } else {
                at_boundary = false;
            }
        }

        let halted = self.is_halted(&state);
        let control_token_sum = self.control_token_sum(&state);
        let final_d = state[v_d].clone();
        let final_m = state[v_m].clone();
        let final_h = state[v_h].clone();
        let final_c = if self.is_active_boundary(&state) {
            state[v_x].clone()
        } else {
            state[v_c].clone()
        };
        let reference = eval_bct_ref(prog_bits, init_data, bct_steps)?;

        let final_data = if halted {
            (final_h.is_zero() && final_d.is_zero() && final_m.is_zero()).then(String::new)
        } else if at_boundary {
            decode_bct_data_hdm(&final_h, &final_d, &final_m).ok()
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
            encode_bct_program(prog_bits).is_ok_and(|p| final_c == p) || final_c == Nat::ONE
        } else {
            encode_bct_cursor(prog_bits, reference.pc).is_ok_and(|exp_c| final_c == exp_c)
        };
        let regs_match = encode_bct_data_hdm(&reference.final_data)
            .is_ok_and(|(eh, ed, em)| final_h == eh && final_d == ed && final_m == em);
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
    let max_passes = max_bct_steps.saturating_mul(2_000).max(5_000_000);
    univ.eval_bct(prog_bits, init_data, max_bct_steps, max_passes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l0::universal_cts::{compile_two_tag_to_cts, eval_cts_reference, TwoTagSystem};

    #[test]
    fn universal_bct_l0_metrics_and_canonical_roundtrip() {
        let mach = build_universal_bct_l0().unwrap();
        assert_eq!(mach.ops_count, 24);
        assert_eq!(mach.width, 12);
        assert_eq!(mach.delta_count, 8);
        assert_eq!(mach.guard_count, 29);
        assert_eq!(mach.pid_bits, 340);
        assert_eq!(mach.pid_dec, UNIVERSAL_BCT_L0_PID);
        assert_eq!(mach.canonical_pid_bits, 347);

        let pid = mach.pid().unwrap();
        let nodes = decode(&pid, &Limits::l0(), None).unwrap();
        let (re_pid, _) = encode(&nodes, &Limits::l0()).unwrap();
        assert_eq!(pid, re_pid);
    }

    #[test]
    fn universal_bct_l0_exact_parity_on_26_cases() {
        let mach = build_universal_bct_l0().unwrap();

        let cts1_prods = ["10", ""];
        let cts1_bct = compile_cts_to_bct(&cts1_prods).unwrap();
        assert_eq!(cts1_bct, "111000");
        assert!(eval_cts_reference(&cts1_prods, "110", 100).unwrap().halted);

        let cts2_prods = ["110", "01", ""];
        let cts2_bct = compile_cts_to_bct(&cts2_prods).unwrap();

        let two_tag = TwoTagSystem {
            productions: vec![vec![1, 1], vec![]],
        };
        let (tt_cts, tt_init) = compile_two_tag_to_cts(&two_tag, &[0, 0, 0, 0]).unwrap();
        let tt_refs: Vec<&str> = tt_cts.iter().map(String::as_str).collect();
        let tt_bct = compile_cts_to_bct(&tt_refs).unwrap();
        assert!(eval_cts_reference(&tt_refs, &tt_init, 100).unwrap().halted);

        // Full 26-case suite matching Round 1/2 reference verifier!
        let cases: Vec<(&str, &str, usize, bool)> = vec![
            ("0", "", 10, true),
            ("101", "", 10, true),
            ("0", "0", 50, true),
            ("0", "1", 50, true),
            ("0", "101", 50, true),
            ("010", "101", 50, true),
            ("100", "11", 50, true),
            ("11000", "101", 50, true),
            ("0011", "1", 50, true),
            ("101100", "10", 50, true),
            ("10101100", "1101", 40, true),
            ("11100", "01", 30, false),
            ("10110", "0101", 50, false),
            ("1", "0", 20, false),
            ("1", "1", 12, false),
            ("01", "11", 30, false),
            ("10", "1", 16, false),
            ("00111", "101", 30, false),
            ("101100", "110", 60, false),
            ("110010", "1011", 40, false),
            ("10110", "1", 60, false),
            ("11010", "1011", 100, false),
            (cts1_bct.as_str(), "110", 100, true),
            (cts2_bct.as_str(), "101", 80, false),
            (tt_bct.as_str(), tt_init.as_str(), 200, true),
            ("11010", "1011", 500, false),
        ];
        assert_eq!(cases.len(), 26);

        for (prog, data, max_steps, expect_halt) in cases {
            let res = mach.eval_bct(prog, data, max_steps, 5_000_000).unwrap();
            assert!(
                res.pool_agreed && res.exact_match,
                "parity failed on ({prog}, {data}): {res:?}"
            );
            assert_eq!(res.halted, expect_halt, "halt mismatch on ({prog}, {data})");
            if !expect_halt {
                assert_eq!(res.bct_steps_completed, max_steps);
            }
        }
    }

    #[test]
    fn universal_bct_halt_is_fixed_point_and_errors_rejected() {
        let mach = build_universal_bct_l0().unwrap();
        let mut st = mach.initial_state("0", "").unwrap();
        assert!(mach.is_halted(&st));
        let halted_snapshot = st.clone();
        step_ops_nat(&mach.ops, &mut st);
        assert_eq!(st, halted_snapshot);

        // Also check halting reached after deleting a single bit is a strict fixed point.
        let mut st1 = mach.initial_state("0", "1").unwrap();
        for _ in 0..10 {
            if mach.is_halted(&st1) {
                break;
            }
            step_ops_nat(&mach.ops, &mut st1);
        }
        assert!(mach.is_halted(&st1));
        let snap1 = st1.clone();
        step_ops_nat(&mach.ops, &mut st1);
        assert_eq!(st1, snap1);

        assert!(encode_bct_program("").is_err());
        assert!(encode_bct_program("102").is_err());
        assert!(encode_bct_data("01a").is_err());
        assert!(decode_bct_data(&Nat::ZERO, &Nat::ZERO).is_err());
        assert!(decode_bct_data(&Nat::ZERO, &Nat::from_u64(3)).is_err());
        assert!(decode_bct_data(&Nat::from_u64(4), &Nat::from_u64(4)).is_err());
        assert!(compile_cts_to_bct(&[]).is_err());
    }

    #[test]
    fn universal_bct_long_nonhalting_default_50k_no_stack_overflow() {
        let res = eval_universal_bct_l0("11010", "1011", 50_000).unwrap();
        assert!(!res.halted);
        assert_eq!(res.bct_steps_completed, 50_000);
        assert!(res.at_bct_boundary);
        assert!(res.pool_agreed);
        assert!(res.exact_match);
    }
}
