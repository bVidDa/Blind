//! Wave 74: Constructive Universal Guardless `L0` Record (`< 800` bits) via Fused-`JzDecInc`
//! Zero-Shadow Compilation of a 25-State, 6-Register Universal Cyclic Tag System (Cook 2004).
//!
//! 1. Macro-ISA `FusedL0Instr` (`Inc`, `JzDec`, `JzDecInc`, `JzDecIncZInc`, `Halt`) compiled by
//!    `compile_fused_l0` with zero-shadow forward jumps and inline self-loop shadow commits
//!    (`((sh_i,), (), (qi,))` emitted immediately after state `i`'s ops for `pid-tree-v1` locality).
//! 2. 25-state, 6-register (`D, M, P, C, T, B`) Universal Cyclic Tag System (`UniversalCtsMachine`)
//!    compiling to ONE fixed guardless `L0` program (`52` ops, `38` vars, `0` guards, `785` bits).
//! 3. Base-3 LSB-first CTS program encoder (`encode_cts_program`), binary data encoder
//!    (`encode_cts_data`), literal CTS reference interpreter (`eval_cts_reference`), Cook 2-Tag
//!    to Cyclic Tag compiler (`compile_two_tag_to_cts`), and literal `Pool` / `step_ops_nat`
//!    executor (`eval_universal_cts_l0`).

use crate::l0::universal_l0::CompiledL0Machine;
use crate::literal::step_ops_nat;
use crate::Pool;
use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::lower_tree;
use smallvec::SmallVec;
use std::collections::HashMap;

/// Macro-ISA instruction for zero-shadow fused guardless `L0` compilation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FusedL0Instr {
    /// Increment `reg` and jump to `next`: `((qi,), (), (r, nxt))` [1 op].
    Inc { reg: usize, next: usize },
    /// Zero-test decrement `reg`: `((r, qi), (), (tnz,))`; `((qi,), (), (z,))` [2 ops].
    JzDec {
        reg: usize,
        next_nz: usize,
        next_z: usize,
    },
    /// Fused decrement `reg` + increment `inc_reg` on nz: `((r, qi), (), (inc, tnz))`; `((qi,), (), (z,))` [2 ops].
    JzDecInc {
        reg: usize,
        inc_reg: usize,
        next_nz: usize,
        next_z: usize,
    },
    /// Fused decrement `reg` + `inc_reg` on nz, `z_inc_reg` on z [2 ops].
    JzDecIncZInc {
        reg: usize,
        inc_reg: usize,
        next_nz: usize,
        z_inc_reg: usize,
        next_z: usize,
    },
    /// Halting fixed-point state (0 TIPL ops emitted; control token stays in `q_halt`).
    Halt,
}

impl FusedL0Instr {
    /// Return whether state `state_idx` has any self-loop transition targeting itself.
    #[must_use]
    pub fn has_self_loop(self, state_idx: usize) -> bool {
        match self {
            Self::Inc { next, .. } => next == state_idx,
            Self::JzDec {
                next_nz, next_z, ..
            }
            | Self::JzDecInc {
                next_nz, next_z, ..
            }
            | Self::JzDecIncZInc {
                next_nz, next_z, ..
            } => next_nz == state_idx || next_z == state_idx,
            Self::Halt => false,
        }
    }
}

/// Reference evaluation result for literal `FusedL0Instr` execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FusedEvalResult {
    pub regs: Vec<Nat>,
    pub pc: usize,
    pub steps: usize,
    pub halted: bool,
}

/// Reference evaluation result for literal Cyclic Tag System execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtsEvalResult {
    pub final_data: String,
    pub prod_idx: usize,
    pub steps: usize,
    pub halted: bool,
}

/// End-to-end execution result of `UniversalCtsMachine` inside Blind `L0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalCtsEvalResult {
    pub halted: bool,
    pub at_cts_boundary: bool,
    pub cts_steps_completed: usize,
    pub tipl_passes: usize,
    pub final_regs: Vec<Nat>,
    pub final_data: Option<String>,
    pub control_token_sum: Nat,
    pub shadow_token_sum: Nat,
    pub pool_agreed: bool,
    pub exact_match: bool,
    pub reference: CtsEvalResult,
}

/// Constructive Universal Cyclic Tag System Guardless `L0` Machine (`785` bits).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalCtsMachine {
    pub program: Vec<FusedL0Instr>,
    pub num_regs: usize,
    pub halt_state: usize,
    pub compiled: CompiledL0Machine,
}

/// Register indices for the 6-register Universal Cyclic Tag System.
pub const CTS_REG_D: usize = 0;
pub const CTS_REG_M: usize = 1;
pub const CTS_REG_P: usize = 2;
pub const CTS_REG_C: usize = 3;
pub const CTS_REG_T: usize = 4;
pub const CTS_REG_B: usize = 5;
pub const CTS_HALT_STATE: usize = 21;

fn push_guardless_row(ops: &mut Vec<Row>, srcs: &[u32], tgts: &[u32]) -> Result<(), String> {
    let row = Row::new(
        SmallVec::<[u32; 2]>::from_slice(srcs),
        SmallVec::<[u32; 2]>::new(),
        SmallVec::<[u32; 2]>::from_slice(tgts),
    );
    row.validate_disjoint()
        .map_err(|e| format!("role clash in fused L0 compilation: {e}"))?;
    ops.push(row);
    Ok(())
}

/// Literal reference evaluator for any `FusedL0Instr` machine.
pub fn eval_fused_reference(
    program: &[FusedL0Instr],
    regs: &[Nat],
    max_steps: usize,
) -> Result<FusedEvalResult, String> {
    if program.is_empty() {
        return Err("fused program must be nonempty".into());
    }
    let (mut r, num_regs, mut pc, mut steps) = (regs.to_vec(), regs.len(), 0usize, 0usize);
    let check_reg = |reg: usize| -> Result<(), String> {
        (reg < num_regs)
            .then_some(())
            .ok_or_else(|| format!("register {reg} out of bounds {num_regs}"))
    };
    while steps < max_steps {
        let instr = *program
            .get(pc)
            .ok_or_else(|| format!("pc {pc} out of bounds {}", program.len()))?;
        match instr {
            FusedL0Instr::Halt => {
                return Ok(FusedEvalResult {
                    regs: r,
                    pc,
                    steps,
                    halted: true,
                });
            }
            FusedL0Instr::Inc { reg, next } => {
                check_reg(reg)?;
                r[reg] = r[reg].add_u64(1);
                pc = next;
            }
            FusedL0Instr::JzDec {
                reg,
                next_nz,
                next_z,
            } => {
                check_reg(reg)?;
                if let Some(dec) = r[reg].sub_u64_checked(1) {
                    r[reg] = dec;
                    pc = next_nz;
                } else {
                    pc = next_z;
                }
            }
            FusedL0Instr::JzDecInc {
                reg,
                inc_reg,
                next_nz,
                next_z,
            } => {
                check_reg(reg)?;
                check_reg(inc_reg)?;
                if let Some(dec) = r[reg].sub_u64_checked(1) {
                    r[reg] = dec;
                    r[inc_reg] = r[inc_reg].add_u64(1);
                    pc = next_nz;
                } else {
                    pc = next_z;
                }
            }
            FusedL0Instr::JzDecIncZInc {
                reg,
                inc_reg,
                next_nz,
                z_inc_reg,
                next_z,
            } => {
                check_reg(reg)?;
                check_reg(inc_reg)?;
                check_reg(z_inc_reg)?;
                if let Some(dec) = r[reg].sub_u64_checked(1) {
                    r[reg] = dec;
                    r[inc_reg] = r[inc_reg].add_u64(1);
                    pc = next_nz;
                } else {
                    r[z_inc_reg] = r[z_inc_reg].add_u64(1);
                    pc = next_z;
                }
            }
        }
        steps += 1;
    }
    let halted = matches!(program.get(pc), Some(FusedL0Instr::Halt));
    Ok(FusedEvalResult {
        regs: r,
        pc,
        steps,
        halted,
    })
}

/// Compile any `FusedL0Instr` program into a canonical guardless `L0` machine (`guard_count == 0`,
/// `max_depth == 0`) using zero-shadow direct jumps and inline self-loop shadow commits.
pub fn compile_fused_l0(
    num_regs: usize,
    program: &[FusedL0Instr],
) -> Result<CompiledL0Machine, String> {
    if num_regs == 0 {
        return Err("fused machine must have at least one register".into());
    }
    if program.is_empty() {
        return Err("fused program must be nonempty".into());
    }
    let n_states = program.len();
    let (mut has_non_halt, mut jumped_to, mut reg_used) =
        (false, vec![false; n_states], vec![false; num_regs]);

    let mut mark_reg = |idx: usize, r: usize| -> Result<(), String> {
        if r >= num_regs {
            return Err(format!("state {idx}: register {r} >= {num_regs}"));
        }
        reg_used[r] = true;
        Ok(())
    };
    let mut mark_jmp = |idx: usize, dst: usize| -> Result<(), String> {
        if dst >= n_states {
            return Err(format!("state {idx}: jump target {dst} >= {n_states}"));
        }
        jumped_to[dst] = true;
        Ok(())
    };

    for (idx, &instr) in program.iter().enumerate() {
        match instr {
            FusedL0Instr::Inc { reg, next } => {
                has_non_halt = true;
                mark_reg(idx, reg)?;
                mark_jmp(idx, next)?;
            }
            FusedL0Instr::JzDec {
                reg,
                next_nz,
                next_z,
            } => {
                has_non_halt = true;
                mark_reg(idx, reg)?;
                mark_jmp(idx, next_nz)?;
                mark_jmp(idx, next_z)?;
            }
            FusedL0Instr::JzDecInc {
                reg,
                inc_reg,
                next_nz,
                next_z,
            } => {
                if reg == inc_reg {
                    return Err(format!(
                        "state {idx}: reg and inc_reg must be distinct ({reg})"
                    ));
                }
                has_non_halt = true;
                mark_reg(idx, reg)?;
                mark_reg(idx, inc_reg)?;
                mark_jmp(idx, next_nz)?;
                mark_jmp(idx, next_z)?;
            }
            FusedL0Instr::JzDecIncZInc {
                reg,
                inc_reg,
                next_nz,
                z_inc_reg,
                next_z,
            } => {
                if reg == inc_reg {
                    return Err(format!(
                        "state {idx}: reg and inc_reg must be distinct ({reg})"
                    ));
                }
                has_non_halt = true;
                mark_reg(idx, reg)?;
                mark_reg(idx, inc_reg)?;
                mark_reg(idx, z_inc_reg)?;
                mark_jmp(idx, next_nz)?;
                mark_jmp(idx, next_z)?;
            }
            FusedL0Instr::Halt => {}
        }
    }
    if !has_non_halt {
        return Err("fused program must contain at least one non-Halt instruction".into());
    }
    let halt_states: Vec<usize> = program
        .iter()
        .enumerate()
        .filter_map(|(i, instr)| matches!(instr, FusedL0Instr::Halt).then_some(i))
        .collect();
    if halt_states.is_empty() {
        return Err("fused program must contain exactly one reachable Halt state (found 0)".into());
    }
    if halt_states.len() > 1 {
        return Err(format!(
            "fused program must contain exactly one Halt state (found {} at indices {:?}); merge multiple halts to a single Halt target",
            halt_states.len(),
            halt_states
        ));
    }
    let halt_state = halt_states[0];
    if !jumped_to[halt_state] {
        return Err(format!(
            "Halt state {halt_state} is unreachable (no jumps target it)"
        ));
    }
    for (r, &used) in reg_used.iter().enumerate() {
        if !used {
            return Err(format!(
                "register {r} is unreferenced; all 0..{num_regs} must appear"
            ));
        }
    }

    let reg_raw = |r: usize| r as u32;
    let state_raw = |s: usize| (num_regs + s) as u32;
    let mut next_raw = (num_regs + n_states) as u32;
    let mut shadow_raw: Vec<Option<u32>> = vec![None; n_states];
    for (i, &instr) in program.iter().enumerate() {
        if instr.has_self_loop(i) {
            shadow_raw[i] = Some(next_raw);
            next_raw += 1;
        }
    }

    let mut rows: Vec<Row> = Vec::with_capacity(n_states * 3);
    for (i, &instr) in program.iter().enumerate() {
        let qi = state_raw(i);
        let target_from_i = |dst: usize| -> u32 {
            if dst == i {
                shadow_raw[i].expect("self-loop state must have inline shadow")
            } else {
                state_raw(dst)
            }
        };
        match instr {
            FusedL0Instr::Inc { reg, next } => {
                push_guardless_row(&mut rows, &[qi], &[reg_raw(reg), target_from_i(next)])?;
            }
            FusedL0Instr::JzDec {
                reg,
                next_nz,
                next_z,
            } => {
                push_guardless_row(&mut rows, &[reg_raw(reg), qi], &[target_from_i(next_nz)])?;
                push_guardless_row(&mut rows, &[qi], &[target_from_i(next_z)])?;
            }
            FusedL0Instr::JzDecInc {
                reg,
                inc_reg,
                next_nz,
                next_z,
            } => {
                push_guardless_row(
                    &mut rows,
                    &[reg_raw(reg), qi],
                    &[reg_raw(inc_reg), target_from_i(next_nz)],
                )?;
                push_guardless_row(&mut rows, &[qi], &[target_from_i(next_z)])?;
            }
            FusedL0Instr::JzDecIncZInc {
                reg,
                inc_reg,
                next_nz,
                z_inc_reg,
                next_z,
            } => {
                push_guardless_row(
                    &mut rows,
                    &[reg_raw(reg), qi],
                    &[reg_raw(inc_reg), target_from_i(next_nz)],
                )?;
                push_guardless_row(
                    &mut rows,
                    &[qi],
                    &[reg_raw(z_inc_reg), target_from_i(next_z)],
                )?;
            }
            FusedL0Instr::Halt => {}
        }
        if let Some(sh_i) = shadow_raw[i] {
            push_guardless_row(&mut rows, &[sh_i], &[qi])?;
        }
    }

    let nodes: Vec<Node> = rows.into_iter().map(Node::Ordinary).collect();
    let lim = Limits::l0();
    let (pid, order) = encode(&nodes, &lim).map_err(|e| format!("L0 encode error: {e}"))?;
    let canon_nodes = decode(&pid, &lim, None).map_err(|e| format!("L0 decode error: {e}"))?;
    let ir = lower_tree(&canon_nodes).map_err(|e| format!("L0 lower error: {e}"))?;
    let ops = ir
        .flat_ops()
        .ok_or_else(|| "compiled fused L0 must be flat".to_string())?
        .to_vec();

    let raw_to_canon: HashMap<u32, usize> = order
        .iter()
        .enumerate()
        .map(|(ci, &raw)| (raw, ci))
        .collect();
    let map_raw = |raw: u32, kind: &str, id: usize| {
        raw_to_canon
            .get(&raw)
            .copied()
            .ok_or_else(|| format!("missing {kind} {id}"))
    };
    let reg_vars: Vec<usize> = (0..num_regs)
        .map(|r| map_raw(reg_raw(r), "reg", r))
        .collect::<Result<_, _>>()?;
    let state_vars: Vec<usize> = (0..n_states)
        .map(|s| map_raw(state_raw(s), "state", s))
        .collect::<Result<_, _>>()?;
    let shadow_vars: Vec<Option<usize>> = shadow_raw
        .iter()
        .map(|opt| opt.map(|raw| raw_to_canon[&raw]))
        .collect();
    let halt_var = state_vars[halt_state];
    let guard_count: usize = ops.iter().map(|op| op.nguard as usize).sum();
    if guard_count != 0 {
        return Err(format!("expected guard_count == 0, got {guard_count}"));
    }
    let ops_count = ops.len();
    Ok(CompiledL0Machine {
        ops,
        width: ir.width,
        pid_dec: pid.to_decimal_string(),
        pid_bits: pid.bit_len() as usize,
        reg_vars,
        state_vars,
        shadow_vars,
        halt_var,
        ops_count,
        guard_count,
    })
}

/// Build the 25-state, 6-register Universal Cyclic Tag System program (`D, M, P, C, T, B`).
#[must_use]
pub fn universal_cts_program() -> (usize, Vec<FusedL0Instr>) {
    const D: usize = CTS_REG_D;
    const M: usize = CTS_REG_M;
    const P: usize = CTS_REG_P;
    const C: usize = CTS_REG_C;
    const T: usize = CTS_REG_T;
    const B: usize = CTS_REG_B;
    const HALT: usize = CTS_HALT_STATE;

    let inc = |reg, next| FusedL0Instr::Inc { reg, next };
    let jzd = |reg, next_nz, next_z| FusedL0Instr::JzDec {
        reg,
        next_nz,
        next_z,
    };
    let jzdi = |reg, inc_reg, next_nz, next_z| FusedL0Instr::JzDecInc {
        reg,
        inc_reg,
        next_nz,
        next_z,
    };
    let jzdiz = |reg, inc_reg, next_nz, z_inc_reg, next_z| FusedL0Instr::JzDecIncZInc {
        reg,
        inc_reg,
        next_nz,
        z_inc_reg,
        next_z,
    };

    let program = vec![
        jzd(M, 1, 2),          // 0: divmod M by 2; odd M (M == 1, empty data) -> HALT(21)
        jzdi(M, T, 0, HALT),   // 1
        jzdi(T, M, 2, 3),      // 2
        jzd(D, 4, 5),          // 3: pop LSB of D into B (D := D / 2, B := D % 2)
        jzdiz(D, T, 3, B, 5),  // 4
        jzdi(T, D, 5, 6),      // 5
        jzd(C, 7, 9),          // 6: base-3 divmod 3 of C (0='0', 1='1', 2=end-of-prod)
        jzd(C, 8, 10),         // 7
        jzdi(C, T, 6, 11),     // 8
        jzdi(T, C, 9, 12),     // 9
        jzdi(T, C, 10, 13),    // 10
        jzdi(T, C, 22, 18),    // 11: if T==0 reload P->C at 18, else finish T->C at 22
        jzd(B, 16, 6),         // 12: conditional append '0' when B == 1
        jzd(B, 14, 6),         // 13: conditional append '1' when B == 1
        jzdi(M, D, 15, 17),    // 14: D += M, T := M
        inc(T, 14),            // 15
        jzdi(M, T, 16, 17),    // 16: T := M
        jzdiz(T, M, 24, B, 6), // 17: M := 2*T, restore B := 1 on exit
        jzdi(P, C, 19, 20),    // 18: reload C := P (preserving P via T)
        inc(T, 18),            // 19
        jzdi(T, P, 20, 23),    // 20
        FusedL0Instr::Halt,    // 21
        jzdi(T, C, 22, 23),    // 22: finish moving T -> C after non-final delimiter
        jzd(B, 0, 0),          // 23: clear B (<= 1 -> 0) and start next CTS step
        inc(M, 17),            // 24: second increment of M for doubling
    ];
    (6, program)
}

/// Encode a Cyclic Tag System production list (each string over `'0'`/`'1'`) into a single
/// base-3 LSB-first natural number `P` (`0` = `'0'`, `1` = `'1'`, `2` = end-of-production).
pub fn encode_cts_program(productions: &[&str]) -> Result<Nat, String> {
    if productions.is_empty() {
        return Err("CTS program must have at least one production".into());
    }
    let mut digits: Vec<u64> = Vec::new();
    for (p_idx, prod) in productions.iter().enumerate() {
        for ch in prod.chars() {
            match ch {
                '0' => digits.push(0),
                '1' => digits.push(1),
                other => {
                    return Err(format!(
                        "production {p_idx} contains invalid char '{other}' (expected '0' or '1')"
                    ));
                }
            }
        }
        digits.push(2);
    }
    let three = Nat::from_u64(3);
    let mut acc = Nat::ZERO;
    for &d in digits.iter().rev() {
        acc = acc.mul_ref(&three);
        if d > 0 {
            acc = acc.add_u64(d);
        }
    }
    Ok(acc)
}

/// Encode the remaining suffix of a CTS program starting at production index `prod_idx`.
pub fn encode_cts_cursor(productions: &[&str], prod_idx: usize) -> Result<Nat, String> {
    if productions.is_empty() {
        return Err("CTS program must have at least one production".into());
    }
    let idx = prod_idx % productions.len();
    encode_cts_program(&productions[idx..])
}

/// Encode a binary CTS data string (head at index `0`) into `(D, M)` where
/// `D = sum_{i=0}^{L-1} b_i * 2^i` and `M = 2^L`.
pub fn encode_cts_data(data: &str) -> Result<(Nat, Nat), String> {
    let mut d = Nat::ZERO;
    let mut m = Nat::ONE;
    for ch in data.chars() {
        match ch {
            '0' => {}
            '1' => d = d.add_ref(&m),
            other => {
                return Err(format!(
                    "CTS data contains invalid char '{other}' (expected '0' or '1')"
                ));
            }
        }
        m = m.add_ref(&m);
    }
    Ok((d, m))
}

/// Decode `(D, M)` (`M = 2^L`) back into the binary CTS data string.
pub fn decode_cts_data(d: &Nat, m: &Nat) -> Result<String, String> {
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
        return Err("D >= M in CTS data encoding".into());
    }
    Ok(out)
}

/// Literal reference interpreter for a Cyclic Tag System.
pub fn eval_cts_reference(
    productions: &[&str],
    init_data: &str,
    max_steps: usize,
) -> Result<CtsEvalResult, String> {
    let _ = encode_cts_program(productions)?;
    let _ = encode_cts_data(init_data)?;
    let mut data: Vec<u8> = init_data.bytes().collect();
    let mut prod_idx = 0usize;
    let mut steps = 0usize;
    while steps < max_steps {
        if data.is_empty() {
            return Ok(CtsEvalResult {
                final_data: String::new(),
                prod_idx,
                steps,
                halted: true,
            });
        }
        let head = data.remove(0);
        if head == b'1' {
            data.extend_from_slice(productions[prod_idx].as_bytes());
        }
        prod_idx = (prod_idx + 1) % productions.len();
        steps += 1;
    }
    let halted = data.is_empty();
    let final_data = String::from_utf8(data).map_err(|e| format!("utf8 error: {e}"))?;
    Ok(CtsEvalResult {
        final_data,
        prod_idx,
        steps,
        halted,
    })
}

/// A 2-Tag System (deletion number 2) over alphabet `0..productions.len()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoTagSystem {
    pub productions: Vec<Vec<usize>>,
}

/// Reference execution result for a 2-Tag System (halts when word becomes empty or length < 2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoTagEvalResult {
    pub final_word: Vec<usize>,
    pub steps: usize,
    pub halted: bool,
}

/// Literal reference evaluator for a 2-Tag System (halts on empty word or length 1, matching Cook's CTS embedding).
pub fn eval_two_tag_reference(
    sys: &TwoTagSystem,
    init_word: &[usize],
    max_steps: usize,
) -> Result<TwoTagEvalResult, String> {
    let k = sys.productions.len();
    if k == 0 {
        return Err("2-Tag alphabet must be nonempty".into());
    }
    if let Some((a, &sym)) = sys
        .productions
        .iter()
        .enumerate()
        .flat_map(|(a, p)| p.iter().map(move |s| (a, s)))
        .find(|&(_, &s)| s >= k)
    {
        return Err(format!(
            "2-Tag production {a} has out-of-range symbol {sym}"
        ));
    }
    if let Some(&sym) = init_word.iter().find(|&&s| s >= k) {
        return Err(format!("2-Tag init word has out-of-range symbol {sym}"));
    }
    let mut word = init_word.to_vec();
    let mut steps = 0usize;
    while steps < max_steps {
        if word.len() < 2 {
            return Ok(TwoTagEvalResult {
                final_word: word,
                steps,
                halted: true,
            });
        }
        let head = word[0];
        word.drain(0..2);
        word.extend_from_slice(&sys.productions[head]);
        steps += 1;
    }
    let halted = word.len() < 2;
    Ok(TwoTagEvalResult {
        final_word: word,
        steps,
        halted,
    })
}

/// Cook's (2004) binary one-hot translation from a parity-preserving 2-Tag System to a Cyclic Tag System.
///
/// Soundness precondition: Cook's `2k`-production CTS halts iff the encoded word becomes empty,
/// whereas a 2-Tag system halts whenever `word.len() < 2`. Therefore, for non-trivially halted
/// inputs (`init_word.len() >= 2`), this compiler enforces the exact parity-preservation
/// invariant (`init_word.len()` even and every production length even, or all productions empty)
/// so length-1 words with nonempty productions are provably unreachable.
pub fn compile_two_tag_to_cts(
    sys: &TwoTagSystem,
    init_word: &[usize],
) -> Result<(Vec<String>, String), String> {
    let k = sys.productions.len();
    if k == 0 {
        return Err("2-Tag alphabet must be nonempty".into());
    }
    let encode_word = |word: &[usize]| -> Result<String, String> {
        let mut out = String::with_capacity(word.len() * k);
        for &sym in word {
            if sym >= k {
                return Err(format!("2-Tag symbol {sym} out of range 0..{k}"));
            }
            for i in 0..k {
                out.push(if i == sym { '1' } else { '0' });
            }
        }
        Ok(out)
    };
    let mut cts_prods: Vec<String> = sys
        .productions
        .iter()
        .map(|p| encode_word(p))
        .collect::<Result<_, _>>()?;
    cts_prods.extend(core::iter::repeat_n(String::new(), k));

    // Validate symbols in `init_word`.
    let encoded_init = encode_word(init_word)?;
    if init_word.len() < 2 {
        // Already halted in 2-Tag at step 0 -> emit empty CTS data so CTS halts at step 0.
        return Ok((cts_prods, String::new()));
    }

    let has_nonempty_prod = sys.productions.iter().any(|p| !p.is_empty());
    let parity_safe = init_word.len().is_multiple_of(2)
        && sys.productions.iter().all(|p| p.len().is_multiple_of(2));
    // Any symbol that can appear after step 1 is either in `init_word[2..]` or emitted by a production.
    // If every such symbol has an empty production, any length-1 word reached after step >= 1
    // immediately drains to `""` in Cook's CTS and halts faithfully.
    let all_post_step1_symbols_empty_prod = init_word[2..]
        .iter()
        .chain(sys.productions.iter().flat_map(|p| p.iter()))
        .all(|&sym| sys.productions[sym].is_empty());
    if has_nonempty_prod && !parity_safe && !all_post_step1_symbols_empty_prod {
        return Err(
            "2-Tag system violates Cook's halt-preserving precondition \
             (odd init_word or odd production length with nonempty post-step-1 productions can halt \
             at length 1 in 2-Tag while looping in Cook's 2k-production CTS)"
                .into(),
        );
    }
    Ok((cts_prods, encoded_init))
}

impl UniversalCtsMachine {
    /// Construct initial TIPL state for running `productions` on `init_data`.
    pub fn initial_state_for_cts(
        &self,
        productions: &[&str],
        init_data: &str,
    ) -> Result<Vec<Nat>, String> {
        let p = encode_cts_program(productions)?;
        let (d, m) = encode_cts_data(init_data)?;
        let regs = vec![d, m, p.clone(), p, Nat::ZERO, Nat::ZERO];
        self.compiled.initial_state(&regs)
    }

    /// Execute a CTS program on this single fixed `PID` via literal `step_ops_nat` AND cross-check
    /// against `Pool::evaluate` + `eval_cts_reference`.
    pub fn eval_cts(
        &self,
        productions: &[&str],
        init_data: &str,
        max_passes: usize,
        max_cts_steps: usize,
    ) -> Result<UniversalCtsEvalResult, String> {
        let init_state = self.initial_state_for_cts(productions, init_data)?;
        let q_start = self.compiled.state_vars[0];
        let reg_d_var = self.compiled.reg_vars[CTS_REG_D];
        let reg_m_var = self.compiled.reg_vars[CTS_REG_M];
        let reg_t_var = self.compiled.reg_vars[CTS_REG_T];

        let mut state = init_state.clone();
        let mut passes = 0usize;
        let mut cts_steps_completed = 0usize;
        let mut at_cts_boundary = true;

        while passes < max_passes && !self.compiled.is_halted(&state) {
            if at_cts_boundary
                && cts_steps_completed >= max_cts_steps
                && !(state[reg_d_var].is_zero() && state[reg_m_var] == Nat::ONE)
            {
                break;
            }
            step_ops_nat(&self.compiled.ops, &mut state);
            passes += 1;
            // In `universal_cts_program`, `q_0` is entered either from `1 -> 0` (with `T >= 1`
            // during `divmod M by 2`) or from `23 -> 0` (with `T == 0` upon completing a CTS step).
            if state[q_start] == Nat::ONE && state[reg_t_var].is_zero() {
                cts_steps_completed += 1;
                at_cts_boundary = true;
            } else {
                at_cts_boundary = self.compiled.is_halted(&state);
            }
        }

        let halted = self.compiled.is_halted(&state);
        let control_token_sum = self.compiled.control_token_sum(&state);
        let shadow_token_sum = self.compiled.shadow_token_sum(&state);
        let final_regs = self.compiled.extract_regs(&state);
        let reference = eval_cts_reference(productions, init_data, cts_steps_completed)?;
        let final_data = if halted {
            (final_regs[CTS_REG_D].is_zero() && final_regs[CTS_REG_M].is_zero()).then(String::new)
        } else if at_cts_boundary {
            decode_cts_data(&final_regs[CTS_REG_D], &final_regs[CTS_REG_M]).ok()
        } else {
            None
        };

        // Cross-check through Pool::analyze + Pool::evaluate on the canonical PID.
        let pid = self.compiled.pid()?;
        let mut pool = Pool::default();
        let ir = pool
            .analyze(&pid, &Limits::l0(), None)
            .map_err(|e| format!("Pool::analyze error: {e}"))?;
        let pool_res = pool
            .evaluate(&ir, &init_state, &Nat::from_u64(passes as u64), None)
            .map_err(|e| format!("Pool::evaluate error: {e}"))?;
        let pool_agreed = pool_res.values == state;

        let cursor_matches = encode_cts_cursor(productions, reference.prod_idx)
            .is_ok_and(|exp_c| final_regs[CTS_REG_C] == exp_c);
        let regs_match = if halted {
            final_regs[CTS_REG_D].is_zero() && final_regs[CTS_REG_M].is_zero()
        } else {
            encode_cts_data(&reference.final_data).is_ok_and(|(exp_d, exp_m)| {
                final_regs[CTS_REG_D] == exp_d && final_regs[CTS_REG_M] == exp_m
            })
        };
        let exact_match = pool_agreed
            && at_cts_boundary
            && control_token_sum == Nat::ONE
            && shadow_token_sum.is_zero()
            && halted == reference.halted
            && final_data.as_deref() == Some(reference.final_data.as_str())
            && cursor_matches
            && regs_match;

        Ok(UniversalCtsEvalResult {
            halted,
            at_cts_boundary,
            cts_steps_completed,
            tipl_passes: passes,
            final_regs,
            final_data,
            control_token_sum,
            shadow_token_sum,
            pool_agreed,
            exact_match,
            reference,
        })
    }
}

/// Build the constructive Universal Cyclic Tag System Guardless `L0` Machine (`785` bits).
pub fn build_universal_cts_l0() -> Result<UniversalCtsMachine, String> {
    let (num_regs, program) = universal_cts_program();
    let compiled = compile_fused_l0(num_regs, &program)?;
    Ok(UniversalCtsMachine {
        program,
        num_regs,
        halt_state: CTS_HALT_STATE,
        compiled,
    })
}

/// Convenience helper: build `UniversalCtsMachine` and evaluate `(productions, init_data)` on its
/// canonical `PID` via `step_ops_nat` + `Pool::evaluate`, cross-checked against `eval_cts_reference`.
pub fn eval_universal_cts_l0(
    productions: &[&str],
    init_data: &str,
    max_passes: usize,
) -> Result<UniversalCtsEvalResult, String> {
    let univ = build_universal_cts_l0()?;
    univ.eval_cts(productions, init_data, max_passes, max_passes)
}

#[cfg(test)]
mod v241_soundness_tests {
    use super::*;

    #[test]
    fn two_tag_reference_halting_consistent_and_odd_cook_rejected() {
        let sys = TwoTagSystem {
            productions: vec![vec![1], vec![1, 1]],
        };
        let r1 = eval_two_tag_reference(&sys, &[0, 0], 1).unwrap();
        let r2 = eval_two_tag_reference(&sys, &[0, 0], 2).unwrap();
        assert!(r1.halted);
        assert!(r2.halted);
        assert_eq!(r1.final_word, vec![1]);
        assert_eq!(r1, r2);

        // Odd-length production with nonempty productions violates Cook parity precondition.
        assert!(compile_two_tag_to_cts(&sys, &[0, 0]).is_err());

        // Even-length 2-Tag system compiles and simulates faithfully.
        let even_sys = TwoTagSystem {
            productions: vec![vec![1, 1], vec![]],
        };
        let (cts_prods, init_bits) = compile_two_tag_to_cts(&even_sys, &[0, 0, 0, 0]).unwrap();
        let prod_refs: Vec<&str> = cts_prods.iter().map(String::as_str).collect();
        let res = eval_universal_cts_l0(&prod_refs, &init_bits, 500_000).unwrap();
        assert!(res.halted);
        assert!(res.at_cts_boundary);
        assert!(res.exact_match);
    }

    #[test]
    fn universal_cts_mid_operation_exact_match_is_false_and_multi_halt_rejected() {
        let mid = eval_universal_cts_l0(&["11"], "1", 1).unwrap();
        assert!(!mid.halted);
        assert!(!mid.at_cts_boundary);
        assert_eq!(mid.final_data, None);
        assert!(mid.pool_agreed);
        assert!(!mid.exact_match);

        let prog_two_halts = vec![
            FusedL0Instr::JzDec {
                reg: 0,
                next_nz: 1,
                next_z: 2,
            },
            FusedL0Instr::Halt,
            FusedL0Instr::Halt,
        ];
        assert!(compile_fused_l0(1, &prog_two_halts).is_err());
    }
}
