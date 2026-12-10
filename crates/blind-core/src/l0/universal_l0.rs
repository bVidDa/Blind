//! Constructive Guardless `L0` Turing-Completeness (`PID_universal(L0)` + Lean 4.36.0 Proof).
//!
//! 1. General Minsky Register Machine -> Guardless `L0` compiler (`compile_minsky_to_l0`):
//!    Uses double-buffered control tokens (`q_i -> nq_next`, followed by tail clock-commit
//!    `nq_k -> q_k`) so every TIPL `stepPass` simulates exact 1-to-1 lockstep Minsky steps,
//!    with zero guards (`guard_count == 0`), `max_depth == 0`, role-disjoint ops, and canonical
//!    `blind_codec::encode(&nodes, &Limits::l0())` `PID`.
//! 2. Constructive Universal Guardless `L0` Machine (`build_universal_l0`):
//!    Compiles a complete, Turing-complete Universal FRACTRAN Interpreter (Conway 1987) into ONE
//!    single fixed guardless `L0` program `PID_universal(L0)` with arbitrary-program encoder
//!    `encode_fractran_program` / `encode_subprogram`.
//! 3. Standalone Zero-`axiom`, Zero-`sorry`, Zero-Mathlib Lean 4.36.0 Proof Exporter
//!    (`export_lean4_jzdec_soundness`): proves `inc_gadget_sound`, `jzdec_zero_sound`,
//!    `jzdec_succ_sound`, `jzdec_inactive_sound`, `control_token_conserved`,
//!    `stepPass_simulates_minsky`, and `runSteps_simulates_minsky`.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use core::fmt::Write;
use smallvec::SmallVec;
use std::collections::HashMap;
use std::sync::Arc;

/// A single instruction of a Minsky Register Machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MinskyInstr {
    /// Increment register `reg` by 1 and jump to state `next`.
    Inc { reg: usize, next: usize },
    /// If `reg > 0`, decrement `reg` by 1 and jump to `next_nz`; else jump to `next_z`.
    JzDec { reg: usize, next_nz: usize, next_z: usize },
    /// Halting fixed-point state (0 TIPL ops emitted; control token stays in `q_halt`).
    Halt,
}

/// Reference evaluation result for literal Minsky machine execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinskyEvalResult {
    pub regs: Vec<Nat>,
    pub pc: usize,
    pub steps: usize,
    pub halted: bool,
}

/// A Minsky Register Machine compiled into canonical guardless `L0` TIPL ops.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledL0Machine {
    pub ops: Vec<CompactOp>,
    pub width: usize,
    pub pid_dec: String,
    pub pid_bits: usize,
    pub reg_vars: Vec<usize>,
    pub state_vars: Vec<usize>,
    pub shadow_vars: Vec<Option<usize>>,
    pub halt_var: usize,
    pub ops_count: usize,
    pub guard_count: usize,
}

impl CompiledL0Machine {
    /// Parse the canonical decimal PID into a `Nat`.
    pub fn pid(&self) -> Result<Nat, String> {
        Nat::from_decimal_str(&self.pid_dec).map_err(|e| format!("invalid compiled pid: {e}"))
    }

    /// Build a flat `RegionIr` directly from the canonical guardless `L0` ops.
    #[must_use]
    pub fn to_region_ir(&self) -> Arc<RegionIr> {
        region_from_flat_ops(self.ops.clone(), self.width)
    }

    /// Construct the initial TIPL state for the given register values at `pc = 0`.
    pub fn initial_state(&self, reg_values: &[Nat]) -> Result<Vec<Nat>, String> {
        if reg_values.len() != self.reg_vars.len() {
            return Err(format!(
                "expected {} register values, got {}",
                self.reg_vars.len(),
                reg_values.len()
            ));
        }
        let mut st = vec![Nat::ZERO; self.width];
        for (r, val) in reg_values.iter().enumerate() {
            st[self.reg_vars[r]] = val.clone();
        }
        st[self.state_vars[0]] = Nat::ONE;
        Ok(st)
    }

    /// Extract the Minsky register values from a TIPL state vector.
    #[must_use]
    pub fn extract_regs(&self, state: &[Nat]) -> Vec<Nat> {
        self.reg_vars
            .iter()
            .map(|&v| state.get(v).cloned().unwrap_or(Nat::ZERO))
            .collect()
    }

    /// Sum of all active control tokens `q_0 + ... + q_{S-1}` (always `1` at pass boundaries).
    #[must_use]
    pub fn control_token_sum(&self, state: &[Nat]) -> Nat {
        self.state_vars
            .iter()
            .filter_map(|&v| state.get(v))
            .fold(Nat::ZERO, |acc, val| acc.add_ref(val))
    }

    /// Sum of all shadow control tokens `nq_k` (always `0` at pass boundaries).
    #[must_use]
    pub fn shadow_token_sum(&self, state: &[Nat]) -> Nat {
        self.shadow_vars
            .iter()
            .flatten()
            .filter_map(|&v| state.get(v))
            .fold(Nat::ZERO, |acc, val| acc.add_ref(val))
    }

    /// Check whether the machine has reached the halting fixed point (`q_halt == 1`).
    #[must_use]
    pub fn is_halted(&self, state: &[Nat]) -> bool {
        state.get(self.halt_var).is_some_and(|v| *v == Nat::ONE)
    }
}

/// Literal reference evaluator for a Minsky Register Machine.
pub fn eval_minsky_reference(
    program: &[MinskyInstr],
    regs: &[Nat],
    max_steps: usize,
) -> Result<MinskyEvalResult, String> {
    if program.is_empty() {
        return Err("minsky program must be nonempty".into());
    }
    let (mut r, num_regs, mut pc, mut steps) = (regs.to_vec(), regs.len(), 0usize, 0usize);
    while steps < max_steps {
        let instr = *program
            .get(pc)
            .ok_or_else(|| format!("pc {pc} out of bounds {}", program.len()))?;
        match instr {
            MinskyInstr::Halt => {
                return Ok(MinskyEvalResult { regs: r, pc, steps, halted: true });
            }
            MinskyInstr::Inc { reg, next } => {
                let slot = r
                    .get_mut(reg)
                    .ok_or_else(|| format!("register {reg} out of bounds {num_regs}"))?;
                *slot = slot.add_u64(1);
                pc = next;
                steps += 1;
            }
            MinskyInstr::JzDec { reg, next_nz, next_z } => {
                let slot = r
                    .get_mut(reg)
                    .ok_or_else(|| format!("register {reg} out of bounds {num_regs}"))?;
                if let Some(dec) = slot.sub_u64_checked(1) {
                    *slot = dec;
                    pc = next_nz;
                } else {
                    pc = next_z;
                }
                steps += 1;
            }
        }
    }
    let halted = matches!(program.get(pc), Some(MinskyInstr::Halt));
    Ok(MinskyEvalResult { regs: r, pc, steps, halted })
}

fn push_guardless_row(ops: &mut Vec<Row>, srcs: &[u32], tgts: &[u32]) -> Result<(), String> {
    let row = Row::new(
        SmallVec::<[u32; 2]>::from_slice(srcs),
        SmallVec::<[u32; 2]>::new(),
        SmallVec::<[u32; 2]>::from_slice(tgts),
    );
    row.validate_disjoint()
        .map_err(|e| format!("role clash in guardless L0 compilation: {e}"))?;
    ops.push(row);
    Ok(())
}

/// Compile any Minsky Register Machine into a canonical guardless `L0` program (`guard_count == 0`,
/// `max_depth == 0`) with exact 1-pass-per-instruction lockstep double-buffered control tokens.
pub fn compile_minsky_to_l0(
    num_regs: usize,
    program: &[MinskyInstr],
) -> Result<CompiledL0Machine, String> {
    if num_regs == 0 {
        return Err("minsky machine must have at least one register".into());
    }
    if program.is_empty() {
        return Err("minsky program must be nonempty".into());
    }
    let n_states = program.len();
    let (mut has_non_halt, mut jumped_to, mut reg_used) =
        (false, vec![false; n_states], vec![false; num_regs]);

    for (idx, &instr) in program.iter().enumerate() {
        match instr {
            MinskyInstr::Inc { reg, next } => {
                if reg >= num_regs || next >= n_states {
                    return Err(format!("state {idx}: invalid Inc({reg}, {next})"));
                }
                has_non_halt = true;
                reg_used[reg] = true;
                jumped_to[next] = true;
            }
            MinskyInstr::JzDec { reg, next_nz, next_z } => {
                if reg >= num_regs || next_nz >= n_states || next_z >= n_states {
                    return Err(format!("state {idx}: invalid JzDec({reg}, {next_nz}, {next_z})"));
                }
                has_non_halt = true;
                reg_used[reg] = true;
                jumped_to[next_nz] = true;
                jumped_to[next_z] = true;
            }
            MinskyInstr::Halt => {}
        }
    }
    if !has_non_halt {
        return Err("minsky program must contain at least one non-Halt instruction".into());
    }
    let halt_state = program
        .iter()
        .enumerate()
        .position(|(i, instr)| matches!(instr, MinskyInstr::Halt) && jumped_to[i])
        .ok_or_else(|| "minsky program must contain at least one reachable Halt state".to_string())?;
    for (r, &used) in reg_used.iter().enumerate() {
        if !used {
            return Err(format!("register {r} is unreferenced; all 0..{num_regs} must appear"));
        }
    }
    for (s, &instr) in program.iter().enumerate() {
        if matches!(instr, MinskyInstr::Halt) && !jumped_to[s] {
            return Err(format!("Halt state {s} is unreachable (no jumps target it)"));
        }
    }

    // Raw vars: 0..R = regs, R..R+S = active control tokens q_i, R+S.. = shadow tokens nq_k.
    let reg_raw = |r: usize| r as u32;
    let state_raw = |s: usize| (num_regs + s) as u32;
    let mut next_raw = (num_regs + n_states) as u32;
    let mut shadow_raw: Vec<Option<u32>> = vec![None; n_states];
    for s in 0..n_states {
        if jumped_to[s] && !matches!(program[s], MinskyInstr::Halt) {
            shadow_raw[s] = Some(next_raw);
            next_raw += 1;
        }
    }
    let target_var = |s: usize| shadow_raw[s].unwrap_or_else(|| state_raw(s));

    let mut rows: Vec<Row> = Vec::with_capacity(n_states * 3);
    // Phase 1: Instruction dispatch (reads q_i, writes nq_next or q_halt).
    for (i, &instr) in program.iter().enumerate() {
        let qi = state_raw(i);
        match instr {
            MinskyInstr::Inc { reg, next } => {
                push_guardless_row(&mut rows, &[qi], &[reg_raw(reg), target_var(next)])?;
            }
            MinskyInstr::JzDec { reg, next_nz, next_z } => {
                push_guardless_row(&mut rows, &[reg_raw(reg), qi], &[target_var(next_nz)])?;
                push_guardless_row(&mut rows, &[qi], &[target_var(next_z)])?;
            }
            MinskyInstr::Halt => {}
        }
    }
    // Phase 2: Clock commit (copies nq_k -> q_k for every jumped-to non-Halt state k).
    for (k, &nq_opt) in shadow_raw.iter().enumerate() {
        if let Some(nq) = nq_opt {
            push_guardless_row(&mut rows, &[nq], &[state_raw(k)])?;
        }
    }

    let nodes: Vec<Node> = rows.into_iter().map(Node::Ordinary).collect();
    let lim = Limits::l0();
    let (pid, order) = encode(&nodes, &lim).map_err(|e| format!("L0 encode error: {e}"))?;
    let canon_nodes = decode(&pid, &lim, None).map_err(|e| format!("L0 decode error: {e}"))?;
    let ir = lower_tree(&canon_nodes).map_err(|e| format!("L0 lower error: {e}"))?;
    let ops = ir
        .flat_ops()
        .ok_or_else(|| "compiled L0 program must be flat".to_string())?
        .to_vec();

    let raw_to_canon: HashMap<u32, usize> =
        order.iter().enumerate().map(|(ci, &raw)| (raw, ci)).collect();
    let reg_vars: Vec<usize> = (0..num_regs)
        .map(|r| raw_to_canon.get(&reg_raw(r)).copied().ok_or_else(|| format!("missing reg {r}")))
        .collect::<Result<_, _>>()?;
    let state_vars: Vec<usize> = (0..n_states)
        .map(|s| raw_to_canon.get(&state_raw(s)).copied().ok_or_else(|| format!("missing state {s}")))
        .collect::<Result<_, _>>()?;
    let shadow_vars: Vec<Option<usize>> =
        shadow_raw.iter().map(|opt| opt.map(|raw| raw_to_canon[&raw])).collect();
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

/// Concrete 2-counter Minsky machine: doubles `r0` into `r1` (`r1_out = r1_in + 2 * r0_in`).
#[must_use]
pub fn minsky_double_machine() -> (usize, Vec<MinskyInstr>) {
    use MinskyInstr::{Halt, Inc, JzDec};
    (
        2,
        vec![
            JzDec { reg: 0, next_nz: 1, next_z: 3 },
            Inc { reg: 1, next: 2 },
            Inc { reg: 1, next: 0 },
            Halt,
        ],
    )
}

/// Concrete 2-counter Minsky machine: adds `r0` into `r1` (`r1_out = r1_in + r0_in`).
#[must_use]
pub fn minsky_add_machine() -> (usize, Vec<MinskyInstr>) {
    use MinskyInstr::{Halt, Inc, JzDec};
    (2, vec![JzDec { reg: 0, next_nz: 1, next_z: 2 }, Inc { reg: 1, next: 0 }, Halt])
}

/// Constructive Universal Guardless `L0` Machine (`PID_universal(L0)`).
///
/// Compiles a complete, Turing-complete Universal FRACTRAN Interpreter into ONE single fixed
/// guardless `L0` program (`guard_count == 0`, `max_depth == 0`). Arbitrary FRACTRAN programs
/// `[(num_i, den_i)]` are encoded into `program_reg` (`R1 = P`), with state integer in `state_reg`
/// (`R0 = N`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalL0Machine {
    pub program: Vec<MinskyInstr>,
    pub num_regs: usize,
    pub compiled: CompiledL0Machine,
    pub state_reg: usize,
    pub program_reg: usize,
}

impl UniversalL0Machine {
    /// Construct initial TIPL state for running `encoded_program` on initial FRACTRAN integer `init_n`.
    pub fn initial_state_for_program(
        &self,
        encoded_program: &Nat,
        init_n: &Nat,
    ) -> Result<Vec<Nat>, String> {
        let mut regs = vec![Nat::ZERO; self.num_regs];
        regs[self.state_reg] = init_n.clone();
        regs[self.program_reg] = encoded_program.clone();
        self.compiled.initial_state(&regs)
    }

    /// Extract the final FRACTRAN state integer `N` from a halted TIPL state vector.
    #[must_use]
    pub fn extract_output_n(&self, state: &[Nat]) -> Nat {
        state.get(self.compiled.reg_vars[self.state_reg]).cloned().unwrap_or(Nat::ZERO)
    }
}

/// Encode an arbitrary FRACTRAN program `[(num_1, den_1), ..., (num_k, den_k)]` (`num_i, den_i >= 1`)
/// into a single natural number `P` for `UniversalL0Machine` (LSB-first unary-delimited bitstream:
/// `(den_i - 1)` zeros + `1`, then `(num_i - 1)` zeros + `1`; `P == 0` marks end-of-program).
pub fn encode_fractran_program(fractions: &[(u64, u64)]) -> Result<Nat, String> {
    let mut bits: Vec<bool> = Vec::new();
    for (idx, &(num, den)) in fractions.iter().enumerate() {
        if num == 0 || den == 0 {
            return Err(format!("fraction {idx} ({num}/{den}) must be positive"));
        }
        bits.extend(core::iter::repeat_n(false, (den - 1) as usize));
        bits.push(true);
        bits.extend(core::iter::repeat_n(false, (num - 1) as usize));
        bits.push(true);
    }
    let mut acc = Nat::ZERO;
    for &bit in bits.iter().rev() {
        acc = acc.add_ref(&acc);
        if bit {
            acc = acc.add_u64(1);
        }
    }
    Ok(acc)
}

/// Alias for `encode_fractran_program`: packs any FRACTRAN sub-program into `Nat`.
pub fn encode_subprogram(fractions: &[(u64, u64)]) -> Result<Nat, String> {
    encode_fractran_program(fractions)
}

/// Literal FRACTRAN reference interpreter: returns `(final_n, fractran_steps, halted)`.
pub fn eval_fractran_reference(
    fractions: &[(u64, u64)],
    init_n: &Nat,
    max_steps: usize,
) -> Result<(Nat, usize, bool), String> {
    for (idx, &(num, den)) in fractions.iter().enumerate() {
        if num == 0 || den == 0 {
            return Err(format!("fraction {idx} ({num}/{den}) must be positive"));
        }
    }
    let mut n = init_n.clone();
    for step in 0..max_steps {
        let mut fired = false;
        for &(num, den) in fractions {
            let (q, rem) = n.div_rem_u64(den);
            if rem == 0 {
                n = q.mul_ref(&Nat::from_u64(num));
                fired = true;
                break;
            }
        }
        if !fired {
            return Ok((n, step, true));
        }
    }
    Ok((n, max_steps, false))
}

/// Sub-program 1 (`x -> x + 3`): on `N = 2^x * 3`, halts with `N = 2^(x + 3)`.
#[must_use]
pub fn fractran_add_const_3() -> Vec<(u64, u64)> { vec![(8, 3)] }

/// Sub-program 2 (`x -> 2 * x`): on `N = 3^x`, halts with `N = 2^(2 * x)`.
#[must_use]
pub fn fractran_double() -> Vec<(u64, u64)> { vec![(4, 3)] }

/// Sub-program 3 (subtraction `x - y` for `x >= y`): on `N = 2^x * 3^y`, halts with `N = 2^(x - y)`.
#[must_use]
pub fn fractran_sub() -> Vec<(u64, u64)> { vec![(1, 6)] }

/// Sub-program 4 (multi-fraction back-looping addition): on `N = 5^x * 2^y`, halts with `3^(x + y)`.
#[must_use]
pub fn fractran_add_two_stage() -> Vec<(u64, u64)> { vec![(3, 2), (2, 5)] }

/// Sub-program 5 (even Collatz / divmod 2): on `N = 2^x`, halts with `3^(x / 2) * 2^(x % 2)`.
#[must_use]
pub fn fractran_collatz_even_div2() -> Vec<(u64, u64)> { vec![(3, 4)] }

/// Sub-program 6 (2-fraction `2*x + 1`): on `N = 3^x * 5`, halts with `2^(2 * x + 1)`.
#[must_use]
pub fn fractran_double_plus_one() -> Vec<(u64, u64)> { vec![(4, 3), (2, 5)] }

/// Build the 53-state, 7-register Universal FRACTRAN Minsky Register Machine.
/// Registers: `0 = N` (state), `1 = P` (program), `2 = C` (cursor), `3 = B` (den),
/// `4 = A` (num), `5 = Q` (quotient), `6 = T` (temp/remainder).
#[must_use]
pub fn universal_fractran_minsky_program() -> (usize, Vec<MinskyInstr>) {
    const N: usize = 0;
    const P: usize = 1;
    const C: usize = 2;
    const B: usize = 3;
    const A: usize = 4;
    const Q: usize = 5;
    const T: usize = 6;
    const HALT: usize = 52;

    use MinskyInstr::{Halt, Inc, JzDec};
    let program = vec![
        // Phase 0 (0..=4): C := P (preserving P via T)
        JzDec { reg: P, next_nz: 1, next_z: 3 },   // 0
        Inc { reg: C, next: 2 },                   // 1
        Inc { reg: T, next: 0 },                   // 2
        JzDec { reg: T, next_nz: 4, next_z: 5 },   // 3
        Inc { reg: P, next: 3 },                   // 4
        // Phase 1 (5..=14): Check C == 0 -> HALT(52); decode B >= 1 from C
        JzDec { reg: C, next_nz: 6, next_z: HALT }, // 5
        Inc { reg: C, next: 7 },                    // 6
        Inc { reg: B, next: 8 },                    // 7
        JzDec { reg: C, next_nz: 9, next_z: 11 },   // 8
        JzDec { reg: C, next_nz: 10, next_z: 13 },  // 9
        Inc { reg: T, next: 8 },                    // 10
        JzDec { reg: T, next_nz: 12, next_z: 7 },   // 11
        Inc { reg: C, next: 11 },                   // 12
        JzDec { reg: T, next_nz: 14, next_z: 15 },  // 13
        Inc { reg: C, next: 13 },                   // 14
        // Phase 2 (15..=22): Decode A >= 1 from C
        Inc { reg: A, next: 16 },                   // 15
        JzDec { reg: C, next_nz: 17, next_z: 19 },  // 16
        JzDec { reg: C, next_nz: 18, next_z: 21 },  // 17
        Inc { reg: T, next: 16 },                   // 18
        JzDec { reg: T, next_nz: 20, next_z: 15 },  // 19
        Inc { reg: C, next: 19 },                   // 20
        JzDec { reg: T, next_nz: 22, next_z: 23 },  // 21
        Inc { reg: C, next: 21 },                   // 22
        // Phase 3 (23..=42): Test B | N; if divisible jump to 43, else restore N and jump to 5
        JzDec { reg: N, next_nz: 24, next_z: 43 },  // 23
        Inc { reg: N, next: 25 },                   // 24
        JzDec { reg: B, next_nz: 26, next_z: 28 },  // 25
        JzDec { reg: N, next_nz: 27, next_z: 31 },  // 26
        Inc { reg: T, next: 25 },                   // 27
        Inc { reg: Q, next: 29 },                   // 28
        JzDec { reg: T, next_nz: 30, next_z: 23 },  // 29
        Inc { reg: B, next: 29 },                   // 30
        Inc { reg: B, next: 32 },                   // 31: restore orig_B = B + 1 + T
        JzDec { reg: T, next_nz: 33, next_z: 35 },  // 32: move T -> (B, N)
        Inc { reg: B, next: 34 },                   // 33
        Inc { reg: N, next: 32 },                   // 34
        JzDec { reg: Q, next_nz: 36, next_z: 41 },  // 35: N += Q * B
        JzDec { reg: B, next_nz: 37, next_z: 39 },  // 36
        Inc { reg: N, next: 38 },                   // 37
        Inc { reg: T, next: 36 },                   // 38
        JzDec { reg: T, next_nz: 40, next_z: 35 },  // 39
        Inc { reg: B, next: 39 },                   // 40
        JzDec { reg: B, next_nz: 41, next_z: 42 },  // 41: zero B
        JzDec { reg: A, next_nz: 42, next_z: 5 },   // 42: zero A, next fraction
        // Phase 4 (43..=51): Divisible -> zero B & C, N := Q * A, zero A, restart at 0
        JzDec { reg: B, next_nz: 43, next_z: 44 },  // 43
        JzDec { reg: C, next_nz: 44, next_z: 45 },  // 44
        JzDec { reg: Q, next_nz: 46, next_z: 51 },  // 45
        JzDec { reg: A, next_nz: 47, next_z: 49 },  // 46
        Inc { reg: N, next: 48 },                   // 47
        Inc { reg: T, next: 46 },                   // 48
        JzDec { reg: T, next_nz: 50, next_z: 45 },  // 49
        Inc { reg: A, next: 49 },                   // 50
        JzDec { reg: A, next_nz: 51, next_z: 0 },   // 51
        Halt,                                       // 52
    ];
    (7, program)
}

/// Build the constructive Universal Guardless `L0` Machine (`PID_universal(L0)`).
pub fn build_universal_l0() -> Result<UniversalL0Machine, String> {
    let (num_regs, program) = universal_fractran_minsky_program();
    let compiled = compile_minsky_to_l0(num_regs, &program)?;
    Ok(UniversalL0Machine { program, num_regs, compiled, state_reg: 0, program_reg: 1 })
}

fn fmt_lean_op_body(op: &CompactOp) -> String {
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

fn emit_lean_pass_branch(
    out: &mut String,
    m: usize,
    active_ops: &[usize],
    delta_step: Option<(usize, &str)>,
    commit_op: Option<usize>,
    eq_tuple: &str,
    indent: &str,
) {
    let _ = writeln!(out, "{indent}unfold stepPass\n{indent}simp [encodeState, minskyStep]");
    for idx in 0..m {
        if let Some((d_idx, d_tac)) = delta_step {
            if idx == d_idx {
                let _ = writeln!(out, "{indent}dsimp only [stepOp{idx}]\n{d_tac}");
                continue;
            }
        }
        if active_ops.contains(&idx) || commit_op == Some(idx) {
            let _ = writeln!(out, "{indent}dsimp only [stepOp{idx}]");
        } else {
            let _ = writeln!(out, "{indent}rw [stepOp{idx}_zero _ (by simp)]");
        }
    }
    let _ = writeln!(out, "{indent}all_goals (simp only [State.mk.injEq] <;> {eq_tuple})");
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 proof module
/// (`namespace BlindUniversal ... end BlindUniversal`) certifying `inc_gadget_sound`,
/// `jzdec_zero_sound`, `jzdec_succ_sound`, `jzdec_inactive_sound`, `control_token_conserved`,
/// `stepPass_simulates_minsky`, and `runSteps_simulates_minsky` for `(num_regs, program)`.
pub fn export_lean4_jzdec_soundness(
    num_regs: usize,
    program: &[MinskyInstr],
) -> Result<String, String> {
    let compiled = compile_minsky_to_l0(num_regs, program)?;
    let (n_states, w, m) = (program.len(), compiled.width, compiled.ops.len());

    let mut state_phase1_ops: Vec<Vec<usize>> = vec![Vec::new(); n_states];
    let mut shadow_commit_op: Vec<Option<usize>> = vec![None; n_states];
    let mut op_ctrl_var: Vec<usize> = Vec::with_capacity(m);
    let mut cursor = 0usize;
    for (i, &instr) in program.iter().enumerate() {
        let qi = compiled.state_vars[i];
        match instr {
            MinskyInstr::Inc { .. } => {
                state_phase1_ops[i].push(cursor);
                op_ctrl_var.push(qi);
                cursor += 1;
            }
            MinskyInstr::JzDec { .. } => {
                state_phase1_ops[i].extend([cursor, cursor + 1]);
                op_ctrl_var.extend([qi, qi]);
                cursor += 2;
            }
            MinskyInstr::Halt => {}
        }
    }
    for (k, &sh_opt) in compiled.shadow_vars.iter().enumerate() {
        if let Some(sh_v) = sh_opt {
            shadow_commit_op[k] = Some(cursor);
            op_ctrl_var.push(sh_v);
            cursor += 1;
        }
    }
    if cursor != m {
        return Err(format!("internal op count mismatch: expected {m}, indexed {cursor}"));
    }

    let heartbeat_opt = if m > 16 { "set_option maxHeartbeats 0\n\n" } else { "" };
    let mut s = String::with_capacity(8192);
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind Constructive Guardless L0 Universal Proof Exporter\n\
         -- Standalone Lean 4.36.0 core soundness proof (kernel-checked, no external imports)\n\
         -- Compiled L0 PID: {} ({} bits, {} ops, {} vars, 0 guards)\n\
         namespace BlindUniversal\n\n\
         {heartbeat_opt}structure GadgetState where\n\
         \x20 r : Nat\n\
         \x20 q : Nat\n\
         \x20 nqNz : Nat\n\
         \x20 nqZ : Nat\n\
         \x20 deriving DecidableEq, Repr\n\n\
         def incOp (st : GadgetState) : GadgetState :=\n\
         \x20 {{ st with r := st.r + st.q, q := 0, nqNz := st.nqNz + st.q }}\n\n\
         theorem inc_gadget_sound (c : Nat) :\n\
         \x20   incOp {{ r := c, q := 1, nqNz := 0, nqZ := 0 }} =\n\
         \x20     {{ r := c + 1, q := 0, nqNz := 1, nqZ := 0 }} := by\n\
         \x20 rfl\n\n\
         def jzdecOp1 (st : GadgetState) : GadgetState :=\n\
         \x20 if st.r <= st.q then\n\
         \x20   {{ st with r := 0, q := st.q - st.r, nqNz := st.nqNz + st.r }}\n\
         \x20 else\n\
         \x20   {{ st with r := st.r - st.q, q := 0, nqNz := st.nqNz + st.q }}\n\n\
         def jzdecOp2 (st : GadgetState) : GadgetState :=\n\
         \x20 {{ st with q := 0, nqZ := st.nqZ + st.q }}\n\n\
         def jzdecGadget (st : GadgetState) : GadgetState :=\n\
         \x20 jzdecOp2 (jzdecOp1 st)\n\n\
         theorem jzdec_zero_sound :\n\
         \x20   jzdecGadget {{ r := 0, q := 1, nqNz := 0, nqZ := 0 }} =\n\
         \x20     {{ r := 0, q := 0, nqNz := 0, nqZ := 1 }} := by\n\
         \x20 decide\n\n\
         theorem jzdec_succ_sound (k : Nat) :\n\
         \x20   jzdecGadget {{ r := k + 1, q := 1, nqNz := 0, nqZ := 0 }} =\n\
         \x20     {{ r := k, q := 0, nqNz := 1, nqZ := 0 }} := by\n\
         \x20 cases k with\n\
         \x20 | zero => decide\n\
         \x20 | succ k' =>\n\
         \x20   unfold jzdecGadget jzdecOp2 jzdecOp1\n\
         \x20   dsimp only\n\
         \x20   have hgt : ¬(k' + 1 + 1 <= 1) := by omega\n\
         \x20   simp only [hgt, ite_false, GadgetState.mk.injEq]\n\
         \x20   exact ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega, by first | trivial | omega⟩\n\n\
         theorem jzdec_inactive_sound (c : Nat) :\n\
         \x20   jzdecGadget {{ r := c, q := 0, nqNz := 0, nqZ := 0 }} =\n\
         \x20     {{ r := c, q := 0, nqNz := 0, nqZ := 0 }} := by\n\
         \x20 unfold jzdecGadget jzdecOp2 jzdecOp1\n\
         \x20 dsimp only\n\
         \x20 split <;> (simp only [GadgetState.mk.injEq]; exact ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega, by first | trivial | omega⟩)\n",
        compiled.pid_dec, compiled.pid_bits, m, w
    );

    let _ = writeln!(s, "structure State where");
    for v in 0..w {
        let _ = writeln!(s, "  x{v} : Nat");
    }
    let _ = writeln!(s, "  deriving DecidableEq, Repr\n");
    for (idx, op) in compiled.ops.iter().enumerate() {
        let _ = writeln!(s, "def stepOp{idx} (st : State) : State :=\n  {}\n", fmt_lean_op_body(op));
    }
    let pass_expr = (0..m).fold("st".to_string(), |acc, i| format!("stepOp{i} ({acc})"));
    let _ = writeln!(
        s,
        "def stepPass (st : State) : State := {pass_expr}\n\n\
         def runSteps : Nat -> State -> State\n\
         \x20 | 0, st => st\n\
         \x20 | n + 1, st => runSteps n (stepPass st)\n"
    );

    let eq_tuple = format!("exact ⟨{}⟩", vec!["by first | trivial | omega"; w].join(", "));
    for (idx, op) in compiled.ops.iter().enumerate() {
        let cv = op_ctrl_var[idx];
        let _ = writeln!(
            s,
            "theorem stepOp{idx}_zero (st : State) (h : st.x{cv} = 0) : stepOp{idx} st = st := by\n\
             \x20 cases st\n\
             \x20 unfold stepOp{idx}\n\
             \x20 dsimp only at *"
        );
        if op.nsrc == 1 {
            let _ = writeln!(s, "  simp only [State.mk.injEq]\n  {eq_tuple}\n");
        } else {
            let _ = writeln!(
                s,
                "  split\n  · simp only [State.mk.injEq]\n    {eq_tuple}\n  · simp only [State.mk.injEq]\n    {eq_tuple}\n"
            );
        }
    }

    let _ = writeln!(s, "structure MinskyState where\n  pc : Nat");
    for r in 0..num_regs {
        let _ = writeln!(s, "  r{r} : Nat");
    }
    let _ = writeln!(s, "  deriving DecidableEq, Repr\n\ndef minskyStep (m : MinskyState) : MinskyState :=\n  match m.pc with");
    for (i, &instr) in program.iter().enumerate() {
        match instr {
            MinskyInstr::Inc { reg, next } => {
                let _ = writeln!(s, "  | {i} => {{ m with pc := {next}, r{reg} := m.r{reg} + 1 }}");
            }
            MinskyInstr::JzDec { reg, next_nz, next_z } => {
                let _ = writeln!(
                    s,
                    "  | {i} => match m.r{reg} with\n    | 0 => {{ m with pc := {next_z} }}\n    | k + 1 => {{ m with pc := {next_nz}, r{reg} := k }}"
                );
            }
            MinskyInstr::Halt => {
                let _ = writeln!(s, "  | {i} => m");
            }
        }
    }
    let _ = writeln!(
        s,
        "  | _ => m\n\ndef runMinsky : Nat -> MinskyState -> MinskyState\n\
         \x20 | 0, m => m\n\
         \x20 | n + 1, m => runMinsky n (minskyStep m)\n"
    );

    let mut var_expr: Vec<String> = vec!["0".to_string(); w];
    for (r, &v) in compiled.reg_vars.iter().enumerate() {
        var_expr[v] = format!("m.r{r}");
    }
    for (st_i, &v) in compiled.state_vars.iter().enumerate() {
        var_expr[v] = format!("if m.pc = {st_i} then 1 else 0");
    }
    let enc_fields: Vec<String> = (0..w).map(|v| format!("x{v} := {}", var_expr[v])).collect();
    let ctrl_sum_expr = compiled
        .state_vars
        .iter()
        .map(|&v| format!("st.x{v}"))
        .collect::<Vec<_>>()
        .join(" + ");
    let shadow_terms: Vec<String> =
        compiled.shadow_vars.iter().flatten().map(|&v| format!("st.x{v}")).collect();
    let shadow_sum_expr =
        if shadow_terms.is_empty() { "0".to_string() } else { shadow_terms.join(" + ") };
    let _ = writeln!(
        s,
        "def encodeState (m : MinskyState) : State :=\n  {{ {} }}\n\n\
         def controlTokenSum (st : State) : Nat := {ctrl_sum_expr}\n\n\
         def shadowTokenSum (st : State) : Nat := {shadow_sum_expr}\n\n\
         def validControl (st : State) : Prop :=\n\
         \x20 controlTokenSum st = 1 ∧ shadowTokenSum st = 0\n",
        enc_fields.join(", ")
    );

    let mk_pat = format!("pc {}", (0..num_regs).map(|r| format!("r{r}")).collect::<Vec<_>>().join(" "));
    let _ = writeln!(
        s,
        "theorem encodeState_validControl (m : MinskyState) (hpc : m.pc < {n_states}) :\n\
         \x20   validControl (encodeState m) := by\n\
         \x20 cases m with\n\
         \x20 | mk {mk_pat} =>\n\
         \x20   simp only [] at hpc\n\
         \x20   match pc, hpc with"
    );
    for st_i in 0..n_states {
        let _ = writeln!(s, "    | {st_i}, _ => simp [validControl, controlTokenSum, shadowTokenSum, encodeState]");
    }
    let _ = writeln!(
        s,
        "    | _ + {n_states}, hpc => omega\n\n\
         theorem minskyStep_pc_lt (m : MinskyState) (hpc : m.pc < {n_states}) :\n\
         \x20   (minskyStep m).pc < {n_states} := by\n\
         \x20 cases m with\n\
         \x20 | mk {mk_pat} =>\n\
         \x20   simp only [] at hpc\n\
         \x20   match pc, hpc with"
    );
    for (st_i, &instr) in program.iter().enumerate() {
        match instr {
            MinskyInstr::Inc { .. } | MinskyInstr::Halt => {
                let _ = writeln!(s, "    | {st_i}, _ => simp [minskyStep]");
            }
            MinskyInstr::JzDec { reg, .. } => {
                let _ = writeln!(s, "    | {st_i}, _ => cases r{reg} <;> simp [minskyStep]");
            }
        }
    }
    let _ = writeln!(
        s,
        "    | _ + {n_states}, hpc => omega\n\n\
         theorem stepPass_simulates_minsky (m : MinskyState) (hpc : m.pc < {n_states}) :\n\
         \x20   stepPass (encodeState m) = encodeState (minskyStep m) := by\n\
         \x20 cases m with\n\
         \x20 | mk {mk_pat} =>\n\
         \x20   simp only [] at hpc\n\
         \x20   match pc, hpc with"
    );
    for (st_i, &instr) in program.iter().enumerate() {
        match instr {
            MinskyInstr::Halt => {
                let _ = writeln!(s, "    | {st_i}, _ =>");
                emit_lean_pass_branch(&mut s, m, &[], None, None, &eq_tuple, "      ");
            }
            MinskyInstr::Inc { next, .. } => {
                let _ = writeln!(s, "    | {st_i}, _ =>");
                emit_lean_pass_branch(
                    &mut s, m, &state_phase1_ops[st_i], None, shadow_commit_op[next], &eq_tuple, "      ",
                );
            }
            MinskyInstr::JzDec { reg, next_nz, next_z } => {
                let (delta_idx, fall_idx) = (state_phase1_ops[st_i][0], state_phase1_ops[st_i][1]);
                let reg_is_first = compiled.ops[delta_idx].sources[0] == compiled.reg_vars[reg] as u32;
                let zero_tac = if reg_is_first {
                    "        simp only [Nat.zero_le, ite_true]"
                } else {
                    "        simp only [Nat.not_succ_le_zero, ite_false]"
                };
                let gt_tac = if reg_is_first {
                    "          have hcmp : ¬(k' + 1 + 1 <= 1) := by omega\n          simp only [hcmp, ite_false]"
                } else {
                    "          have hcmp : 1 <= k' + 1 + 1 := by omega\n          simp only [hcmp, ite_true]"
                };
                let _ = writeln!(s, "    | {st_i}, _ =>\n      cases r{reg} with\n      | zero =>");
                emit_lean_pass_branch(
                    &mut s, m, &[fall_idx], Some((delta_idx, zero_tac)), shadow_commit_op[next_z], &eq_tuple, "        ",
                );
                let _ = writeln!(s, "      | succ k =>\n        cases k with\n        | zero =>");
                emit_lean_pass_branch(
                    &mut s,
                    m,
                    &[fall_idx],
                    Some((delta_idx, "          simp only [Nat.le_refl, ite_true]")),
                    shadow_commit_op[next_nz],
                    &eq_tuple,
                    "          ",
                );
                let _ = writeln!(s, "        | succ k' =>");
                emit_lean_pass_branch(
                    &mut s, m, &[fall_idx], Some((delta_idx, gt_tac)), shadow_commit_op[next_nz], &eq_tuple, "          ",
                );
            }
        }
    }
    let _ = writeln!(
        s,
        "    | _ + {n_states}, hpc => omega\n\n\
         theorem control_token_conserved (m : MinskyState) (hpc : m.pc < {n_states}) :\n\
         \x20   validControl (encodeState m) ∧ validControl (stepPass (encodeState m)) := by\n\
         \x20 constructor\n\
         \x20 · exact encodeState_validControl m hpc\n\
         \x20 · rw [stepPass_simulates_minsky m hpc]\n\
         \x20   exact encodeState_validControl (minskyStep m) (minskyStep_pc_lt m hpc)\n\n\
         theorem runSteps_simulates_minsky (t : Nat) (m : MinskyState) (hpc : m.pc < {n_states}) :\n\
         \x20   runSteps t (encodeState m) = encodeState (runMinsky t m) := by\n\
         \x20 induction t generalizing m with\n\
         \x20 | zero => rfl\n\
         \x20 | succ n ih =>\n\
         \x20   simp only [runSteps, runMinsky]\n\
         \x20   rw [stepPass_simulates_minsky m hpc]\n\
         \x20   exact ih (minskyStep m) (minskyStep_pc_lt m hpc)\n\n\
         end BlindUniversal"
    );

    Ok(s)
}
