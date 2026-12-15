//! Non-destructive hardware and cryptographic Straight-Line Program (SLP) circuit synthesis.
//!
//! Exact-verified, zero-float synthesizers & formal proof exporters:
//! - [`mcm_shl`]: Multiple Constant Multiplication (MCM) using free `SHL` (`<< k`) and 1-cost
//!   signed `ADD`/`SUB` gates.
//! - [`gf2_xor`]: `GF(2)` linear-layer XOR Straight-Line Program synthesis (`cols <= 64`).
//! - [`gf2_opt`]: CRYPTO/ToSC `GF(2)` XOR record hunter (Tellegen DAG transposition duality,
//!   Xiang–Zeng–Lin lookahead cancellation, multi-start parallel RNBP/A1, exact Kraft depth bound,
//!   and local rewriting + prefix rip-up LNS).
//! - [`gf2_rewrite_v3`]: Wave 59A post-synthesis `GF(2)` algebraic rewriter (`u64` + `u128`),
//!   exact internal-window MITM, two-sided peel+BP, and guided Tellegen ping-pong.
//! - [`certify_external`]: Universal external `GF(2)` circuit verifier & standalone Lean 4.36.0
//!   proof certifier (`cols <= 128`).
//! - [`gf2_wide`]: Wide `u128` `GF(2)` synthesis & verification (`cols <= 128`, e.g., Whirlpool
//!   `64x64` and `128x128`).
//! - [`lean4_circuit`]: Standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0
//!   `GF(2)` circuit equivalence proof exporter (`namespace BlindCircuit`).
//! - [`lean4_mcm`]: Standalone O(k) term-mode zero-`omega`, zero-`axiom`, zero-`sorry`,
//!   zero-Mathlib Lean 4.36.0 MCM circuit equivalence proof exporter (`namespace BlindCircuit`).

pub mod certify_external;
pub mod cmm;
mod gf2_depth;
mod gf2_depth_opt;
pub mod gf2_lns_par;
pub mod gf2_metrics;
pub mod gf2_opt;
pub mod gf2_rewrite_v3;
pub mod gf2_struct;
pub mod gf2_wide;
mod gf2_wide_lns;
mod gf2_window_sat;
pub mod gf2_xor;
mod gf2_xzl;
pub mod lean4_circuit;
pub mod lean4_cmm;
pub mod lean4_mcm;
pub mod mcm_shl;

use serde::{Deserialize, Serialize};

pub use certify_external::{
    certify_aes_mixcolumns_92_xor, certify_gf2_circuit, ExternalCertResult,
    AES_MIXCOLUMNS_92_XOR_OPS, AES_MIXCOLUMNS_92_XOR_OUTPUTS, FIPS197_AES_MIXCOLUMNS_ROWS,
};
pub use cmm::{synthesize_cmm_shl, verify_cmm_circuit, CmmCircuit, CmmOp, CmmOptions, CmmOutput};
pub use gf2_lns_par::optimize_gf2_circuit_par;
pub use gf2_metrics::{compute_gf2_metrics_wide, Gf2HardwareMetrics};
pub use gf2_opt::{
    compact_gf2_circuit, local_rewrite_gf2_circuit, optimize_gf2_circuit, synthesize_gf2_xor_opt,
    transpose_gf2_circuit, transpose_matrix, Gf2SynthOptions,
};
pub use gf2_rewrite_v3::{
    optimize_gf2_circuit_v3, optimize_gf2_wide_v3, synthesize_gf2_v3, Gf2RewriteV3Options,
};
pub use gf2_wide::{
    compact_gf2_circuit_wide, local_rewrite_gf2_circuit_wide, synthesize_gf2_wide,
    transpose_gf2_circuit_wide, verify_gf2_circuit_wide, Gf2CircuitWide, Gf2OutputWide,
    Gf2XorOpWide,
};
pub use gf2_xor::synthesize_gf2_xor;
pub use lean4_circuit::{export_gf2_circuit_lean4, export_gf2_wide_circuit_lean4};
pub use lean4_cmm::{export_cmm_circuit_lean4, export_cmm_circuit_lean4_named};
pub use lean4_mcm::{export_mcm_circuit_lean4, export_mcm_circuit_lean4_named};
pub use mcm_shl::{synthesize_mcm_shl, synthesize_mcm_shl_with_options};

/// A single signed shift-add/sub gate:
/// `r_dst = (r_lhs << lhs_shift) + sign * (r_rhs << rhs_shift)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct McmOp {
    /// Destination register index (`1 + idx`, since `r_0 = 1`).
    pub dst: usize,
    /// Left operand register index (`lhs < dst`).
    pub lhs: usize,
    /// Left operand left-shift amount (`0 <= lhs_shift <= max_shift`).
    pub lhs_shift: u32,
    /// Right operand register index (`rhs < dst`).
    pub rhs: usize,
    /// Right operand left-shift amount (`0 <= rhs_shift <= max_shift`).
    pub rhs_shift: u32,
    /// Sign of the right operand: `+1` for addition, `-1` for subtraction.
    pub sign: i8,
    /// Exact integer multiple represented by `r_dst`.
    pub value: i64,
}

/// Zero-cost output wiring from a register to a target constant:
/// `target = sign * (r_reg << shift)` (or `0` when `reg` is `None`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct McmOutput {
    /// Original signed target constant.
    pub target: i64,
    /// Source register index, or `None` for the constant zero output.
    pub reg: Option<usize>,
    /// Free output left-shift amount.
    pub shift: u32,
    /// Output sign (`+1`, `-1`, or `0` for zero target).
    pub sign: i8,
}

/// Synthesized Multiple Constant Multiplication (MCM) circuit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct McmCircuit {
    pub targets: Vec<i64>,
    pub max_shift: u32,
    pub ops: Vec<McmOp>,
    pub output_map: Vec<McmOutput>,
    pub op_count: usize,
    pub proved_optimal: bool,
}

/// A single `GF(2)` XOR gate: `r_dst = r_lhs ^ r_rhs` (`lhs < rhs < dst`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2XorOp {
    /// Destination register index (`cols + idx`, since `r_0..r_{cols-1}` are unit inputs).
    pub dst: usize,
    /// Left operand register index (`lhs < rhs`).
    pub lhs: usize,
    /// Right operand register index (`rhs < dst`).
    pub rhs: usize,
    /// Resulting bitmask over the `cols` input variables.
    pub mask: u64,
}

/// Output mapping for one matrix row in a `GF(2)` XOR SLP.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2Output {
    /// Exact `u64` bitmask of the target matrix row.
    pub target_mask: u64,
    /// Register holding this row, or `None` when `target_mask == 0`.
    pub reg: Option<usize>,
}

/// Synthesized `GF(2)` linear-layer XOR circuit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Gf2Circuit {
    pub rows: usize,
    pub cols: usize,
    pub ops: Vec<Gf2XorOp>,
    pub output_map: Vec<Gf2Output>,
    pub xor_count: usize,
    pub proved_optimal: bool,
}

impl Gf2Circuit {
    /// Computes the exact XOR depth (longest path of XOR gates from any input to any output).
    pub fn max_depth(&self) -> usize {
        let mut depths = vec![0usize; self.cols + self.ops.len()];
        for op in &self.ops {
            depths[op.dst] = 1 + depths[op.lhs].max(depths[op.rhs]);
        }
        self.output_map
            .iter()
            .filter_map(|o| o.reg.map(|r| depths[r]))
            .max()
            .unwrap_or(0)
    }
}

/// Wave 51 `GF(2)` XOR Circuit Record Hunter (`cols <= 128`) with automatic dispatch:
/// - `cols <= 48`: runs [`synthesize_gf2_xor_opt`] (multi-start parallel RNBP/A1 + XZL +
///   exact Kraft depth bound + transposition + local rewriting + LNS) and wraps into [`Gf2CircuitWide`].
/// - `49 <= cols <= 128` (including `Whirlpool 64x64` and `128x128`): automatically dispatches to
///   [`synthesize_gf2_wide`] (`u128` Paar/R-Paar + `u128` XZL + `u128` transposition + local opt).
pub fn synthesize_gf2_xor_v2(matrix: &[Vec<u8>], opts: Gf2SynthOptions) -> Gf2CircuitWide {
    let cols = matrix.first().map_or(0, Vec::len);
    assert!(
        cols <= 128,
        "synthesize_gf2_xor_v2 supports at most 128 columns (got {cols})"
    );
    if cols <= 48 {
        let narrow = synthesize_gf2_xor_opt(matrix, opts);
        Gf2CircuitWide::from_gf2_circuit(&narrow)
    } else {
        synthesize_gf2_wide(matrix, opts)
    }
}

/// Exact non-truncating left shift in `i128`.
fn exact_shl_i128(val: i128, shift: u32) -> Result<i128, String> {
    if shift >= 127 {
        return Err(format!("shift {shift} out of i128 range"));
    }
    let shifted = val.wrapping_shl(shift);
    if (shifted >> shift) != val {
        return Err(format!("i128 overflow shifting {val} << {shift}"));
    }
    Ok(shifted)
}

/// Independently simulates an [`McmCircuit`] in exact `i128` arithmetic and verifies
/// structural DAG invariants and bit-exact agreement with every target constant.
pub fn verify_mcm_circuit(circuit: &McmCircuit) -> Result<(), String> {
    if circuit.op_count != circuit.ops.len() {
        return Err(format!(
            "op_count mismatch: declared {}, actual {}",
            circuit.op_count,
            circuit.ops.len()
        ));
    }
    if circuit.output_map.len() != circuit.targets.len() {
        return Err(format!(
            "output_map length {} != targets length {}",
            circuit.output_map.len(),
            circuit.targets.len()
        ));
    }

    let mut regs: Vec<i128> = Vec::with_capacity(circuit.ops.len() + 1);
    regs.push(1i128);

    for (idx, op) in circuit.ops.iter().enumerate() {
        let expected_dst = idx + 1;
        if op.dst != expected_dst {
            return Err(format!("op[{idx}] dst={} expected {expected_dst}", op.dst));
        }
        if op.lhs >= expected_dst || op.rhs >= expected_dst {
            return Err(format!(
                "op[{idx}] operand out of DAG order: lhs={}, rhs={}, dst={expected_dst}",
                op.lhs, op.rhs
            ));
        }
        if op.lhs_shift > circuit.max_shift || op.rhs_shift > circuit.max_shift {
            return Err(format!(
                "op[{idx}] shift exceeds max_shift={}: lhs_shift={}, rhs_shift={}",
                circuit.max_shift, op.lhs_shift, op.rhs_shift
            ));
        }
        if op.sign != 1 && op.sign != -1 {
            return Err(format!(
                "op[{idx}] invalid sign {}, expected +1 or -1",
                op.sign
            ));
        }
        let a = exact_shl_i128(regs[op.lhs], op.lhs_shift)?;
        let b = exact_shl_i128(regs[op.rhs], op.rhs_shift)?;
        let val = if op.sign == 1 {
            a.checked_add(b)
                .ok_or_else(|| format!("op[{idx}] i128 addition overflow"))?
        } else {
            a.checked_sub(b)
                .ok_or_else(|| format!("op[{idx}] i128 subtraction overflow"))?
        };
        if val != i128::from(op.value) {
            return Err(format!(
                "op[{idx}] value mismatch: simulated {val}, recorded {}",
                op.value
            ));
        }
        regs.push(val);
    }

    for (i, (&target, out)) in circuit.targets.iter().zip(&circuit.output_map).enumerate() {
        if out.target != target {
            return Err(format!(
                "output[{i}] target mismatch: map has {}, circuit has {target}",
                out.target
            ));
        }
        let produced: i128 = match out.reg {
            None => {
                if out.sign != 0 || out.shift != 0 {
                    return Err(format!(
                        "output[{i}] zero output must have sign=0, shift=0 (got sign={}, shift={})",
                        out.sign, out.shift
                    ));
                }
                0i128
            }
            Some(r) => {
                if r >= regs.len() {
                    return Err(format!(
                        "output[{i}] register {r} out of range (len={})",
                        regs.len()
                    ));
                }
                if out.sign != 1 && out.sign != -1 {
                    return Err(format!(
                        "output[{i}] invalid non-zero output sign {}",
                        out.sign
                    ));
                }
                let shifted = exact_shl_i128(regs[r], out.shift)?;
                shifted
                    .checked_mul(i128::from(out.sign))
                    .ok_or_else(|| format!("output[{i}] sign multiplication overflow"))?
            }
        };
        if produced != i128::from(target) {
            return Err(format!(
                "output[{i}] value mismatch: produced {produced}, expected {target}"
            ));
        }
    }

    Ok(())
}

/// Independently simulates a [`Gf2Circuit`] using exact `u64` bitmasks and verifies
/// structural DAG invariants and bit-exact equality with every row of `matrix`.
pub fn verify_gf2_circuit(matrix: &[Vec<u8>], circuit: &Gf2Circuit) -> Result<(), String> {
    if matrix.len() != circuit.rows {
        return Err(format!(
            "matrix rows {} != circuit.rows {}",
            matrix.len(),
            circuit.rows
        ));
    }
    if circuit.cols > 64 {
        return Err(format!("circuit.cols {} exceeds maximum 64", circuit.cols));
    }
    if circuit.xor_count != circuit.ops.len() {
        return Err(format!(
            "xor_count mismatch: declared {}, actual {}",
            circuit.xor_count,
            circuit.ops.len()
        ));
    }
    if circuit.output_map.len() != circuit.rows {
        return Err(format!(
            "output_map length {} != rows {}",
            circuit.output_map.len(),
            circuit.rows
        ));
    }

    let mut target_masks = Vec::with_capacity(matrix.len());
    for (r_idx, row) in matrix.iter().enumerate() {
        if row.len() != circuit.cols {
            return Err(format!(
                "matrix row[{r_idx}] len {} != circuit.cols {}",
                row.len(),
                circuit.cols
            ));
        }
        let mut mask = 0u64;
        for (c_idx, &bit) in row.iter().enumerate() {
            if bit > 1 {
                return Err(format!(
                    "matrix[{r_idx}][{c_idx}] = {bit} is not in GF(2) ({{0, 1}})"
                ));
            }
            if bit == 1 {
                mask |= 1u64 << c_idx;
            }
        }
        target_masks.push(mask);
    }

    let mut regs: Vec<u64> = Vec::with_capacity(circuit.cols + circuit.ops.len());
    for j in 0..circuit.cols {
        regs.push(1u64 << j);
    }

    for (idx, op) in circuit.ops.iter().enumerate() {
        let expected_dst = circuit.cols + idx;
        if op.dst != expected_dst {
            return Err(format!("op[{idx}] dst={} expected {expected_dst}", op.dst));
        }
        if op.lhs >= op.rhs || op.rhs >= expected_dst {
            return Err(format!(
                "op[{idx}] invalid operand indices: lhs={}, rhs={}, dst={expected_dst}",
                op.lhs, op.rhs
            ));
        }
        let val = regs[op.lhs] ^ regs[op.rhs];
        if val != op.mask {
            return Err(format!(
                "op[{idx}] mask mismatch: simulated 0x{val:x}, recorded 0x{:x}",
                op.mask
            ));
        }
        regs.push(val);
    }

    for (i, (&expected, out)) in target_masks.iter().zip(&circuit.output_map).enumerate() {
        if out.target_mask != expected {
            return Err(format!(
                "output[{i}] target_mask 0x{:x} != matrix row mask 0x{expected:x}",
                out.target_mask
            ));
        }
        let actual = match out.reg {
            None => 0u64,
            Some(r) => {
                if r >= regs.len() {
                    return Err(format!(
                        "output[{i}] register {r} out of range (len={})",
                        regs.len()
                    ));
                }
                regs[r]
            }
        };
        if actual != expected {
            return Err(format!(
                "output[{i}] value mismatch: produced 0x{actual:x}, expected 0x{expected:x}"
            ));
        }
    }

    Ok(())
}
