//! Wave 59A Universal External `GF(2)` Circuit Certifier & Standalone Lean 4.36.0 Proof Emitter.
//!
//! Independently validates and formally certifies ANY external Straight-Line Program (SLP)
//! `GF(2)` XOR circuit (`cols <= 128`) against a target binary matrix:
//! - Rejects out-of-bounds wire indices, forward references, invalid dimensions, or any 1-bit
//!   functional mismatch across the `cols` standard basis vectors over `GF(2)`.
//! - When verified and requested, emits a standalone, zero-`axiom`, zero-`sorry`, zero-`admit`,
//!   zero-`native_decide`, zero-Mathlib Lean 4.36.0 proof (`namespace BlindCircuit`) proving
//!   universal equivalence `∀ x : BitVec cols, evalCircuit x = mulMatrix x`.

use serde::{Deserialize, Serialize};

use super::lean4_circuit::emit_gf2_lean4_from_masks;

/// Result of certifying an external `GF(2)` XOR circuit against a binary matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternalCertResult {
    /// `true` iff every structural invariant holds and every output matches its matrix row
    /// bit-for-bit over all `cols` standard basis vectors in `GF(2)`.
    pub verified: bool,
    /// Number of matrix rows (circuit outputs).
    pub rows: usize,
    /// Number of matrix columns (circuit primary inputs `0..cols`).
    pub cols: usize,
    /// Total number of 2-input XOR gates (`ops.len()`).
    pub xor_count: usize,
    /// Exact circuit XOR depth (longest directed path from inputs to any output).
    pub depth: usize,
    /// Human-readable error diagnostic when `verified == false`.
    pub error: Option<String>,
    /// Standalone Lean 4.36.0 universal equivalence proof when `verified && emit_lean4`.
    pub lean4_source: Option<String>,
}

fn fail_cert(rows: usize, cols: usize, xor_count: usize, msg: String) -> ExternalCertResult {
    ExternalCertResult {
        verified: false,
        rows,
        cols,
        xor_count,
        depth: 0,
        error: Some(msg),
        lean4_source: None,
    }
}

/// Certifies an external `GF(2)` XOR Straight-Line Program (`ops`, `outputs`) against
/// `matrix_rows` (`cols <= 128`).
///
/// Wire numbering convention:
/// - Primary inputs are wires `0..cols`.
/// - Gate `i` (`0 <= i < ops.len()`) computes `wire[cols + i] = wire[lhs] ^ wire[rhs]`
///   and must satisfy `lhs < cols + i` and `rhs < cols + i` (no forward or out-of-bounds refs).
/// - Output `r` (`0 <= r < matrix_rows.len()`) taps wire `outputs[r] < cols + ops.len()`.
pub fn certify_gf2_circuit(
    matrix_rows: &[u128],
    cols: usize,
    ops: &[(usize, usize)],
    outputs: &[usize],
    emit_lean4: bool,
) -> ExternalCertResult {
    let rows = matrix_rows.len();
    let xor_count = ops.len();

    if cols == 0 || cols > 128 {
        return fail_cert(
            rows,
            cols,
            xor_count,
            format!("cols must be in 1..=128 (got {cols})"),
        );
    }
    if rows != outputs.len() {
        return fail_cert(
            rows,
            cols,
            xor_count,
            format!(
                "matrix_rows length ({rows}) != outputs length ({})",
                outputs.len()
            ),
        );
    }
    if cols < 128 {
        let valid_mask = (1u128 << cols) - 1;
        for (r, &row_mask) in matrix_rows.iter().enumerate() {
            if (row_mask & !valid_mask) != 0 {
                return fail_cert(
                    rows,
                    cols,
                    xor_count,
                    format!("matrix_rows[{r}] = 0x{row_mask:x} has bits set at column >= {cols}"),
                );
            }
        }
    }

    let total_wires = cols + xor_count;
    let mut wire_masks: Vec<u128> = Vec::with_capacity(total_wires);
    let mut wire_depth: Vec<usize> = Vec::with_capacity(total_wires);
    for j in 0..cols {
        wire_masks.push(1u128 << j);
        wire_depth.push(0);
    }

    let mut lean_ops: Vec<(usize, usize, usize, u128)> = if emit_lean4 {
        Vec::with_capacity(xor_count)
    } else {
        Vec::new()
    };

    for (i, &(lhs, rhs)) in ops.iter().enumerate() {
        let dst = cols + i;
        if lhs >= dst || rhs >= dst {
            return fail_cert(
                rows,
                cols,
                xor_count,
                format!(
                    "gate[{i}] (wire {dst}) has out-of-bounds or forward operand ({lhs}, {rhs}); both must be < {dst}"
                ),
            );
        }
        let mask = wire_masks[lhs] ^ wire_masks[rhs];
        let d = 1 + wire_depth[lhs].max(wire_depth[rhs]);
        wire_masks.push(mask);
        wire_depth.push(d);
        if emit_lean4 {
            lean_ops.push((dst, lhs, rhs, mask));
        }
    }

    let mut max_depth = 0usize;
    for (r, &out_wire) in outputs.iter().enumerate() {
        if out_wire >= total_wires {
            return fail_cert(
                rows,
                cols,
                xor_count,
                format!(
                    "output[{r}] wire index {out_wire} out of bounds (total wires = {total_wires})"
                ),
            );
        }
        if wire_depth[out_wire] > max_depth {
            max_depth = wire_depth[out_wire];
        }
    }

    // Exact basis-vector equivalence check over all `cols` standard basis vectors e_0..e_{cols-1}:
    // bit `c` of `wire_masks[w]` is identically the circuit's Boolean output on basis vector e_c.
    for (r, (&expected, &out_wire)) in matrix_rows.iter().zip(outputs).enumerate() {
        let actual = wire_masks[out_wire];
        if actual != expected {
            let diff = actual ^ expected;
            let first_col = diff.trailing_zeros() as usize;
            return fail_cert(
                rows,
                cols,
                xor_count,
                format!(
                    "row {r} (wire {out_wire}) mismatch at basis column {first_col}: expected 0x{expected:x}, simulated 0x{actual:x} (diff 0x{diff:x})"
                ),
            );
        }
    }

    let lean4_source = if emit_lean4 {
        let outs_opt: Vec<Option<usize>> = outputs.iter().copied().map(Some).collect();
        Some(emit_gf2_lean4_from_masks(
            matrix_rows,
            cols,
            &lean_ops,
            &outs_opt,
        ))
    } else {
        None
    };

    ExternalCertResult {
        verified: true,
        rows,
        cols,
        xor_count,
        depth: max_depth,
        error: None,
        lean4_source,
    }
}

const fn gf256_mul_aes(mut a: u8, mut b: u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0;
    while i < 8 {
        if (b & 1) != 0 {
            acc ^= a;
        }
        let hi = (a & 0x80) != 0;
        a <<= 1;
        if hi {
            a ^= 0x1b;
        }
        b >>= 1;
        i += 1;
    }
    acc
}

const fn build_fips197_aes_mixcolumns_rows() -> [u128; 32] {
    let blocks: [[u8; 4]; 4] = [
        [0x02, 0x03, 0x01, 0x01],
        [0x01, 0x02, 0x03, 0x01],
        [0x01, 0x01, 0x02, 0x03],
        [0x03, 0x01, 0x01, 0x02],
    ];
    let mut rows = [0u128; 32];
    let mut br = 0usize;
    while br < 4 {
        let mut bc = 0usize;
        while bc < 4 {
            let coeff = blocks[br][bc];
            let mut c = 0usize;
            while c < 8 {
                let prod = gf256_mul_aes(coeff, 1u8 << c);
                let mut r = 0usize;
                while r < 8 {
                    if ((prod >> r) & 1) == 1 {
                        rows[br * 8 + r] |= 1u128 << (bc * 8 + c);
                    }
                    r += 1;
                }
                c += 1;
            }
            bc += 1;
        }
        br += 1;
    }
    rows
}

/// Exact 32x32 FIPS-197 AES MixColumns binary matrix rows over `GF(2)[x]/(x^8 + x^4 + x^3 + x + 1)`.
///
/// Column state is 4 bytes `[s0, s1, s2, s3]` (LSB-first bits `0..8`, `8..16`, `16..24`, `24..32`),
/// implementing the circulant MDS matrix `[0x02, 0x03, 0x01, 0x01]`.
pub const FIPS197_AES_MIXCOLUMNS_ROWS: [u128; 32] = build_fips197_aes_mixcolumns_rows();

/// Verified 92-XOR, depth-5 Straight-Line Program for FIPS-197 AES 32x32 MixColumns
/// (matching the 92-XOR Xiang–Zeng–Lin ToSC 2020 / Maximov 2019 milestone at depth 5;
/// published SOTA is Maximov 91 / XZL 92).
///
/// Primary inputs are wires `0..32` (`[s0_0..s0_7, s1_0..s1_7, s2_0..s2_7, s3_0..s3_7]`);
/// gate `i` (`0..92`) defines wire `32 + i`.
pub const AES_MIXCOLUMNS_92_XOR_OPS: [(usize, usize); 92] = [
    (10, 26),
    (2, 26),
    (1, 17),
    (32, 34),
    (1, 25),
    (15, 31),
    (8, 16),
    (37, 38),
    (7, 31),
    (24, 40),
    (8, 24),
    (2, 36),
    (36, 37),
    (42, 44),
    (0, 9),
    (34, 46),
    (41, 47),
    (10, 18),
    (9, 17),
    (18, 50),
    (3, 27),
    (32, 37),
    (52, 53),
    (11, 19),
    (52, 55),
    (40, 56),
    (27, 33),
    (57, 58),
    (4, 28),
    (11, 27),
    (37, 60),
    (61, 62),
    (12, 55),
    (4, 20),
    (64, 65),
    (57, 66),
    (5, 21),
    (12, 20),
    (29, 68),
    (69, 70),
    (5, 13),
    (6, 72),
    (14, 30),
    (6, 74),
    (22, 75),
    (22, 30),
    (7, 77),
    (76, 78),
    (15, 23),
    (40, 80),
    (38, 80),
    (0, 82),
    (42, 83),
    (11, 49),
    (80, 85),
    (64, 80),
    (68, 77),
    (74, 80),
    (37, 78),
    (21, 60),
    (72, 91),
    (21, 29),
    (75, 93),
    (79, 89),
    (88, 94),
    (43, 49),
    (81, 83),
    (65, 93),
    (92, 99),
    (63, 87),
    (54, 86),
    (35, 43),
    (45, 46),
    (83, 104),
    (39, 84),
    (89, 90),
    (73, 88),
    (60, 69),
    (87, 109),
    (56, 86),
    (33, 51),
    (17, 36),
    (82, 113),
    (79, 81),
    (73, 76),
    (65, 72),
    (71, 117),
    (63, 67),
    (54, 59),
    (35, 51),
    (45, 48),
    (39, 41),
];

/// Output wire indices (`0..124`) for [`AES_MIXCOLUMNS_92_XOR_OPS`], matching
/// [`FIPS197_AES_MIXCOLUMNS_ROWS`] bit-for-bit across all 32 output rows.
pub const AES_MIXCOLUMNS_92_XOR_OUTPUTS: [usize; 32] = [
    123, 122, 121, 120, 119, 118, 116, 115, 84, 114, 112, 111, 110, 71, 108, 107, 106, 105, 103,
    102, 101, 100, 94, 90, 98, 48, 97, 59, 67, 92, 96, 95,
];

/// Convenience entrypoint certifying the built-in 92-XOR depth-5 FIPS-197 AES 32x32 MixColumns
/// SLP against [`FIPS197_AES_MIXCOLUMNS_ROWS`].
pub fn certify_aes_mixcolumns_92_xor(emit_lean4: bool) -> ExternalCertResult {
    certify_gf2_circuit(
        &FIPS197_AES_MIXCOLUMNS_ROWS,
        32,
        &AES_MIXCOLUMNS_92_XOR_OPS,
        &AES_MIXCOLUMNS_92_XOR_OUTPUTS,
        emit_lean4,
    )
}
