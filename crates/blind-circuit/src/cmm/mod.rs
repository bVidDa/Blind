//! Multi-input Constant Matrix Multiplication (`CMM`, `y = C * x`) synthesis and exact
//! `i128` verification using 0-cost left shifts (`<< k`) and 1-cost signed `ADD`/`SUB` gates.

mod synth;

use serde::{Deserialize, Serialize};

use crate::exact_shl_i128;

/// Signed shift-add/sub gate: `r_dst = (r_lhs << lhs_shift) + sign * (r_rhs << rhs_shift)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CmmOp {
    pub dst: usize,
    pub lhs: usize,
    pub lhs_shift: u32,
    pub rhs: usize,
    pub rhs_shift: u32,
    pub sign: i8,
    pub coeffs: Vec<i64>,
}

/// Zero-cost output wiring: `target = sign * (r_reg << shift)` (or zero vector if `reg` is `None`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CmmOutput {
    pub target: Vec<i64>,
    pub reg: Option<usize>,
    pub shift: u32,
    pub sign: i8,
}

/// Synthesized multi-input Constant Matrix Multiplication (CMM) circuit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CmmCircuit {
    pub rows: usize,
    pub cols: usize,
    pub matrix: Vec<Vec<i64>>,
    pub max_shift: u32,
    pub ops: Vec<CmmOp>,
    pub output_map: Vec<CmmOutput>,
    pub op_count: usize,
    pub depth: usize,
}

/// Configuration options for [`synthesize_cmm_shl`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct CmmOptions {
    /// Maximum shift at a gate input. Output shifts are free wiring.
    pub max_shift: u32,
    /// Preferred maximum depth. When no candidate fits, return the shallowest
    /// candidate found. Compare the returned depth to this bound.
    pub max_depth: Option<usize>,
}

impl Default for CmmOptions {
    fn default() -> Self {
        Self {
            max_shift: 12,
            max_depth: None,
        }
    }
}

/// Synthesizes a shift-add/sub Constant Matrix Multiplication circuit for `y = matrix * x`.
pub fn synthesize_cmm_shl(matrix: &[Vec<i64>], opts: CmmOptions) -> CmmCircuit {
    synth::synthesize_cmm_portfolio(matrix, opts)
}

/// Independently simulates a [`CmmCircuit`] in exact `i128` arithmetic and verifies
/// non-truncating shifts, DAG ordering, recorded `depth`, and exact row-by-row vector equality.
pub fn verify_cmm_circuit(matrix: &[Vec<i64>], c: &CmmCircuit) -> Result<(), String> {
    let ok_meta = matrix.len() == c.rows
        && c.matrix == matrix
        && c.op_count == c.ops.len()
        && c.output_map.len() == c.rows
        && matrix.iter().all(|r| r.len() == c.cols);
    if !ok_meta {
        return Err("matrix/circuit shape or metadata mismatch".to_string());
    }
    let mut regs: Vec<Vec<i128>> = (0..c.cols)
        .map(|j| (0..c.cols).map(|k| i128::from(k == j)).collect())
        .collect();
    let mut depths = vec![0usize; c.cols];
    for (idx, op) in c.ops.iter().enumerate() {
        let dst = c.cols + idx;
        let ok = op.dst == dst
            && op.lhs < dst
            && op.rhs < dst
            && op.lhs_shift <= c.max_shift
            && op.rhs_shift <= c.max_shift
            && op.sign.abs() == 1
            && op.coeffs.len() == c.cols;
        if !ok {
            return Err(format!("op[{idx}] invalid structural field"));
        }
        let mut row = Vec::with_capacity(c.cols);
        for k in 0..c.cols {
            let a = exact_shl_i128(regs[op.lhs][k], op.lhs_shift)?;
            let b = exact_shl_i128(regs[op.rhs][k], op.rhs_shift)?;
            let v = if op.sign == 1 {
                a.checked_add(b)
            } else {
                a.checked_sub(b)
            }
            .ok_or_else(|| format!("op[{idx}] col[{k}] overflow"))?;
            if v != i128::from(op.coeffs[k]) {
                return Err(format!("op[{idx}] col[{k}] mismatch"));
            }
            row.push(v);
        }
        regs.push(row);
        depths.push(1 + depths[op.lhs].max(depths[op.rhs]));
    }
    let mut actual_depth = 0usize;
    for (i, (row, out)) in matrix.iter().zip(&c.output_map).enumerate() {
        if &out.target != row {
            return Err(format!("output[{i}] target mismatch"));
        }
        match out.reg {
            None if out.sign == 0 && out.shift == 0 && row.iter().all(|&v| v == 0) => {}
            Some(r) if r < regs.len() && out.sign.abs() == 1 => {
                actual_depth = actual_depth.max(depths[r]);
                for (k, &exp) in row.iter().enumerate() {
                    let sh = exact_shl_i128(regs[r][k], out.shift)?;
                    if sh.checked_mul(i128::from(out.sign)) != Some(i128::from(exp)) {
                        return Err(format!("output[{i}] col[{k}] mismatch"));
                    }
                }
            }
            _ => return Err(format!("output[{i}] invalid wiring")),
        }
    }
    if c.depth != actual_depth {
        return Err(format!("depth mismatch: {} != {actual_depth}", c.depth));
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod test_matrices {
    pub(crate) fn vvc_dct2_8x8() -> Vec<Vec<i64>> {
        [
            [64, 64, 64, 64, 64, 64, 64, 64],
            [89, 75, 50, 18, -18, -50, -75, -89],
            [83, 36, -36, -83, -83, -36, 36, 83],
            [75, -18, -89, -50, 50, 89, 18, -75],
            [64, -64, -64, 64, 64, -64, -64, 64],
            [50, -89, 18, 75, -75, -18, 89, -50],
            [36, -83, 83, -36, -36, 83, -83, 36],
            [18, -50, 75, -89, 89, -75, 50, -18],
        ]
        .into_iter()
        .map(Vec::from)
        .collect()
    }

    pub(crate) fn vvc_dst7_8x8() -> Vec<Vec<i64>> {
        let a = [17i64, 32, 46, 60, 71, 78, 85, 86];
        let f = |m| match m {
            1..=8 => a[m - 1],
            9..=16 => a[16 - m],
            18..=25 => -a[m - 18],
            26..=33 => -a[33 - m],
            _ => 0,
        };
        (0..8)
            .map(|i| (0..8).map(|j| f(((2 * i + 1) * (j + 1)) % 34)).collect())
            .collect()
    }

    pub(crate) fn vvc_dct2_16x16() -> Vec<Vec<i64>> {
        let c = [
            90i64, 90, 88, 85, 82, 78, 73, 67, 61, 54, 46, 38, 31, 22, 13, 4,
        ];
        let f = |k: usize| match k % 64 {
            0 => 90,
            m @ 1..=15 => c[m],
            16 | 48 => 0,
            m @ 17..=31 => -c[32 - m],
            32 => -90,
            m @ 33..=47 => -c[m - 32],
            m => c[64 - m],
        };
        (0..16)
            .map(|i| {
                if i == 0 {
                    vec![64; 16]
                } else {
                    (0..16).map(|j| f(i * (2 * j + 1))).collect()
                }
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::test_matrices::*;
    use super::*;
    use crate::synthesize_mcm_shl;

    #[test]
    fn full_width_signed_rows_and_tight_shifts() {
        for max_shift in [0, 1, 12, 61] {
            for mat in [
                vec![vec![-1, i64::MIN]],
                vec![vec![i64::MAX]],
                vec![vec![i64::MIN]],
                vec![
                    vec![i64::MIN, i64::MIN],
                    vec![-1, i64::MIN],
                    vec![0, 0],
                    vec![i64::MAX, i64::MIN + 1],
                    vec![1 << 62, -(1 << 62)],
                ],
            ] {
                let circuit = synthesize_cmm_shl(
                    &mat,
                    CmmOptions {
                        max_shift,
                        max_depth: None,
                    },
                );
                verify_cmm_circuit(&mat, &circuit).unwrap();
                if mat[0].len() == 1 && mat[0][0] == i64::MIN {
                    assert_eq!(circuit.op_count, 0);
                    assert_eq!(circuit.output_map[0].shift, 63);
                    assert_eq!(circuit.output_map[0].sign, -1);
                }
            }
        }
    }

    #[test]
    fn cmm_vvc_benchmarks_depth_and_edges() {
        for (name, mat) in [
            ("VVC DCT-II 8x8", vvc_dct2_8x8()),
            ("VVC DST-VII 8x8", vvc_dst7_8x8()),
            ("VVC DCT-II 16x16", vvc_dct2_16x16()),
        ] {
            let naive: usize = mat
                .iter()
                .map(|r| {
                    let nz: Vec<_> = r.iter().copied().filter(|&v| v != 0).collect();
                    let m: usize = nz
                        .iter()
                        .map(|&v| synthesize_mcm_shl(&[v], 12, None).op_count)
                        .sum();
                    nz.len().saturating_sub(1) + m
                })
                .sum();
            let circ = synthesize_cmm_shl(&mat, CmmOptions::default());
            verify_cmm_circuit(&mat, &circ).unwrap_or_else(|e| panic!("{name}: {e}"));
            println!(
                "[cmm] {name}: ops={} (naive={naive}, saved {}), depth={}",
                circ.op_count,
                naive - circ.op_count,
                circ.depth
            );
            assert!(circ.op_count < naive);
        }
        let dct8 = vvc_dct2_8x8();
        let dc = synthesize_cmm_shl(
            &dct8,
            CmmOptions {
                max_shift: 12,
                max_depth: Some(6),
            },
        );
        verify_cmm_circuit(&dct8, &dc).unwrap();
        assert!(dc.depth <= 6);
        let edge = vec![
            vec![0; 4],
            vec![1, 0, 0, 0],
            vec![0, -8, 0, 0],
            vec![-3, 6, -12, 24],
            vec![3, -6, 12, -24],
        ];
        let ce = synthesize_cmm_shl(&edge, CmmOptions::default());
        verify_cmm_circuit(&edge, &ce).unwrap();
        assert!(ce.output_map[0].reg.is_none() && ce.output_map[3].reg == ce.output_map[4].reg);
    }
}
