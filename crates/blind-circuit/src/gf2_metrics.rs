//! Deterministic hardware metrics for wide `GF(2)` XOR Straight-Line Programs (`cols <= 128`).
//!
//! Zero-float, `wasm32`-clean, exact structural cost evaluators:
//! - [`Gf2HardwareMetrics::sxor_count`]: in-place sequential XOR (s-XOR) cost, counting 1 op
//!   when either operand is at its last live use (not a pinned circuit output) and 2 ops
//!   (1 register copy + 1 in-place XOR) when both operands remain live after the gate.
//! - [`Gf2HardwareMetrics::xor3_count`]: maximum number of 3-input `XOR3` gates obtainable by
//!   folding `t = a ^ b; y = t ^ c` chains where `fanout(t) == 1` and `t` is not an output.
//!   Because eligible `t -> y` edges form a rooted forest, post-order (topological) greedy
//!   matching is provably maximum-cardinality optimal.

use serde::{Deserialize, Serialize};

use super::gf2_wide::Gf2CircuitWide;
use super::Gf2Circuit;

/// Deterministic hardware cost metrics for a `GF(2)` XOR circuit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2HardwareMetrics {
    /// In-place sequential XOR cost (register overwrite on last live use + minimal copies).
    pub sxor_count: usize,
    /// Number of 3-input `XOR3` gates formed by optimal folding of fanout-1 `XOR2` chains.
    pub xor3_count: usize,
}

impl Gf2HardwareMetrics {
    /// Total gate count (`XOR2 + XOR3`) remaining after folding `xor3_count` chains.
    #[inline]
    pub const fn folded_gate_count(self, xor2_total: usize) -> usize {
        xor2_total.saturating_sub(self.xor3_count)
    }

    /// Number of residual 2-input `XOR2` gates remaining after folding `xor3_count` chains.
    #[inline]
    pub const fn residual_xor2_count(self, xor2_total: usize) -> usize {
        xor2_total.saturating_sub(self.xor3_count.saturating_mul(2))
    }
}

/// Computes exact deterministic hardware metrics (`sxor_count`, `xor3_count`) for a wide
/// `GF(2)` XOR circuit (`cols <= 128`).
pub fn compute_gf2_metrics_wide(circuit: &Gf2CircuitWide) -> Gf2HardwareMetrics {
    let cols = circuit.cols;
    let num_ops = circuit.ops.len();
    if num_ops == 0 {
        return Gf2HardwareMetrics {
            sxor_count: 0,
            xor3_count: 0,
        };
    }

    let total = cols + num_ops;
    let mut is_out = vec![false; total];
    for out in &circuit.output_map {
        if let Some(r) = out.reg {
            if r < total {
                is_out[r] = true;
            }
        }
    }

    let mut fanout = vec![0usize; total];
    let mut last_use: Vec<Option<usize>> = vec![None; total];
    for (idx, op) in circuit.ops.iter().enumerate() {
        fanout[op.lhs] += 1;
        fanout[op.rhs] += 1;
        last_use[op.lhs] = Some(idx);
        last_use[op.rhs] = Some(idx);
    }

    // 1. Sequential in-place XOR (s-XOR) cost.
    //    If either operand dies at gate `idx` (last use and not a pinned circuit output),
    //    the gate overwrites that operand in-place at cost 1. Otherwise 1 copy is required (cost 2).
    let mut sxor_count = 0usize;
    for (idx, op) in circuit.ops.iter().enumerate() {
        let lhs_dies = !is_out[op.lhs] && last_use[op.lhs] == Some(idx);
        let rhs_dies = !is_out[op.rhs] && last_use[op.rhs] == Some(idx);
        sxor_count += if lhs_dies || rhs_dies { 1 } else { 2 };
    }

    // 2. Greedy-optimal `XOR3` folding of `t = a ^ b; y = t ^ c` with `fanout(t) == 1`.
    //    Iterating in topological order `0..num_ops` performs post-order maximum matching on
    //    the rooted forest of eligible `t -> y` edges.
    let mut folded = vec![false; total];
    let mut xor3_count = 0usize;
    for op in &circuit.ops {
        let dst = op.dst;
        let can_fold_lhs =
            op.lhs >= cols && !is_out[op.lhs] && fanout[op.lhs] == 1 && !folded[op.lhs];
        if can_fold_lhs {
            folded[op.lhs] = true;
            folded[dst] = true;
            xor3_count += 1;
            continue;
        }
        let can_fold_rhs =
            op.rhs >= cols && !is_out[op.rhs] && fanout[op.rhs] == 1 && !folded[op.rhs];
        if can_fold_rhs {
            folded[op.rhs] = true;
            folded[dst] = true;
            xor3_count += 1;
        }
    }

    Gf2HardwareMetrics {
        sxor_count,
        xor3_count,
    }
}

/// Computes exact deterministic hardware metrics for a narrow `u64` [`Gf2Circuit`].
pub fn compute_gf2_metrics(circuit: &Gf2Circuit) -> Gf2HardwareMetrics {
    compute_gf2_metrics_wide(&Gf2CircuitWide::from_gf2_circuit(circuit))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Gf2OutputWide, Gf2XorOpWide};

    fn wide_from_ops(cols: usize, ops: &[(usize, usize)], outputs: &[usize]) -> Gf2CircuitWide {
        let mut regs: Vec<u128> = (0..cols).map(|j| 1u128 << j).collect();
        let mut wide_ops = Vec::with_capacity(ops.len());
        for (idx, &(a, b)) in ops.iter().enumerate() {
            let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
            let mask = regs[lhs] ^ regs[rhs];
            let dst = cols + idx;
            regs.push(mask);
            wide_ops.push(Gf2XorOpWide {
                dst,
                lhs,
                rhs,
                mask,
            });
        }
        let output_map = outputs
            .iter()
            .map(|&r| Gf2OutputWide {
                target_mask: regs[r],
                reg: Some(r),
            })
            .collect();
        Gf2CircuitWide {
            rows: outputs.len(),
            cols,
            xor_count: wide_ops.len(),
            ops: wide_ops,
            output_map,
            proved_optimal: false,
        }
    }

    #[test]
    fn empty_and_single_gate_metrics() {
        let empty = wide_from_ops(4, &[], &[0, 1]);
        let m0 = compute_gf2_metrics_wide(&empty);
        assert_eq!(
            m0,
            Gf2HardwareMetrics {
                sxor_count: 0,
                xor3_count: 0
            }
        );

        // r2 = r0 ^ r1, output [r2]: both inputs die -> sxor=1, xor3=0.
        let c1 = wide_from_ops(2, &[(0, 1)], &[2]);
        let m1 = compute_gf2_metrics_wide(&c1);
        assert_eq!(
            m1,
            Gf2HardwareMetrics {
                sxor_count: 1,
                xor3_count: 0
            }
        );

        // r2 = r0 ^ r1, outputs [r0, r1, r2]: both inputs pinned -> copy needed -> sxor=2.
        let c2 = wide_from_ops(2, &[(0, 1)], &[0, 1, 2]);
        let m2 = compute_gf2_metrics_wide(&c2);
        assert_eq!(
            m2,
            Gf2HardwareMetrics {
                sxor_count: 2,
                xor3_count: 0
            }
        );
    }

    #[test]
    fn xor3_chain_and_tree_folding_optimal() {
        // 5-input chain: t0=x0^x1, t1=t0^x2, t2=t1^x3, y=t2^x4 (4 XOR2 -> 2 XOR3, sxor=4).
        let chain5 = wide_from_ops(5, &[(0, 1), (5, 2), (6, 3), (7, 4)], &[8]);
        let m_chain = compute_gf2_metrics_wide(&chain5);
        assert_eq!(m_chain.sxor_count, 4);
        assert_eq!(m_chain.xor3_count, 2);
        assert_eq!(m_chain.folded_gate_count(chain5.xor_count), 2);
        assert_eq!(m_chain.residual_xor2_count(chain5.xor_count), 0);

        // Fanout-2 intermediate cannot fold: t0=x0^x1, y0=t0^x2, y1=t0^x3 -> xor3=0.
        let shared = wide_from_ops(4, &[(0, 1), (4, 2), (4, 3)], &[5, 6]);
        let m_shared = compute_gf2_metrics_wide(&shared);
        assert_eq!(m_shared.xor3_count, 0);
        // Gate 0: x0,x1 die (sxor 1); Gate 1: x2 dies (sxor 1); Gate 2: t0,x3 die (sxor 1).
        assert_eq!(m_shared.sxor_count, 3);

        // 4-input balanced tree: t0=x0^x1, t1=x2^x3, y=t0^t1 -> 1 XOR3 + 1 XOR2.
        let tree4 = wide_from_ops(4, &[(0, 1), (2, 3), (4, 5)], &[6]);
        let m_tree = compute_gf2_metrics_wide(&tree4);
        assert_eq!(m_tree.xor3_count, 1);
        assert_eq!(m_tree.sxor_count, 3);
    }
}
