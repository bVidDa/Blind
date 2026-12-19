//! Standalone Zero-`axiom`, Zero-`sorry`, Zero-`native_decide`, Zero-Mathlib Lean 4.37.0
//! Proof Exporter for the `k >= 3` Universality Lower Bound of Flat `L0` (`all_771_k2_primes_decidable`).
//!
//! Enumerates all `30,105` canonical `k = 2` L0 programs across all of `N` (`PID 19..=6,546,114`),
//! extracts all `771` irreducible `k = 2` primes (widths `2..=8`), synthesizes a verified
//! decidability witness for every prime (`66` `ZeroDelta` + `705` `WeightedBoundedCoreMass` =
//! `562` unit-total + `127` unit-core + `16` weighted in `{1,2,3}^core`), and exports the
//! kernel-audited `lean/BlindTheory/Theorems/TwoOpDecidable.lean` module via `include_str!`.

use blind_ir::CompactOp;

use crate::l0::prime_frontier::decode_l0_u64_to_compact;
use crate::l0::prime_sieve::prime_decompose;

const MIN_K2_PID: u64 = 19;
const MAX_K2_PID: u64 = 6_546_114;

const EMPTY_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

const TWO_OP_DECIDABLE_LEAN: &str =
    include_str!("../../../../lean/BlindTheory/Theorems/TwoOpDecidable.lean");

/// Decidability witness class for an irreducible `k = 2` L0 prime.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TwoOpWitness {
    /// Zero active deltas (both ops have `nsrc == 1`): support mask evolves as a `2^w` DFA.
    ZeroDelta,
    /// Per-op non-increasing weighted core mass (`wt[v] > 0` for core, `0` for monotone latches).
    Weighted(Vec<u8>),
}

/// One canonical irreducible `k = 2` L0 prime together with its verified decidability witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoOpPrimeWitness {
    pub pid: u64,
    pub width: usize,
    pub ops: [CompactOp; 2],
    pub witness: TwoOpWitness,
}

/// Exact census breakdown across all canonical `k = 2` L0 programs in `N`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoOpCensusSummary {
    pub total_k2: usize,
    pub total_primes: usize,
    pub zero_delta: usize,
    pub unit_total: usize,
    pub unit_core: usize,
    pub weighted: usize,
}

fn check_weight_vec(ops: &[CompactOp; 2], width: usize, src_mask: u16, wt: &[u8]) -> bool {
    if wt.len() != width {
        return false;
    }
    for (v, &w) in wt.iter().enumerate().take(width) {
        if ((src_mask >> v) & 1 != 0) && w == 0 {
            return false;
        }
    }
    ops.iter().all(|op| {
        let loss: u32 = op
            .src_slice()
            .iter()
            .map(|&s| u32::from(wt[s as usize]))
            .sum();
        let gain: u32 = op
            .target_slice()
            .iter()
            .map(|&t| u32::from(wt[t as usize]))
            .sum();
        gain <= loss
    })
}

fn synthesize_witness(ops: &[CompactOp; 2], width: usize) -> Option<(TwoOpWitness, u8)> {
    if ops.iter().all(|op| !op.is_delta()) {
        return Some((TwoOpWitness::ZeroDelta, 0));
    }
    let mut src_mask = 0u16;
    for op in ops {
        for &s in op.src_slice() {
            src_mask |= 1u16 << s;
        }
    }
    let ones = vec![1u8; width];
    if check_weight_vec(ops, width, src_mask, &ones) {
        return Some((TwoOpWitness::Weighted(ones), 1));
    }
    let unit_core: Vec<u8> = (0..width)
        .map(|v| u8::from((src_mask >> v) & 1 != 0))
        .collect();
    if check_weight_vec(ops, width, src_mask, &unit_core) {
        return Some((TwoOpWitness::Weighted(unit_core), 2));
    }
    let core_vars: Vec<usize> = (0..width).filter(|&v| (src_mask >> v) & 1 != 0).collect();
    let total = 3usize.pow(core_vars.len() as u32);
    let mut wt = vec![0u8; width];
    for code in 0..total {
        let mut c = code;
        for &v in &core_vars {
            wt[v] = 1 + (c % 3) as u8;
            c /= 3;
        }
        if check_weight_vec(ops, width, src_mask, &wt) {
            return Some((TwoOpWitness::Weighted(wt), 3));
        }
    }
    None
}

/// Enumerate all `30,105` canonical `k = 2` L0 programs (`PID 19..=6,546,114`), filter to the
/// `771` irreducible primes, and synthesize a verified witness for every single prime.
#[must_use]
pub fn enumerate_all_771_k2_primes_with_witnesses() -> (Vec<TwoOpPrimeWitness>, TwoOpCensusSummary)
{
    let mut buf = [EMPTY_OP; 32];
    let mut out = Vec::with_capacity(771);
    let mut summary = TwoOpCensusSummary {
        total_k2: 0,
        total_primes: 0,
        zero_delta: 0,
        unit_total: 0,
        unit_core: 0,
        weighted: 0,
    };
    for pid in MIN_K2_PID..=MAX_K2_PID {
        let Some((len, width)) = decode_l0_u64_to_compact(pid, &mut buf) else {
            continue;
        };
        if len != 2 {
            continue;
        }
        summary.total_k2 += 1;
        let ops = [buf[0], buf[1]];
        if !prime_decompose(&ops, width).is_irreducible_prime {
            continue;
        }
        summary.total_primes += 1;
        let (witness, bucket) = synthesize_witness(&ops, width).expect(
            "every irreducible k=2 L0 prime has a ZeroDelta or WeightedBoundedCoreMass witness",
        );
        match bucket {
            0 => summary.zero_delta += 1,
            1 => summary.unit_total += 1,
            2 => summary.unit_core += 1,
            _ => summary.weighted += 1,
        }
        out.push(TwoOpPrimeWitness {
            pid,
            width,
            ops,
            witness,
        });
    }
    (out, summary)
}

/// Export the complete standalone Lean 4.37.0 proof (`namespace BlindTwoOpDecidable`) discharging
/// all `771 / 771` irreducible `k = 2` L0 primes via kernel `decide` (zero `sorry`, zero custom
/// `axiom`, zero `native_decide`, zero Mathlib).
#[must_use]
pub fn export_two_op_decidable_lean4() -> String {
    TWO_OP_DECIDABLE_LEAN.to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_op_decidable_census_and_lean4_export_clean() {
        let (primes, sum) = enumerate_all_771_k2_primes_with_witnesses();
        assert_eq!(sum.total_k2, 30_105);
        assert_eq!(sum.total_primes, 771);
        assert_eq!(primes.len(), 771);
        assert_eq!(sum.zero_delta, 66);
        assert_eq!(sum.unit_total, 562);
        assert_eq!(sum.unit_core, 127);
        assert_eq!(sum.weighted, 16);
        assert_eq!(
            sum.zero_delta + sum.unit_total + sum.unit_core + sum.weighted,
            771
        );

        let lean = export_two_op_decidable_lean4();
        assert!(!lean.contains("sorry"), "Lean export must have zero sorry");
        assert!(
            !lean.contains("axiom "),
            "Lean export must have zero custom axioms"
        );
        assert!(
            !lean.contains("native_decide"),
            "Lean export must not use native_decide"
        );
        assert!(
            !lean.contains("Mathlib"),
            "Lean export must not depend on Mathlib"
        );
        assert!(
            !lean.contains("set_option linter."),
            "Lean export must not suppress linters"
        );
        assert!(lean.contains("theorem zero_delta_decidable"));
        assert!(lean.contains("theorem weighted_bounded_core_mass_decidable"));
        assert!(lean.contains("theorem check_prime_sound"));
        assert!(lean.contains("theorem all_771_count"));
        assert!(lean.contains("theorem all_771_k2_primes_decidable"));

        // Anti-drift check: every single enumerated k=2 prime PID must appear in TwoOpDecidable.lean
        for item in &primes {
            let needle = format!("(⟨{}, {}, ", item.pid, item.width);
            assert!(
                lean.contains(&needle),
                "TwoOpDecidable.lean missing enumerated prime PID {} (width={})",
                item.pid,
                item.width
            );
        }
    }
}
