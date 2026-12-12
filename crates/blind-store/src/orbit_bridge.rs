//! Adapter for bindings whose quotient keys and cluster membership are defined
//! by the caller. Keep the original ordinal instead of re-indexing the atlas.

use crate::seq_search::{DyadicWeight, OrbitBatch, QuotientCluster};
use blind_bigint::Nat;
use blind_core::{census::EngineClass, Pool};
use blind_ir::RegionIr;
use std::sync::Arc;

/// Minimum PID, multiplicity, numerator and denominator exponent.
pub type ClusterPrior = (u64, u64, u128, u32);

/// Keep the batch private so only fields used by the caller are exposed.
/// The bridge owns query inputs for the duration of a streamed C call.
pub struct IndexedOrbit {
    batch: OrbitBatch<'static>,
    index: usize,
}

impl IndexedOrbit {
    pub fn new(
        seed: Vec<u64>,
        var_index: usize,
        prefixes: Vec<Vec<u64>>,
        limit: usize,
    ) -> Option<Self> {
        let convert = |row: Vec<u64>| row.into_iter().map(Nat::from_u64).collect::<Vec<_>>();
        let prefixes: Vec<_> = prefixes.into_iter().map(convert).collect();
        let batch =
            OrbitBatch::from_inputs(convert(seed).into(), var_index, prefixes.into(), limit)?;
        Some(Self { batch, index: 0 })
    }

    /// A rejected entry invalidates the batch.
    #[must_use]
    pub fn push(
        &mut self,
        pool: &mut Pool,
        ir: Arc<RegionIr>,
        (min_pid, pid_count, mantissa, shift): ClusterPrior,
    ) -> bool {
        if min_pid == 0 || pid_count == 0 || mantissa == 0 || shift > 64 {
            return false;
        }
        let id = self.index;
        self.index += 1;
        self.batch.push(
            pool,
            &QuotientCluster {
                quotient_hash: (id as u128).to_le_bytes(),
                min_pid: Nat::from_u64(min_pid),
                pid_count,
                weight: DyadicWeight::from_parts(mantissa, shift),
                width: ir.width,
                // Only a presentation field. Never classify or cache caller-owned
                // programs for the bridge, which returns ordinals instead.
                engine_class: EngineClass::TrivialNoOp,
                ir,
            },
        )
    }

    pub fn finish(self) -> Vec<OrbitRow> {
        self.batch
            .into_unformatted()
            .map(|r| {
                let matches = r
                    .matches
                    .into_iter()
                    .map(|m| {
                        let id = u128::from_le_bytes(m.quotient_hash) as usize;
                        (
                            id,
                            m.predicted_next.expect("orbit prediction")[0].to_le_bytes(),
                        )
                    })
                    .collect();
                let predictions = r
                    .next_predictions
                    .into_iter()
                    .map(|p| {
                        (
                            p.value.to_le_bytes(),
                            p.cluster_count,
                            p.pid_count,
                            parts(p.weight),
                            p.example_min_pid.to_u64().expect("bridge PID fits u64"),
                        )
                    })
                    .collect();
                (
                    r.matching_clusters,
                    r.matching_pids,
                    parts(r.matching_weight),
                    matches,
                    predictions,
                )
            })
            .collect()
    }
}

// Little-endian natural numbers avoid decimal conversion limits in either binding.
// Keep posterior formatting and cluster metadata in the caller's existing API.
type Weight = (u128, u32);
type Prediction = (Vec<u8>, u64, u64, Weight, u64);
pub type OrbitRow = (usize, u64, Weight, Vec<(usize, Vec<u8>)>, Vec<Prediction>);

fn parts(w: DyadicWeight) -> Weight {
    (w.weight_mantissa, w.weight_exp_shift)
}
