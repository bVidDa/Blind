use std::sync::Arc;

use blind_ir::CompactOp;
use rustc_hash::FxHashMap;

use crate::d0::crt::{ComponentOrbitPlan, FacePowerPlan};
use crate::d0::matrix::NatMatrix;
use crate::d0::support::{MaskKey, SupportMatrix};

use super::GuardFlowPlan;

#[derive(Clone, Debug)]
pub(super) struct CrtOrbitState {
    pub(super) plan: Box<ComponentOrbitPlan>,
    pub(super) hint_t: u128,
    pub(super) last_t0: u128,
    pub(super) event_key: (Option<usize>, Vec<u64>),
    pub(super) all_conj: Vec<u64>,
    pub(super) zero_next: Option<u128>,
    pub(super) conj_next: Vec<Option<u128>>,
}

#[derive(Clone, Debug)]
pub(super) struct CrtFaceCache {
    pub(super) exec: Option<Arc<FacePowerPlan>>,
    pub(super) wz: u64,
    pub(super) face_conj: Box<[u64]>,
    pub(super) orbit: Option<Box<CrtOrbitState>>,
}

/// Compiled support matrix, active unguarded ops, and op-activity signature for a face.
#[derive(Clone, Debug)]
pub(crate) struct CompiledFace {
    pub(crate) support: SupportMatrix,
    pub(crate) ops: Box<[CompactOp]>,
    pub(crate) active_sig: Box<[u64]>,
}

/// Consolidated per-`MaskKey` entry replacing 7 separate hash maps in `GuardFlowPlan`.
/// All 5 fields are nullable pointers (`size_of::<FaceEntry>() == 40`).
#[derive(Clone, Debug, Default)]
pub(crate) struct FaceEntry {
    pub(crate) matrix: Option<Arc<NatMatrix>>,
    pub(crate) compiled: Option<Box<CompiledFace>>,
    pub(crate) watches: Option<Box<(u64, Box<[u64]>)>>,
    pub(crate) transition: Option<Box<(MaskKey, Arc<NatMatrix>)>>,
    pub(crate) cycle: Option<Box<(usize, Arc<NatMatrix>)>>,
}

/// Consolidated per-active-signature entry replacing `active_matrices` + `active_execs`.
#[derive(Clone, Debug, Default)]
pub(crate) struct ActiveEntry {
    pub(crate) matrix: Option<Arc<NatMatrix>>,
    pub(crate) exec: Option<Arc<FacePowerPlan>>,
}

impl GuardFlowPlan {
    /// Iterate over all materialized face matrices `(mask, matrix)`.
    pub fn faces_iter(&self) -> impl Iterator<Item = (&MaskKey, &Arc<NatMatrix>)> {
        self.face_table
            .iter()
            .filter_map(|(k, e)| e.matrix.as_ref().map(|m| (k, m)))
    }

    /// Iterate over all cached face transitions `(mask, (next_mask, matrix))`.
    pub fn transitions_iter(
        &self,
    ) -> impl Iterator<Item = (&MaskKey, (&MaskKey, &Arc<NatMatrix>))> {
        self.face_table
            .iter()
            .filter_map(|(k, e)| e.transition.as_deref().map(|(nk, m)| (k, (nk, m))))
    }

    /// Iterate over all cached mask cycles `(mask, (cycle_len, matrix))`.
    pub fn cycles_iter(&self) -> impl Iterator<Item = (&MaskKey, (usize, &Arc<NatMatrix>))> {
        self.face_table
            .iter()
            .filter_map(|(k, e)| e.cycle.as_deref().map(|(len, m)| (k, (*len, m))))
    }

    /// Insert a materialized face matrix for `key`.
    pub fn insert_face(&mut self, key: MaskKey, mat: Arc<NatMatrix>) {
        self.face_table.entry(key).or_default().matrix = Some(mat);
    }

    /// Insert a cached face transition `(key -> next, mat)`.
    pub fn insert_transition(&mut self, key: MaskKey, next: MaskKey, mat: Arc<NatMatrix>) {
        self.face_table.entry(key).or_default().transition = Some(Box::new((next, mat)));
    }

    /// Insert a cached mask cycle `(key, len, mat)`.
    pub fn insert_cycle(&mut self, key: MaskKey, len: usize, mat: Arc<NatMatrix>) {
        self.face_table.entry(key).or_default().cycle = Some(Box::new((len, mat)));
    }

    /// Number of materialized face matrices.
    #[must_use]
    pub fn face_count(&self) -> usize {
        self.face_table
            .values()
            .filter(|e| e.matrix.is_some())
            .count()
    }

    /// Number of cached transitions.
    #[must_use]
    pub fn transition_count(&self) -> usize {
        self.face_table
            .values()
            .filter(|e| e.transition.is_some())
            .count()
    }

    /// Number of cached mask cycles.
    #[must_use]
    pub fn cycle_count(&self) -> usize {
        self.face_table
            .values()
            .filter(|e| e.cycle.is_some())
            .count()
    }

    /// Number of deduplicated active-op matrices.
    #[must_use]
    pub fn active_matrix_count(&self) -> usize {
        self.active_table
            .values()
            .filter(|e| e.matrix.is_some())
            .count()
    }

    #[inline]
    pub(crate) fn face_support(&self, key: &MaskKey) -> &SupportMatrix {
        &self.face_table[key]
            .compiled
            .as_deref()
            .expect("face support compiled")
            .support
    }

    #[inline]
    pub(crate) fn face_ops(&self, key: &MaskKey) -> &[CompactOp] {
        &self.face_table[key]
            .compiled
            .as_deref()
            .expect("face ops compiled")
            .ops
    }

    #[inline]
    pub(crate) fn face_exec(&self, key: &MaskKey) -> Option<Arc<FacePowerPlan>> {
        let sig = &self.face_table[key]
            .compiled
            .as_deref()
            .expect("face sig compiled")
            .active_sig;
        self.active_table[sig.as_ref()].exec.clone()
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let mut total = core::mem::size_of::<Self>()
            + self.relevant_mask.approx_bytes()
            + self.ops.capacity() * core::mem::size_of::<CompactOp>();
        for e in self.face_table.values() {
            if let Some(ref m) = e.matrix {
                total += m.approx_bytes() + 16;
            }
            if let Some(ref cf) = e.compiled {
                total += core::mem::size_of::<CompiledFace>()
                    + cf.support.approx_bytes()
                    + cf.ops.len() * core::mem::size_of::<CompactOp>()
                    + cf.active_sig.len() * 8;
            }
            if let Some(ref w) = e.watches {
                total += core::mem::size_of::<(u64, Box<[u64]>)>() + w.1.len() * 8;
            }
            if let Some(ref t) = e.transition {
                total += core::mem::size_of::<(MaskKey, Arc<NatMatrix>)>()
                    + t.0.approx_bytes()
                    + t.1.approx_bytes();
            }
            if let Some(ref c) = e.cycle {
                total += core::mem::size_of::<(usize, Arc<NatMatrix>)>() + c.1.approx_bytes();
            }
        }
        if let Some(ref crt) = self.crt_cache {
            total += core::mem::size_of::<FxHashMap<u64, Box<CrtFaceCache>>>()
                + crt.capacity() * (core::mem::size_of::<(u64, Box<CrtFaceCache>)>() + 1);
            for c in crt.values() {
                total += core::mem::size_of::<CrtFaceCache>() + c.face_conj.len() * 8;
                if let Some(ref o) = c.orbit {
                    total += core::mem::size_of::<CrtOrbitState>()
                        + core::mem::size_of::<ComponentOrbitPlan>()
                        + o.event_key.1.capacity() * 8
                        + o.all_conj.capacity() * 8
                        + o.conj_next.capacity() * core::mem::size_of::<Option<u128>>();
                }
            }
        }
        total
    }

    #[inline]
    pub(crate) fn table_overhead_bytes(&self) -> usize {
        self.face_table.capacity() * (core::mem::size_of::<(MaskKey, FaceEntry)>() + 1)
            + self.active_table.capacity() * (core::mem::size_of::<(Box<[u64]>, ActiveEntry)>() + 1)
            + self.active_table.keys().map(|k| k.len() * 8).sum::<usize>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pool::budget::IrEntry;
    use crate::pool::HierEntry;
    use crate::Pool;
    use blind_bigint::Nat;
    use blind_codec::Limits;

    #[test]
    fn compact_struct_layouts_and_pool_memory_kpis() {
        #[cfg(target_pointer_width = "64")]
        {
            assert!(core::mem::size_of::<GuardFlowPlan>() <= 160);
            assert_eq!(core::mem::size_of::<FaceEntry>(), 40);
            assert_eq!(core::mem::size_of::<ActiveEntry>(), 16);
            assert_eq!(core::mem::size_of::<HierEntry>(), 40);
            assert_eq!(core::mem::size_of::<IrEntry>(), 40);
        }

        // KPI 1: 5,000 L0 PIDs analyze at 10M+
        let mut p_an = Pool::default();
        let l0 = Limits::l0();
        for pid in 10_000_000u64..10_005_000 {
            let _ = p_an.analyze(&Nat::from_u64(pid), &l0, None).unwrap();
        }
        let b_5k = p_an.stats().tracked_bytes;
        assert!(
            b_5k <= 5_500_000,
            "5k L0 analyze tracked_bytes {b_5k} exceeded 5.5 MB target"
        );

        // KPI 2a: 2,000 L0 PIDs + eval(T=1000)
        let mut p_l0 = Pool::default();
        let t1000 = Nat::from_u64(1000);
        for pid in 10_000_000u64..10_002_000 {
            let ir = p_l0.analyze(&Nat::from_u64(pid), &l0, None).unwrap();
            let st = vec![Nat::from_u64(3); ir.width];
            let _ = p_l0.evaluate(&ir, &st, &t1000, None);
        }
        let b_2k_l0 = p_l0.stats().tracked_bytes;

        // KPI 2b: 2,000 Canonical PIDs + eval(T=1000)
        let mut p_can = Pool::default();
        let def = Limits::default();
        for pid in 10_000_000u64..10_002_000 {
            let ir = p_can.analyze(&Nat::from_u64(pid), &def, None).unwrap();
            let st = vec![Nat::from_u64(3); ir.width];
            let _ = p_can.evaluate(&ir, &st, &t1000, None);
        }
        let b_2k_can = p_can.stats().tracked_bytes;
        assert!(
            b_2k_l0 <= 5_800_000 && b_2k_can <= 6_300_000,
            "2k eval tracked_bytes exceeded targets: l0={b_2k_l0}, can={b_2k_can}"
        );
    }
}
