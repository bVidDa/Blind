use blind_bigint::Nat;
use blind_codec::Limits;
use blind_ir::{CompactOp, IrHash, RegionIr};
use std::sync::Arc;

use crate::d0::power::{CachedPlan, PowerPlanEntry, PowerProductEntry};
use crate::d0::{
    compile_leaf_matrix, GuardFlowPlan, LeafMatrix, LeafMatrixHash, MatrixHash, MatrixPowerPlan,
    NatMatrix, SupportGraph, SupportHash,
};
use crate::hierarchy::summary::ChildSummary;
use crate::pool::evict::{
    insert_cold, leaf_matrix_approx_bytes, update_min_pid, CacheEntry, EvictKey, GuardKey,
    HierEntry,
};
use crate::pool::pid_index::PidIndex;
use crate::pool::{Pool, MAX_LEAF_REL_VARS};

impl Pool {
    #[must_use]
    pub const fn first_zero_hits(&self) -> u64 {
        self.first_zero_hits
    }

    #[must_use]
    pub const fn first_zero_misses(&self) -> u64 {
        self.first_zero_misses
    }

    #[must_use]
    pub const fn pid_index(&self) -> &PidIndex {
        &self.pid_index
    }

    pub fn ir_entries(&self) -> impl Iterator<Item = (&IrHash, &Arc<RegionIr>)> {
        self.ir_cache.iter().map(|(h, e)| (h, &e.value.ir))
    }

    pub fn matrix_entries(&self) -> impl Iterator<Item = (&MatrixHash, &Arc<NatMatrix>)> {
        self.matrix_cache
            .iter()
            .filter(|(_, e)| !e.is_ephemeral())
            .map(|(h, e)| (h, &e.value))
    }

    pub fn support_entries(&self) -> impl Iterator<Item = (&SupportHash, &SupportGraph)> {
        self.support_cache
            .iter()
            .filter(|(_, e)| !e.is_ephemeral())
            .map(|(h, e)| (h, &e.value))
    }

    pub fn summary_entries(&self) -> impl Iterator<Item = (&IrHash, &ChildSummary)> {
        self.child_summaries.iter().map(|(h, e)| (h, &e.value))
    }

    pub fn d0_links(&self) -> impl Iterator<Item = (&IrHash, &(MatrixHash, SupportHash))> {
        self.ir_cache
            .iter()
            .filter_map(|(h, e)| e.value.d0_pair.as_deref().map(|p| (h, p)))
            .chain(self.d0_sub_links.iter())
    }

    pub fn pid_index_entries(&self) -> impl Iterator<Item = ((Nat, Limits), &IrHash)> {
        self.pid_index.forward.iter().map(|(a, h)| (a.to_key(), h))
    }

    pub fn dirty_ir_hashes(&self) -> impl Iterator<Item = &IrHash> {
        self.dirty_irs.iter()
    }

    pub fn dirty_matrix_hashes(&self) -> impl Iterator<Item = &MatrixHash> {
        self.dirty_matrices.iter()
    }

    pub fn dirty_support_hashes(&self) -> impl Iterator<Item = &SupportHash> {
        self.dirty_supports.iter()
    }

    pub fn dirty_summary_hashes(&self) -> impl Iterator<Item = &IrHash> {
        self.dirty_summaries.iter()
    }

    pub fn dirty_d0_link_hashes(&self) -> impl Iterator<Item = &IrHash> {
        self.dirty_d0_links.iter()
    }

    pub fn dirty_pid_index_entries(&self) -> impl Iterator<Item = ((Nat, Limits), &IrHash)> {
        self.pid_index.pending()
    }

    pub fn reverse_pid_entries(&self) -> impl Iterator<Item = (u8, [u8; 16], &Nat)> {
        self.reverse_matrix_pids
            .iter()
            .map(|(h, p)| (1u8, h.0, p))
            .chain(self.reverse_leaf_pids.iter().map(|(h, p)| (2u8, h.0, p)))
    }

    pub fn dirty_reverse_pid_entries(&self) -> impl Iterator<Item = (u8, [u8; 16], &Nat)> {
        self.dirty_reverse_pids.iter().filter_map(|&(kind, hash)| {
            let pid = match kind {
                1 => self.reverse_matrix_pids.get(&MatrixHash(hash)),
                2 => self.reverse_leaf_pids.get(&LeafMatrixHash(hash)),
                _ => None,
            }?;
            Some((kind, hash, pid))
        })
    }

    pub fn power_plan_entries(&self) -> impl Iterator<Item = (&MatrixHash, &MatrixPowerPlan)> {
        self.power_cache
            .plans
            .iter()
            .filter(|(_, e)| !e.ephemeral)
            .filter_map(|(h, e)| e.plan.persistent().map(|plan| (h, plan)))
    }

    pub fn dirty_power_plan_entries(
        &self,
    ) -> impl Iterator<Item = (&MatrixHash, &MatrixPowerPlan)> {
        self.dirty_power_plans.iter().filter_map(|h| {
            let plan = self.power_cache.plans.get(h)?.plan.persistent()?;
            Some((h, plan))
        })
    }

    pub fn power_product_entries(&self) -> impl Iterator<Item = (&(MatrixHash, Nat), &NatMatrix)> {
        self.power_cache
            .products
            .iter()
            .filter(|(_, e)| !e.ephemeral)
            .map(|(k, e)| (k, e.matrix.as_ref()))
    }

    pub fn dirty_power_product_entries(
        &self,
    ) -> impl Iterator<Item = (&(MatrixHash, Nat), &NatMatrix)> {
        self.dirty_power_products.iter().filter_map(|k| {
            self.power_cache
                .products
                .get(k)
                .map(|e| (k, e.matrix.as_ref()))
        })
    }

    pub fn leaf_matrix_entries(&self) -> impl Iterator<Item = (&IrHash, &LeafMatrix)> {
        self.leaf_matrices.iter().map(|(h, e)| (h, &e.value))
    }

    pub fn dirty_leaf_matrix_entries(&self) -> impl Iterator<Item = (&IrHash, &LeafMatrix)> {
        self.dirty_leaf_matrices
            .iter()
            .filter_map(|h| self.leaf_matrices.get(h).map(|e| (h, &e.value)))
    }

    pub fn guard_flow_entries(&self) -> impl Iterator<Item = (u8, [u8; 16], &GuardFlowPlan)> {
        self.guard_flows.iter().map(|(k, e)| {
            let (kind, hash) = match *k {
                GuardKey::Leaf(LeafMatrixHash(h)) => (1u8, h),
                GuardKey::Ir(IrHash(h)) => (2u8, h),
            };
            (kind, hash, &e.value)
        })
    }

    pub fn dirty_guard_flow_entries(&self) -> impl Iterator<Item = (u8, [u8; 16], &GuardFlowPlan)> {
        self.dirty_guard_flows.iter().filter_map(|&k| {
            let e = self.guard_flows.get(&k)?;
            let (kind, hash) = match k {
                GuardKey::Leaf(LeafMatrixHash(h)) => (1u8, h),
                GuardKey::Ir(IrHash(h)) => (2u8, h),
            };
            Some((kind, hash, &e.value))
        })
    }

    pub fn hier_entries(&self) -> impl Iterator<Item = (&IrHash, &HierEntry)> {
        self.hier_cache.iter().map(|(h, e)| (h, &e.value))
    }

    pub fn dirty_hier_entries(&self) -> impl Iterator<Item = (&IrHash, &HierEntry)> {
        self.dirty_hier.iter().filter_map(|h| {
            let e = self.hier_cache.get(h)?;
            (self.is_canonical_ir(h) && e.value.has_persisted_data()).then_some((h, &e.value))
        })
    }

    /// Insert a persisted `MatrixPowerPlan` (`slot=2..4`) without marking it dirty.
    pub fn insert_loaded_power_plan(&mut self, mat_hash: MatrixHash, plan: MatrixPowerPlan) {
        if self.power_cache.plans.contains_key(&mat_hash) {
            return;
        }
        let plan = CachedPlan::loaded(
            plan,
            self.matrix_cache.get(&mat_hash).map(|e| e.value.as_ref()),
        );
        let bytes = plan.approx_bytes();
        let ts = self.tick();
        self.tracked_bytes += bytes;
        self.power_cache.plans.insert(
            mat_hash,
            PowerPlanEntry {
                plan,
                bytes,
                last_used: ts,
                ephemeral: false,
            },
        );
        self.record_touch(ts, EvictKey::PowerPlan(mat_hash));
        self.stats.disk_loads += 1;
    }

    /// Use the same admission cost for bulk hydration and LRU accounting.
    #[must_use]
    pub fn power_product_bytes(mat: &NatMatrix) -> usize {
        mat.approx_bytes() + core::mem::size_of::<PowerProductEntry>() + 32
    }

    /// Insert a persisted materialized matrix power `M^T` (`slot=1`) without marking it dirty.
    pub fn insert_loaded_power_product(
        &mut self,
        mat_hash: MatrixHash,
        steps: Nat,
        mat: NatMatrix,
    ) {
        let key = (mat_hash, steps);
        if self.power_cache.products.contains_key(&key) {
            return;
        }
        let bytes = Self::power_product_bytes(&mat);
        let ts = self.tick();
        let mut id = (1u64 << 63) | (self.power_cache.product_ids.len() as u64);
        while self.power_cache.product_ids.contains_key(&id) {
            id = id.wrapping_add(1);
        }
        self.tracked_bytes += bytes;
        self.power_cache.product_ids.insert(id, key.clone());
        self.power_cache.products.insert(
            key,
            PowerProductEntry {
                id,
                matrix: Arc::new(mat),
                bytes,
                last_used: ts,
                ephemeral: false,
            },
        );
        self.record_touch(ts, EvictKey::PowerProduct(id));
        self.stats.disk_loads += 1;
    }

    #[must_use]
    pub fn leaf_matrix_bytes(lm: &LeafMatrix) -> usize {
        leaf_matrix_approx_bytes(lm)
    }

    /// Insert a persisted `LeafMatrix` ROBDD (`slot=80`) without marking it dirty.
    pub fn insert_loaded_leaf_matrix(&mut self, ir_hash: IrHash, lm: LeafMatrix) {
        if !self.ir_cache.contains_key(&ir_hash) {
            self.canonical_sub_irs.insert(ir_hash);
        }
        let b = leaf_matrix_approx_bytes(&lm);
        if let Some(ts) = insert_cold(
            &mut self.leaf_matrices,
            ir_hash,
            lm,
            b,
            &mut self.clock,
            &mut self.tracked_bytes,
        ) {
            self.record_touch(ts, EvictKey::LeafMatrix(ir_hash));
            self.stats.disk_loads += 1;
        }
    }

    /// Insert a persisted `GuardFlowPlan` (`slot=80`, `kind=1` for `LeafMatrixHash`, `kind=2` for `IrHash`).
    pub fn insert_loaded_guard_flow(&mut self, kind: u8, hash: [u8; 16], gf: GuardFlowPlan) {
        let key = match kind {
            1 => GuardKey::Leaf(LeafMatrixHash(hash)),
            2 => GuardKey::Ir(IrHash(hash)),
            _ => return,
        };
        let b = gf.approx_bytes();
        if let Some(ts) = insert_cold(
            &mut self.guard_flows,
            key,
            gf,
            b,
            &mut self.clock,
            &mut self.tracked_bytes,
        ) {
            self.record_touch(ts, EvictKey::GuardFlow(key));
            self.stats.disk_loads += 1;
        }
    }

    /// Insert a persisted `HierEntry` (`hier_entries` `slot=100..103`) without marking it dirty.
    pub fn insert_loaded_hier_entry(&mut self, ir_hash: IrHash, entry: HierEntry) {
        if !self.ir_cache.contains_key(&ir_hash) {
            self.canonical_sub_irs.insert(ir_hash);
        }
        let b = entry.approx_bytes();
        if let Some(ts) = insert_cold(
            &mut self.hier_cache,
            ir_hash,
            entry,
            b,
            &mut self.clock,
            &mut self.tracked_bytes,
        ) {
            self.record_touch(ts, EvictKey::Hier(ir_hash));
            self.stats.disk_loads += 1;
        }
    }

    pub(super) fn record_d0_reverse_pid(&mut self, ir: &RegionIr, canonical_pid: &Nat) {
        if ir.has_deltas || ir.has_calls || ir.depth != 0 {
            return;
        }
        let Some(ops) = ir.flat_ops() else {
            return;
        };
        if !ir.has_guards {
            let mhash = self
                .get_d0_link(&ir.ir_hash)
                .map(|&(mh, _)| mh)
                .unwrap_or_else(|| NatMatrix::from_d0_ops(ops, ir.width).hash);
            if update_min_pid(&mut self.reverse_matrix_pids, mhash, canonical_pid) {
                self.dirty_reverse_pids.insert((1, mhash.0));
            }
        } else {
            let h = self
                .leaf_matrices
                .get(&ir.ir_hash)
                .map(|e| e.value.hash)
                .or_else(|| {
                    compile_leaf_matrix(ops, ir.width, MAX_LEAF_REL_VARS).map(|lm| lm.hash)
                });
            if let Some(h) = h {
                if update_min_pid(&mut self.reverse_leaf_pids, h, canonical_pid) {
                    self.dirty_reverse_pids.insert((2, h.0));
                }
            }
        }
    }

    pub(super) fn get_or_compile_leaf_matrix(
        &mut self,
        ir_hash: IrHash,
        ops: &[CompactOp],
        width: usize,
        now: u64,
    ) -> Option<LeafMatrixHash> {
        if let Some(entry) = self.leaf_matrices.get_mut(&ir_hash) {
            entry.set_timestamp(now);
            let h = entry.value.hash;
            self.record_touch(now, EvictKey::LeafMatrix(ir_hash));
            return Some(h);
        }
        let lm = compile_leaf_matrix(ops, width, MAX_LEAF_REL_VARS)?;
        let h = lm.hash;
        self.insert_compiled_leaf_matrix(ir_hash, lm, now);
        Some(h)
    }

    pub(super) fn insert_compiled_leaf_matrix(
        &mut self,
        ir_hash: IrHash,
        lm: LeafMatrix,
        now: u64,
    ) {
        let bytes = leaf_matrix_approx_bytes(&lm);
        self.tracked_bytes += bytes;
        self.leaf_matrices.insert(
            ir_hash,
            CacheEntry {
                value: lm,
                bytes,
                last_used: now,
            },
        );
        if self.is_canonical_ir(&ir_hash) {
            self.dirty_leaf_matrices.insert(ir_hash);
        }
        self.record_touch(now, EvictKey::LeafMatrix(ir_hash));
    }

    pub(super) fn power_plan_sig(&self, mat_hash: &MatrixHash) -> Option<(usize, usize)> {
        let plan = self.power_cache.plans.get(mat_hash)?.plan.persistent()?;
        Some((
            plan.ch.as_ref().map_or(0, |c| 1 + c.poly_ladder.len()),
            plan.doubling_ladder.len(),
        ))
    }

    pub(super) fn note_power_mutations(
        &mut self,
        mat_hash: MatrixHash,
        steps: &Nat,
        had_prod: bool,
        prev_plan_sig: Option<(usize, usize)>,
    ) {
        if !had_prod {
            let key = (mat_hash, steps.clone());
            if self.power_cache.products.contains_key(&key) {
                self.dirty_power_products.insert(key);
            }
        }
        let new_plan_sig = self.power_plan_sig(&mat_hash);
        if new_plan_sig.is_some() && new_plan_sig != prev_plan_sig {
            self.dirty_power_plans.insert(mat_hash);
        }
    }

    pub(super) fn guard_flow_sig(&self, key: &GuardKey) -> Option<(usize, usize, usize)> {
        self.guard_flows.get(key).map(|e| {
            (
                e.value.face_count(),
                e.value.transition_count(),
                e.value.cycle_count(),
            )
        })
    }

    pub(super) fn note_guard_flow_mutation(
        &mut self,
        key: GuardKey,
        misses_before: u64,
        prev_sig: Option<(usize, usize, usize)>,
    ) {
        let allow_dirty = match key {
            GuardKey::Leaf(_) => true,
            GuardKey::Ir(ih) => self.is_canonical_ir(&ih),
        };
        if !allow_dirty {
            return;
        }
        let new_sig = self.guard_flow_sig(&key);
        if self.stats.guard_face_misses > misses_before
            || (new_sig.is_some() && new_sig != prev_sig)
        {
            self.dirty_guard_flows.insert(key);
        }
    }

    #[must_use]
    pub fn has_dirty(&self) -> bool {
        self.dirty_irs.iter().any(|h| self.ir_cache.contains_key(h))
            || self
                .dirty_matrices
                .iter()
                .any(|h| self.matrix_cache.contains_key(h))
            || self
                .dirty_supports
                .iter()
                .any(|h| self.support_cache.contains_key(h))
            || self
                .dirty_summaries
                .iter()
                .any(|h| self.child_summaries.contains_key(h))
            || self
                .dirty_d0_links
                .iter()
                .any(|h| self.get_d0_link(h).is_some())
            || self.pid_index.has_dirty()
            || !self.dirty_reverse_pids.is_empty()
            || self
                .dirty_power_plans
                .iter()
                .any(|h| self.power_plan_sig(h).is_some())
            || self
                .dirty_power_products
                .iter()
                .any(|k| self.power_cache.products.contains_key(k))
            || self
                .dirty_leaf_matrices
                .iter()
                .any(|h| self.leaf_matrices.contains_key(h))
            || self
                .dirty_guard_flows
                .iter()
                .any(|k| self.guard_flows.contains_key(k))
            || self.dirty_hier.iter().any(|h| {
                self.hier_cache
                    .get(h)
                    .is_some_and(|e| e.value.has_persisted_data())
            })
    }

    pub fn clear_dirty(&mut self) {
        self.dirty_irs.clear();
        self.dirty_matrices.clear();
        for sh in self.dirty_supports.drain() {
            if let Some(se) = self.support_cache.get_mut(&sh) {
                se.value.clear_dirty_first_zeros();
            }
        }
        self.dirty_summaries.clear();
        self.dirty_d0_links.clear();
        self.pid_index.clear_dirty();
        self.dirty_reverse_pids.clear();
        self.dirty_power_plans.clear();
        self.dirty_power_products.clear();
        self.dirty_leaf_matrices.clear();
        self.dirty_guard_flows.clear();
        self.dirty_hier.clear();
    }

    pub fn note_disk_save(&mut self, count: u64) {
        self.stats.disk_saves += count;
    }

    pub(crate) fn intern_matrix_only_opt(
        &mut self,
        mat: NatMatrix,
        persist: bool,
    ) -> (MatrixHash, SupportHash, Arc<NatMatrix>) {
        let mhash = mat.hash;
        let now = self.tick();
        let mat_arc = if let Some(entry) = self.matrix_cache.get_mut(&mhash) {
            entry.set_timestamp(now);
            let arc = Arc::clone(&entry.value);
            self.stats.matrix_hits += 1;
            if persist && entry.clear_ephemeral() {
                self.dirty_matrices.insert(mhash);
            }
            self.record_touch(now, EvictKey::Matrix(mhash));
            arc
        } else {
            if persist {
                self.stats.matrix_misses += 1;
            }
            let bytes = mat.approx_bytes();
            let arc = Arc::new(mat);
            self.tracked_bytes += bytes;
            self.matrix_cache.insert(
                mhash,
                CacheEntry::new_ephemeral(Arc::clone(&arc), bytes, now, !persist),
            );
            if persist {
                self.dirty_matrices.insert(mhash);
            }
            self.record_touch(now, EvictKey::Matrix(mhash));
            arc
        };
        let shash = crate::d0::SupportMatrix::from_nat_matrix(&mat_arc).hash;
        (mhash, shash, mat_arc)
    }

    pub(crate) fn intern_matrix_and_support_opt(
        &mut self,
        mat: NatMatrix,
        persist: bool,
    ) -> (MatrixHash, SupportHash, Arc<NatMatrix>) {
        let mhash = mat.hash;
        let now = self.tick();
        let mat_arc = if let Some(entry) = self.matrix_cache.get_mut(&mhash) {
            entry.set_timestamp(now);
            let arc = Arc::clone(&entry.value);
            self.stats.matrix_hits += 1;
            if persist && entry.clear_ephemeral() {
                self.dirty_matrices.insert(mhash);
            }
            self.record_touch(now, EvictKey::Matrix(mhash));
            arc
        } else {
            if persist {
                self.stats.matrix_misses += 1;
            }
            let bytes = mat.approx_bytes();
            let arc = Arc::new(mat);
            self.tracked_bytes += bytes;
            self.matrix_cache.insert(
                mhash,
                CacheEntry::new_ephemeral(Arc::clone(&arc), bytes, now, !persist),
            );
            if persist {
                self.dirty_matrices.insert(mhash);
            }
            self.record_touch(now, EvictKey::Matrix(mhash));
            arc
        };

        let smat = crate::d0::SupportMatrix::from_nat_matrix(&mat_arc);
        let shash = smat.hash;
        if let Some(entry) = self.support_cache.get_mut(&shash) {
            entry.set_timestamp(now);
            self.stats.support_hits += 1;
            if persist && entry.clear_ephemeral() {
                self.dirty_supports.insert(shash);
            }
            self.record_touch(now, EvictKey::Support(shash));
        } else {
            if persist {
                self.stats.support_misses += 1;
            }
            let sgraph = SupportGraph::new(smat);
            let bytes = sgraph.approx_bytes();
            self.tracked_bytes += bytes;
            self.support_cache.insert(
                shash,
                CacheEntry::new_ephemeral(sgraph, bytes, now, !persist),
            );
            if persist {
                self.dirty_supports.insert(shash);
            }
            self.record_touch(now, EvictKey::Support(shash));
        }

        (mhash, shash, mat_arc)
    }
}
