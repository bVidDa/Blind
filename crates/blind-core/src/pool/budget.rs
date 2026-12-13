//! Real Pool RAM accounting, per-entry overhead constants, explicit compaction (`shrink_to_fit`),
//! and amortized auto-compaction under `enforce_budget()`.

use core::mem::size_of;
use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_ir::{CompactOp, ComponentPart, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::d0::{
    GuardFlowPlan, LeafMatrix, LeafMatrixHash, LeafNode, MaskKey, MatrixHash, NatMatrix,
    SupportMatrix,
};
use crate::hierarchy::summary::ChildSummary;
use crate::l0::phase_atlas::PhaseAtlas;
use crate::pool::evict::{CacheEntry, CachedDecomp, EvictKey, GuardKey, HierEntry};
use crate::pool::pid_index::Alias;
use crate::pool::Pool;

/// Eviction burst threshold before amortized auto-compaction checks cache capacities.
pub(crate) const AUTO_SHRINK_EVICTION_THRESHOLD: u64 = 4096;

/// Minimum live entry floor used in the `capacity > 4 * len.max(64)` bloat heuristic.
pub(crate) const COMPACT_MIN_LEN_FLOOR: usize = 64;

/// Per-entry overhead (in bytes) for an `Arc<T>` control block (strong + weak counts).
pub(crate) const ARC_CONTROL_BYTES: usize = 2 * size_of::<usize>();

/// Per-entry overhead for an `EvictHeap` slot (`Reverse<(u64, EvictKey)>`) including average
/// slack for lazy stale touches (`~1.5x` occupancy).
pub(crate) const EVICT_SLOT_BYTES: usize =
    size_of::<core::cmp::Reverse<(u64, EvictKey)>>() + (size_of::<EvictKey>() >> 1);

/// Hashbrown table slot overhead at average fill between power-of-2 resizes (`~1.5x` slot + ctrl).
#[inline]
const fn map_entry_overhead<K, V>() -> usize {
    let slot = size_of::<(K, V)>() + 1;
    slot + (slot >> 1)
}

#[inline]
const fn set_entry_overhead<K>() -> usize {
    let slot = size_of::<K>() + 1;
    slot + (slot >> 1)
}

// Each additional key needs a forward slot, an alias in a growable owner
// list, and (for arbitrary Limits) a boxed key. Reserve the latter even for
// compact aliases so we need no per-owner counter or extra map.
const EXTRA_PID_BYTES: usize = map_entry_overhead::<(Nat, Limits), IrHash>()
    + 2 * size_of::<Alias>()
    + size_of::<(Nat, Limits)>();

/// Per-entry overhead for `ir_cache` (`FxHashMap<IrHash, CacheEntry<Arc<RegionIr>>>`
/// + `Arc` control block + `PidIndex` forward/dirty/clean owners + `canonical_irs` + `dirty_irs`
/// + `ir_min_pid` + `d0_ir_to_pair` + `evict_heap` slot + amortized `L0PlanCache` table/Arc slot).
pub(crate) const IR_ENTRY_OVERHEAD: usize = map_entry_overhead::<IrHash, CacheEntry<Arc<RegionIr>>>()
    + ARC_CONTROL_BYTES
    + map_entry_overhead::<(Nat, Limits), IrHash>()
    + 2 * map_entry_overhead::<IrHash, [usize; 4]>() // PidIndex dirty + clean owners
    + set_entry_overhead::<IrHash>() // canonical_irs
    + set_entry_overhead::<IrHash>() // dirty_irs
    + map_entry_overhead::<IrHash, Nat>() // ir_min_pid
    + map_entry_overhead::<IrHash, CacheEntry<[usize; 2]>>() // amortized L0PlanCache slot
    + ARC_CONTROL_BYTES // amortized Arc<L0Plan> control block
    + 2 * EVICT_SLOT_BYTES
    + 256; // allocator rounding + uncounted L0Plan mask vectors + ProgramRegistry slot overhead

/// Per-entry overhead for `decomp_cache` (`FxHashMap<IrHash, CacheEntry<CachedDecomp>>` + `evict_heap`).
pub(crate) const DECOMP_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<IrHash, CacheEntry<CachedDecomp>>() + EVICT_SLOT_BYTES + 32;

/// Per-entry overhead for `leaf_matrices` (`FxHashMap<IrHash, CacheEntry<LeafMatrix>>`
/// + dirty set + `reverse_leaf_pids` + `evict_heap`).
pub(crate) const LEAF_MATRIX_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<IrHash, CacheEntry<LeafMatrix>>()
        + set_entry_overhead::<IrHash>()
        + map_entry_overhead::<LeafMatrixHash, Nat>()
        + EVICT_SLOT_BYTES;

/// Per-entry overhead for `guard_flows` (`FxHashMap<GuardKey, CacheEntry<GuardFlowPlan>>`
/// + dirty set + `evict_heap`).
pub(crate) const GUARD_FLOW_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<GuardKey, CacheEntry<GuardFlowPlan>>()
        + set_entry_overhead::<GuardKey>()
        + EVICT_SLOT_BYTES;

/// Per-entry overhead for `child_summaries` (`FxHashMap<IrHash, CacheEntry<ChildSummary>>`
/// + dirty set + `evict_heap`).
pub(crate) const SUMMARY_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<IrHash, CacheEntry<ChildSummary>>()
        + set_entry_overhead::<IrHash>()
        + EVICT_SLOT_BYTES;

/// Per-entry overhead for `hier_cache` (`FxHashMap<IrHash, CacheEntry<HierEntry>>` + `evict_heap`).
pub(crate) const HIER_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<IrHash, CacheEntry<HierEntry>>() + EVICT_SLOT_BYTES;

/// Per-entry overhead for `phase_atlases` (`FxHashMap<(IrHash, usize), CacheEntry<Arc<PhaseAtlas>>>`
/// + `Arc` control block + LRU heap slot with lazy-touch slack).
pub(crate) const PHASE_ATLAS_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<(IrHash, usize), CacheEntry<Arc<PhaseAtlas>>>()
        + ARC_CONTROL_BYTES
        + 2 * size_of::<core::cmp::Reverse<(u64, IrHash, usize)>>();

/// Compute tracked bytes for a runtime-interned `RegionIr`.
/// When admitting the sole IR into an empty cache whose `max_ram_bytes` was sized tightly to
/// fit that single IR's payload (`base <= max_ram_bytes < base + IR_ENTRY_OVERHEAD`), keep the
/// payload charge so exact single-IR capacity budgets do not self-evict on admission.
#[inline]
pub(crate) fn ir_tracked_bytes(ir: &RegionIr, is_first_ir: bool, max_ram_bytes: usize) -> usize {
    let base = ir.approx_bytes();
    if is_first_ir
        && base <= max_ram_bytes
        && base.saturating_add(IR_ENTRY_OVERHEAD) > max_ram_bytes
    {
        base
    } else {
        base + IR_ENTRY_OVERHEAD
    }
}

#[inline]
pub(crate) fn decomp_singleton_bytes() -> usize {
    DECOMP_ENTRY_OVERHEAD
}

#[inline]
pub(crate) fn decomp_tracked_bytes(d: &RegionDecomposition) -> usize {
    decomp_approx_bytes(d) + ARC_CONTROL_BYTES + DECOMP_ENTRY_OVERHEAD
}

#[inline]
pub(crate) fn summary_tracked_bytes(s: &ChildSummary) -> usize {
    s.approx_bytes() + SUMMARY_ENTRY_OVERHEAD
}

#[inline]
pub(crate) fn guard_flow_tracked_bytes(gf: &GuardFlowPlan) -> usize {
    let face_ops_heap: usize = gf
        .face_ops
        .values()
        .map(|v| v.capacity() * size_of::<CompactOp>())
        .sum();
    let table_overhead = gf.faces.capacity() * (size_of::<(MaskKey, Arc<NatMatrix>)>() + 1)
        + gf.face_supports.capacity() * (size_of::<(MaskKey, SupportMatrix)>() + 1)
        + gf.face_ops.capacity() * (size_of::<(MaskKey, Vec<CompactOp>)>() + 1)
        + gf.face_active_sigs.capacity() * (size_of::<(MaskKey, SmallVec<[u64; 2]>)>() + 1)
        + gf.active_matrices.capacity() * (size_of::<(SmallVec<[u64; 2]>, Arc<NatMatrix>)>() + 1)
        + gf.face_watches.capacity() * (size_of::<(MaskKey, (u64, SmallVec<[u64; 16]>))>() + 1)
        + gf.transitions.capacity() * (size_of::<(MaskKey, (MaskKey, Arc<NatMatrix>))>() + 1)
        + gf.cycles.capacity() * (size_of::<(MaskKey, (usize, Arc<NatMatrix>))>() + 1);
    gf.approx_bytes() + GUARD_FLOW_ENTRY_OVERHEAD + face_ops_heap + table_overhead
}

#[inline]
pub(crate) fn hier_tracked_bytes(he: &HierEntry) -> usize {
    he.approx_bytes() + HIER_ENTRY_OVERHEAD
}

#[inline]
pub(crate) fn phase_atlas_tracked_bytes(atlas: &PhaseAtlas) -> usize {
    atlas.approx_bytes() + PHASE_ATLAS_ENTRY_OVERHEAD
}

pub(crate) fn leaf_matrix_approx_bytes(lm: &LeafMatrix) -> usize {
    let nb: usize = lm
        .nodes
        .iter()
        .map(|n| match n {
            LeafNode::Leaf { mat, .. } => mat.approx_bytes(),
            _ => 0,
        })
        .sum();
    size_of::<LeafMatrix>()
        + lm.nodes.capacity() * size_of::<LeafNode>()
        + nb
        + LEAF_MATRIX_ENTRY_OVERHEAD
}

pub(crate) fn decomp_approx_bytes(d: &RegionDecomposition) -> usize {
    let pb: usize = d
        .parts
        .iter()
        .map(|p| {
            (p.local_to_parent.capacity() + p.additive_local_sinks.capacity()) * 4
                + p.region.approx_bytes()
        })
        .sum();
    size_of::<RegionDecomposition>()
        + d.parts.capacity() * size_of::<ComponentPart>()
        + (d.untouched_vars.capacity() + d.write_only_sinks.capacity()) * 4
        + pb
}

#[inline]
fn map_is_bloated<K, V>(map: &FxHashMap<K, V>) -> bool {
    map.capacity() > 4 * map.len().max(COMPACT_MIN_LEN_FLOOR)
}

#[inline]
fn set_is_bloated<K>(set: &FxHashSet<K>) -> bool {
    set.capacity() > 4 * set.len().max(COMPACT_MIN_LEN_FLOOR)
}

impl Pool {
    #[inline]
    fn reserved_pid_slots(&self) -> usize {
        // The IR charge already reserves one key per resident IR. A tight
        // payload-only single-IR budget also permits the canonical/L0 pair.
        let n = self.ir_cache.len();
        n + usize::from(n == 1 && self.config.max_ram_bytes < IR_ENTRY_OVERHEAD)
    }

    #[inline]
    pub(super) fn cache_bytes(&self) -> usize {
        let extra = self
            .pid_index
            .forward
            .len()
            .saturating_sub(self.reserved_pid_slots());
        self.tracked_bytes + self.pid_index.pid_heap_bytes + extra * EXTRA_PID_BYTES
    }

    // Bulk restore can supply PID rows before loading their owners. Avoid
    // retaining an unbounded index until the final enforce_budget call.
    pub(super) fn fits_loaded_pid(&self, pid: &Nat) -> bool {
        let charge = if self.pid_index.forward.len() >= self.reserved_pid_slots() {
            EXTRA_PID_BYTES
        } else {
            0
        };
        charge + 2 * pid.heap_bytes() <= self.remaining_cache_bytes()
    }

    /// Evict cold LRU entries until `tracked_bytes <= config.max_ram_bytes`,
    /// running amortized compaction after large eviction bursts.
    #[inline]
    pub fn enforce_budget(&mut self) {
        if self.cache_bytes() > self.config.max_ram_bytes {
            self.enforce_budget_slow();
        }
    }

    fn enforce_budget_slow(&mut self) {
        let mut rebuilt = false;
        while self.cache_bytes() > self.config.max_ram_bytes {
            let pa_ts = self.phase_atlases.peek_oldest_live_ts();
            let Some((ts, victim)) = self.evict_heap.pop() else {
                if !rebuilt {
                    rebuilt = true;
                    self.rebuild_evict_heap();
                    continue;
                }
                if let Some(removed_bytes) = self.phase_atlases.evict_oldest() {
                    self.tracked_bytes = self.tracked_bytes.saturating_sub(removed_bytes);
                    self.stats.evictions += 1;
                    self.evict_heap.evictions_since_shrink += 1;
                    continue;
                }
                break;
            };
            if pa_ts.is_some_and(|oldest| oldest < ts) {
                self.evict_heap.push(ts, victim);
                if let Some(removed_bytes) = self.phase_atlases.evict_oldest() {
                    self.tracked_bytes = self.tracked_bytes.saturating_sub(removed_bytes);
                    self.stats.evictions += 1;
                    self.evict_heap.evictions_since_shrink += 1;
                }
                continue;
            }
            macro_rules! evict_m {
                ($map:expr, $k:expr) => {{
                    if $map.get(&$k).is_none_or(|e| e.last_used != ts) {
                        continue;
                    }
                    $map.remove(&$k).map_or(0, |e| e.bytes)
                }};
            }
            let removed_bytes = match victim {
                EvictKey::Matrix(h) => {
                    // A stale heap entry must not change the live entry's persistence flags.
                    let bytes = evict_m!(self.matrix_cache, h);
                    self.dirty_matrices.remove(&h);
                    self.ephemeral_matrices.remove(&h);
                    bytes
                }
                EvictKey::Support(h) => {
                    let bytes = evict_m!(self.support_cache, h);
                    self.dirty_supports.remove(&h);
                    self.ephemeral_supports.remove(&h);
                    bytes
                }
                EvictKey::LeafMatrix(h) => {
                    if self.leaf_matrices.get(&h).is_none_or(|e| e.last_used != ts) {
                        continue;
                    }
                    self.dirty_leaf_matrices.remove(&h);
                    if let Some(e) = self.leaf_matrices.remove(&h) {
                        let lh = e.value.hash;
                        if self.reverse_leaf_pids.len() > self.leaf_matrices.len() + 256
                            && !self.guard_flows.contains_key(&GuardKey::Leaf(lh))
                        {
                            self.reverse_leaf_pids.remove(&lh);
                            self.dirty_reverse_pids.remove(&(2, lh.0));
                        }
                        e.bytes
                    } else {
                        0
                    }
                }
                EvictKey::GuardFlow(h) => {
                    let bytes = evict_m!(self.guard_flows, h);
                    self.dirty_guard_flows.remove(&h);
                    bytes
                }
                EvictKey::Summary(h) => {
                    let bytes = evict_m!(self.child_summaries, h);
                    self.dirty_summaries.remove(&h);
                    bytes
                }
                EvictKey::Decomp(h) => evict_m!(self.decomp_cache, h),
                EvictKey::Ir(h) => {
                    if self.ir_cache.get(&h).is_none_or(|e| e.last_used != ts) {
                        continue;
                    }
                    self.pid_index.evict(h);
                    self.dirty_irs.remove(&h);
                    self.d0_ir_to_pair.remove(&h);
                    self.dirty_d0_links.remove(&h);
                    self.hoist_plans.remove(&h);
                    if self.ir_min_pid.len() > self.ir_cache.len() + 256 {
                        self.ir_min_pid.remove(&h);
                    }
                    if !self.hier_cache.contains_key(&h)
                        && !self.child_summaries.contains_key(&h)
                        && !self.leaf_matrices.contains_key(&h)
                    {
                        self.canonical_irs.remove(&h);
                    }
                    self.ir_cache.remove(&h).map_or(0, |e| e.bytes)
                }
                EvictKey::Hier(h) => {
                    let bytes = evict_m!(self.hier_cache, h);
                    self.clean_hier_fps.remove(&h);
                    bytes
                }
                EvictKey::PowerPlan(h) => {
                    if self
                        .power_cache
                        .plans
                        .get(&h)
                        .is_none_or(|e| e.last_used != ts)
                    {
                        continue;
                    }
                    self.dirty_power_plans.remove(&h);
                    self.power_cache.remove_plan(&h)
                }
                EvictKey::PowerProduct(id) => {
                    if !self
                        .power_cache
                        .product_ids
                        .get(&id)
                        .and_then(|k| self.power_cache.products.get(k))
                        .is_some_and(|e| e.last_used == ts)
                    {
                        continue;
                    }
                    if let Some(key) = self.power_cache.product_ids.get(&id).cloned() {
                        self.dirty_power_products.remove(&key);
                    }
                    self.power_cache.remove_product_by_id(id)
                }
                EvictKey::Quotient(qk) => {
                    let b = evict_m!(self.evict_heap.qcache.summaries, qk);
                    self.evict_heap
                        .qcache
                        .ir_to_quotient
                        .retain(|_, v| *v != qk);
                    b
                }
                EvictKey::PureD0Tree(k) => evict_m!(self.evict_heap.qcache.pure_d0_trees, k),
                EvictKey::GuardedD0(k) => evict_m!(self.evict_heap.qcache.guarded_d0, k),
                EvictKey::LowerPlan(h) => evict_m!(self.evict_heap.qcache.lower_plans, h),
                EvictKey::ProjCycle(h) => evict_m!(self.evict_heap.qcache.proj_cycles, h),
                EvictKey::L0Plan(h) => evict_m!(self.evict_heap.l0_plans.entries, h),
            };
            self.tracked_bytes = self.tracked_bytes.saturating_sub(removed_bytes);
            self.stats.evictions += 1;
            self.evict_heap.evictions_since_shrink += 1;
        }
        if self.evict_heap.evictions_since_shrink >= AUTO_SHRINK_EVICTION_THRESHOLD {
            self.evict_heap.evictions_since_shrink = 0;
            let pruned = self.prune_orphaned_metadata_after_burst();
            if pruned || self.needs_auto_shrink() {
                self.shrink_to_fit();
            }
        }
    }

    /// Prune unbounded auxiliary metadata left behind by evicted entries after a large eviction burst.
    fn prune_orphaned_metadata_after_burst(&mut self) -> bool {
        let mut pruned = false;
        let ir_limit = self.ir_cache.len() + 256;
        if self.ir_min_pid.len() > ir_limit {
            let before = self.ir_min_pid.len();
            let irs = &self.ir_cache;
            self.ir_min_pid.retain(|h, _| irs.contains_key(h));
            pruned |= self.ir_min_pid.len() < before;
        }
        if self.canonical_irs.len() > ir_limit {
            let before = self.canonical_irs.len();
            let irs = &self.ir_cache;
            let hiers = &self.hier_cache;
            let sums = &self.child_summaries;
            let leaves = &self.leaf_matrices;
            self.canonical_irs.retain(|h| {
                irs.contains_key(h)
                    || hiers.contains_key(h)
                    || sums.contains_key(h)
                    || leaves.contains_key(h)
            });
            pruned |= self.canonical_irs.len() < before;
        }
        if self.d0_ir_to_pair.len() > ir_limit {
            let before = self.d0_ir_to_pair.len();
            let irs = &self.ir_cache;
            self.d0_ir_to_pair.retain(|h, _| irs.contains_key(h));
            self.dirty_d0_links.retain(|h| irs.contains_key(h));
            pruned |= self.d0_ir_to_pair.len() < before;
        }
        if self.hoist_plans.len() > ir_limit {
            let before = self.hoist_plans.len();
            let irs = &self.ir_cache;
            self.hoist_plans.retain(|h, _| irs.contains_key(h));
            pruned |= self.hoist_plans.len() < before;
        }
        if self.reverse_leaf_pids.len() > self.leaf_matrices.len() + 128 {
            let before = self.reverse_leaf_pids.len();
            let mut live_leaves: FxHashSet<LeafMatrixHash> =
                FxHashSet::with_capacity_and_hasher(self.leaf_matrices.len(), Default::default());
            for e in self.leaf_matrices.values() {
                live_leaves.insert(e.value.hash);
            }
            for k in self.guard_flows.keys() {
                if let GuardKey::Leaf(lh) = *k {
                    live_leaves.insert(lh);
                }
            }
            self.reverse_leaf_pids
                .retain(|lh, _| live_leaves.contains(lh));
            self.dirty_reverse_pids
                .retain(|&(kind, hash)| kind != 2 || live_leaves.contains(&LeafMatrixHash(hash)));
            pruned |= self.reverse_leaf_pids.len() < before;
        }
        if self.reverse_matrix_pids.len() > self.matrix_cache.len() + 128 {
            let before = self.reverse_matrix_pids.len();
            let mats = &self.matrix_cache;
            self.reverse_matrix_pids
                .retain(|mh, _| mats.contains_key(mh));
            self.dirty_reverse_pids
                .retain(|&(kind, hash)| kind != 1 || mats.contains_key(&MatrixHash(hash)));
            pruned |= self.reverse_matrix_pids.len() < before;
        }
        pruned
    }

    fn needs_auto_shrink(&self) -> bool {
        map_is_bloated(&self.ir_cache)
            || map_is_bloated(&self.decomp_cache)
            || map_is_bloated(&self.matrix_cache)
            || map_is_bloated(&self.support_cache)
            || map_is_bloated(&self.leaf_matrices)
            || map_is_bloated(&self.guard_flows)
            || map_is_bloated(&self.child_summaries)
            || map_is_bloated(&self.hier_cache)
            || map_is_bloated(&self.phase_atlases.entries)
            || self.phase_atlases.lru_is_bloated(COMPACT_MIN_LEN_FLOOR)
            || map_is_bloated(&self.pid_index.forward)
            || map_is_bloated(&self.evict_heap.l0_plans.entries)
            || map_is_bloated(&self.power_cache.plans)
            || map_is_bloated(&self.power_cache.products)
            || map_is_bloated(&self.ir_min_pid)
            || map_is_bloated(&self.d0_ir_to_pair)
            || map_is_bloated(&self.reverse_leaf_pids)
            || map_is_bloated(&self.reverse_matrix_pids)
            || set_is_bloated(&self.canonical_irs)
            || set_is_bloated(&self.dirty_irs)
            || set_is_bloated(&self.dirty_d0_links)
            || set_is_bloated(&self.dirty_reverse_pids)
            || self.pid_index.is_bloated(COMPACT_MIN_LEN_FLOOR)
            || self.evict_heap.heap.capacity()
                > 2 * self.live_cache_entries().max(COMPACT_MIN_LEN_FLOOR)
    }

    /// Compact all internal cache maps, indexes, dirty/ephemeral sets, and the LRU eviction heap
    /// without dropping any live cached entries.
    pub fn shrink_to_fit(&mut self) {
        self.ir_cache.shrink_to_fit();
        self.decomp_cache.shrink_to_fit();
        self.matrix_cache.shrink_to_fit();
        self.support_cache.shrink_to_fit();
        self.leaf_matrices.shrink_to_fit();
        self.guard_flows.shrink_to_fit();
        self.child_summaries.shrink_to_fit();
        self.hier_cache.shrink_to_fit();
        self.d0_ir_to_pair.shrink_to_fit();
        self.canonical_irs.shrink_to_fit();
        self.partial_auto_plans.shrink_to_fit();
        self.ir_min_pid.shrink_to_fit();
        self.reverse_matrix_pids.shrink_to_fit();
        self.reverse_leaf_pids.shrink_to_fit();
        self.dirty_irs.shrink_to_fit();
        self.dirty_matrices.shrink_to_fit();
        self.dirty_supports.shrink_to_fit();
        self.ephemeral_matrices.shrink_to_fit();
        self.ephemeral_supports.shrink_to_fit();
        self.dirty_summaries.shrink_to_fit();
        self.dirty_d0_links.shrink_to_fit();
        self.dirty_reverse_pids.shrink_to_fit();
        self.dirty_power_plans.shrink_to_fit();
        self.dirty_power_products.shrink_to_fit();
        self.dirty_leaf_matrices.shrink_to_fit();
        self.dirty_guard_flows.shrink_to_fit();
        self.clean_hier_fps.shrink_to_fit();
        self.hoist_plans.shrink_to_fit();

        self.pid_index.shrink_to_fit();

        self.power_cache.plans.shrink_to_fit();
        self.power_cache.products.shrink_to_fit();
        self.power_cache.product_ids.shrink_to_fit();

        self.evict_heap.l0_plans.entries.shrink_to_fit();
        self.evict_heap.qcache.summaries.shrink_to_fit();
        self.evict_heap.qcache.ir_to_quotient.shrink_to_fit();
        self.evict_heap.qcache.pure_d0_trees.shrink_to_fit();
        self.evict_heap.qcache.guarded_d0.shrink_to_fit();
        self.evict_heap.qcache.lower_plans.shrink_to_fit();
        self.evict_heap.qcache.proj_cycles.shrink_to_fit();

        self.phase_atlases.shrink_to_fit();

        self.rebuild_evict_heap();
        self.evict_heap.heap.shrink_to_fit();
    }
}
