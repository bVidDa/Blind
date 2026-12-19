//! Real Pool RAM accounting, per-entry overhead constants, explicit compaction (`shrink_to_fit`),
//! and amortized auto-compaction under `enforce_budget()`.

use core::mem::size_of;
use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_ir::{ComponentPart, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::d0::{GuardFlowPlan, LeafMatrix, LeafMatrixHash, LeafNode, MatrixHash, SupportHash};
use crate::hierarchy::summary::ChildSummary;
use crate::l0::phase_atlas::PhaseAtlas;
use crate::pool::evict::{
    CacheEntry, CachedDecomp, EvictKey, GuardKey, HierEntry, ENTRY_FLAG_EPHEMERAL, ENTRY_TS_MASK,
};
use crate::pool::pid_index::Alias;
use crate::pool::Pool;

impl<T> CacheEntry<T> {
    #[inline]
    pub(crate) const fn new_ephemeral(value: T, bytes: usize, ts: u64, ephemeral: bool) -> Self {
        Self {
            value,
            bytes,
            last_used: (ts & ENTRY_TS_MASK) | if ephemeral { ENTRY_FLAG_EPHEMERAL } else { 0 },
        }
    }
    #[inline]
    pub(crate) const fn timestamp(&self) -> u64 {
        self.last_used & ENTRY_TS_MASK
    }
    #[inline]
    pub(crate) const fn is_ephemeral(&self) -> bool {
        (self.last_used & ENTRY_FLAG_EPHEMERAL) != 0
    }
    #[inline]
    pub(crate) fn set_timestamp(&mut self, ts: u64) {
        self.last_used = (self.last_used & ENTRY_FLAG_EPHEMERAL) | (ts & ENTRY_TS_MASK);
    }
    #[inline]
    pub(crate) fn clear_ephemeral(&mut self) -> bool {
        let was = self.is_ephemeral();
        self.last_used &= ENTRY_TS_MASK;
        was
    }
}

pub(crate) const IR_FLAG_CANONICAL: u8 = 1;
pub(crate) const IR_FLAG_SINGLETON_DECOMP: u8 = 2;

/// Consolidated per-`IrHash` entry folding `canonical_irs`, `ir_min_pid`, `d0_ir_to_pair`,
/// singleton decomposition state, and inline `dispatch_mask` into a single 40-byte payload.
#[derive(Clone, Debug)]
pub(crate) struct IrEntry {
    pub(crate) ir: Arc<RegionIr>,
    pub(crate) min_pid: Option<Nat>,
    pub(crate) d0_pair: Option<Box<(MatrixHash, SupportHash)>>,
    pub(crate) flags: u8,
    pub(crate) dispatch_mask: u32,
}

impl IrEntry {
    #[inline]
    pub(crate) const fn is_canonical(&self) -> bool {
        (self.flags & IR_FLAG_CANONICAL) != 0
    }

    #[inline]
    pub(crate) const fn is_singleton_decomp(&self) -> bool {
        (self.flags & IR_FLAG_SINGLETON_DECOMP) != 0
    }

    #[inline]
    pub(crate) fn update_min_pid(&mut self, pid: &Nat) {
        self.flags |= IR_FLAG_CANONICAL;
        match &mut self.min_pid {
            Some(existing) if pid < existing => *existing = pid.clone(),
            Some(_) => {}
            None => self.min_pid = Some(pid.clone()),
        }
    }
}

/// Eviction burst threshold before amortized auto-compaction checks cache capacities.
pub(crate) const AUTO_SHRINK_EVICTION_THRESHOLD: u64 = 2048;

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

// Each additional key needs a compact forward `Alias` slot, an alias in a
// growable owner list, and (for arbitrary Limits) two boxed keys (forward +
// owner list). Reserve the latter so we need no per-owner counter or extra map.
const EXTRA_PID_BYTES: usize =
    map_entry_overhead::<Alias, IrHash>() + 2 * size_of::<Alias>() + 2 * size_of::<(Nat, Limits)>();

/// Per-entry overhead for `ir_cache` (`FxHashMap<IrHash, CacheEntry<IrEntry>>` folding
/// `canonical_irs`, `ir_min_pid`, `d0_ir_to_pair`, singleton decomp, and inline `dispatch_mask`
/// + `Arc` control block + `PidIndex` compact `Alias` forward/active owners + `dirty_irs`
/// + `evict_heap` slot).
pub(crate) const IR_ENTRY_OVERHEAD: usize = map_entry_overhead::<IrHash, CacheEntry<IrEntry>>()
    + ARC_CONTROL_BYTES
    + map_entry_overhead::<Alias, IrHash>()
    + map_entry_overhead::<IrHash, [usize; 4]>() // PidIndex active owners map
    + set_entry_overhead::<IrHash>() // dirty_irs
    + set_entry_overhead::<IrHash>() // dirty_d0_links / reverse_pids amortized
    + EVICT_SLOT_BYTES
    + 48; // allocator rounding & Vec slack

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

/// Per-entry overhead for `phase_atlases` (`FxHashMap<(IrHash, u32), CacheEntry<Arc<PhaseAtlas>>>`
/// + `Arc` control block + unified `evict_heap` slot).
pub(crate) const PHASE_ATLAS_ENTRY_OVERHEAD: usize =
    map_entry_overhead::<(IrHash, u32), CacheEntry<Arc<PhaseAtlas>>>()
        + ARC_CONTROL_BYTES
        + EVICT_SLOT_BYTES;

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
    gf.approx_bytes() + GUARD_FLOW_ENTRY_OVERHEAD + gf.table_overhead_bytes()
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
            let ir_bytes = if Arc::strong_count(&p.region) > 1 {
                0
            } else {
                p.region.approx_bytes()
            };
            (p.local_to_parent.capacity() + p.additive_local_sinks.capacity()) * 4 + ir_bytes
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
            let Some((ts, victim)) = self.evict_heap.pop() else {
                if !rebuilt {
                    rebuilt = true;
                    self.rebuild_evict_heap();
                    continue;
                }
                break;
            };
            macro_rules! evict_m {
                ($map:expr, $k:expr) => {{
                    if $map.get(&$k).is_none_or(|e| e.timestamp() != ts) {
                        continue;
                    }
                    $map.remove(&$k).map_or(0, |e| e.bytes)
                }};
            }
            let removed_bytes = match victim {
                EvictKey::Matrix(h) => {
                    let bytes = evict_m!(self.matrix_cache, h);
                    self.dirty_matrices.remove(&h);
                    bytes
                }
                EvictKey::Support(h) => {
                    let bytes = evict_m!(self.support_cache, h);
                    self.dirty_supports.remove(&h);
                    bytes
                }
                EvictKey::LeafMatrix(h) => {
                    if self
                        .leaf_matrices
                        .get(&h)
                        .is_none_or(|e| e.timestamp() != ts)
                    {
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
                EvictKey::Decomp(h) => {
                    if self
                        .decomp_cache
                        .get(&h)
                        .is_none_or(|e| e.timestamp() != ts)
                    {
                        continue;
                    }
                    if let Some(e) = self.decomp_cache.remove(&h) {
                        if let CachedDecomp::Multi(d) = e.value {
                            for p in &d.parts {
                                if Arc::strong_count(&p.region) <= 1 {
                                    self.sub_ir_intern.remove(&p.region.ir_hash);
                                }
                            }
                        }
                        e.bytes
                    } else {
                        0
                    }
                }
                EvictKey::Ir(h) => {
                    if self.ir_cache.get(&h).is_none_or(|e| e.timestamp() != ts) {
                        continue;
                    }
                    self.pid_index.evict(h);
                    self.dirty_irs.remove(&h);
                    self.d0_sub_links.remove(&h);
                    self.dirty_d0_links.remove(&h);
                    self.hoist_plans.remove(&h);
                    self.l2_alg_plans.remove(&h);
                    self.partial_auto_plans.remove(&h);
                    if !self.hier_cache.contains_key(&h)
                        && !self.child_summaries.contains_key(&h)
                        && !self.leaf_matrices.contains_key(&h)
                    {
                        self.canonical_sub_irs.remove(&h);
                    }
                    self.ir_cache.remove(&h).map_or(0, |e| e.bytes)
                }
                EvictKey::Hier(h) => {
                    let bytes = evict_m!(self.hier_cache, h);
                    self.dirty_hier.remove(&h);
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
                EvictKey::PhaseAtlas(h, sv) => evict_m!(self.phase_atlases.entries, (h, sv)),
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
        if self.canonical_sub_irs.len() > ir_limit {
            let before = self.canonical_sub_irs.len();
            let (irs, hiers, sums, leaves) = (
                &self.ir_cache,
                &self.hier_cache,
                &self.child_summaries,
                &self.leaf_matrices,
            );
            self.canonical_sub_irs.retain(|h| {
                !irs.contains_key(h)
                    && (hiers.contains_key(h) || sums.contains_key(h) || leaves.contains_key(h))
            });
            pruned |= self.canonical_sub_irs.len() < before;
        }
        if self.d0_sub_links.len() > ir_limit {
            let before = self.d0_sub_links.len();
            let (irs, subs) = (&self.ir_cache, &self.canonical_sub_irs);
            self.d0_sub_links
                .retain(|h, _| !irs.contains_key(h) && subs.contains(h));
            self.dirty_d0_links
                .retain(|h| irs.contains_key(h) || self.d0_sub_links.contains_key(h));
            pruned |= self.d0_sub_links.len() < before;
        }
        macro_rules! prune_ir_map {
            ($map:expr) => {
                if $map.len() > ir_limit {
                    let before = $map.len();
                    let irs = &self.ir_cache;
                    $map.retain(|h, _| irs.contains_key(h));
                    pruned |= $map.len() < before;
                }
            };
        }
        prune_ir_map!(self.hoist_plans);
        prune_ir_map!(self.l2_alg_plans);
        prune_ir_map!(self.partial_auto_plans);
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
        if self.sub_ir_intern.len() > self.decomp_cache.len() * 2 + 128 {
            let before = self.sub_ir_intern.len();
            self.sub_ir_intern.retain(|_, w| w.strong_count() > 0);
            pruned |= self.sub_ir_intern.len() < before;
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
            || map_is_bloated(&self.pid_index.forward)
            || map_is_bloated(&self.evict_heap.l0_plans.entries)
            || map_is_bloated(&self.power_cache.plans)
            || map_is_bloated(&self.power_cache.products)
            || map_is_bloated(&self.d0_sub_links)
            || map_is_bloated(&self.hoist_plans)
            || map_is_bloated(&self.l2_alg_plans)
            || map_is_bloated(&self.partial_auto_plans)
            || map_is_bloated(&self.reverse_leaf_pids)
            || map_is_bloated(&self.reverse_matrix_pids)
            || set_is_bloated(&self.canonical_sub_irs)
            || map_is_bloated(&self.sub_ir_intern)
            || set_is_bloated(&self.dirty_irs)
            || set_is_bloated(&self.dirty_matrices)
            || set_is_bloated(&self.dirty_leaf_matrices)
            || set_is_bloated(&self.dirty_guard_flows)
            || set_is_bloated(&self.dirty_d0_links)
            || set_is_bloated(&self.dirty_reverse_pids)
            || set_is_bloated(&self.dirty_hier)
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
        self.d0_sub_links.shrink_to_fit();
        self.canonical_sub_irs.shrink_to_fit();
        self.sub_ir_intern.retain(|_, w| w.strong_count() > 0);
        self.sub_ir_intern.shrink_to_fit();
        self.partial_auto_plans.shrink_to_fit();
        self.reverse_matrix_pids.shrink_to_fit();
        self.reverse_leaf_pids.shrink_to_fit();
        self.dirty_irs.shrink_to_fit();
        self.dirty_matrices.shrink_to_fit();
        self.dirty_supports.shrink_to_fit();
        self.dirty_summaries.shrink_to_fit();
        self.dirty_d0_links.shrink_to_fit();
        self.dirty_reverse_pids.shrink_to_fit();
        self.dirty_power_plans.shrink_to_fit();
        self.dirty_power_products.shrink_to_fit();
        self.dirty_leaf_matrices.shrink_to_fit();
        self.dirty_guard_flows.shrink_to_fit();
        self.dirty_hier.shrink_to_fit();
        self.hoist_plans.shrink_to_fit();
        self.l2_alg_plans.shrink_to_fit();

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

        self.phase_atlases.entries.shrink_to_fit();

        self.rebuild_evict_heap();
        self.evict_heap.heap.shrink_to_fit();
    }
}

#[cfg(test)]
mod layout_tests {
    use super::*;
    use crate::d0::NatMatrix;

    #[test]
    fn pool_compact_struct_sizes_hold() {
        assert_eq!(size_of::<CacheEntry<Arc<NatMatrix>>>(), 24);
        assert_eq!(size_of::<EvictKey>(), 24);
        assert_eq!(size_of::<IrEntry>(), 40);
        assert_eq!(size_of::<Alias>(), 16);
    }
}
