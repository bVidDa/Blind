pub(crate) mod budget;
pub(crate) mod evict;
pub mod l0_cache;
mod persist;
mod pid_index;
pub mod programs;
pub mod quotient_cache;
pub(crate) mod stop_fast;

pub use evict::{
    CachedCalendar, CachedChildOrbit, ChildOrbit, ChildPayment, CompiledCalendar, HierEntry,
    PayItem, PayOp, PaymentCacheEntry, PaymentShape,
};
pub use quotient_cache::{
    compute_quotient_hash, compute_quotient_hash_from_ops, QuotientCache, QuotientCacheEntry,
    QuotientCacheStats, QuotientDuality, QuotientLookupResult,
};

use blind_bigint::Nat;
pub use blind_codec::Limits;
use blind_codec::{decode, encode};
use blind_ir::{decompose_region, lower_tree, CompactOp, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

use crate::d0::{
    compile_leaf_matrix, GuardFlowPlan, LeafMatrix, LeafMatrixHash, MaskKey, MatrixHash,
    MatrixPowerCache, NatMatrix, SupportGraph, SupportHash, SupportMatrix,
};
use crate::hierarchy::eval_region_with_pool;
use crate::hierarchy::partial_auto::PartialAutoCacheEntry;
use crate::hierarchy::summary::{build_child_summary, ChildSummary};
use crate::types::{EvalError, EvalResult, PoolConfig, PoolStats, StopResult};

use budget::{
    decomp_singleton_bytes, decomp_tracked_bytes, guard_flow_tracked_bytes, ir_tracked_bytes,
    summary_tracked_bytes,
};
use evict::{
    get_or_insert_guard, update_min_pid, CacheEntry, CachedDecomp, EvictHeap, EvictKey, GuardKey,
};

const MAX_LEAF_REL_VARS: usize = 8;

/// Content-addressed interning & LRU memory-governed execution Pool.
pub struct Pool {
    config: PoolConfig,
    clock: u64,
    tracked_bytes: usize,
    stats: PoolStats,
    evict_heap: EvictHeap,
    power_cache: MatrixPowerCache,
    pid_index: pid_index::PidIndex,
    ir_cache: FxHashMap<IrHash, CacheEntry<Arc<RegionIr>>>,
    decomp_cache: FxHashMap<IrHash, CacheEntry<CachedDecomp>>,
    matrix_cache: FxHashMap<MatrixHash, CacheEntry<Arc<NatMatrix>>>,
    support_cache: FxHashMap<SupportHash, CacheEntry<SupportGraph>>,
    leaf_matrices: FxHashMap<IrHash, CacheEntry<LeafMatrix>>,
    guard_flows: FxHashMap<GuardKey, CacheEntry<GuardFlowPlan>>,
    child_summaries: FxHashMap<IrHash, CacheEntry<ChildSummary>>,
    hier_cache: FxHashMap<IrHash, CacheEntry<HierEntry>>,
    d0_ir_to_pair: FxHashMap<IrHash, (MatrixHash, SupportHash)>,
    canonical_irs: FxHashSet<IrHash>,
    partial_auto_plans: FxHashMap<IrHash, PartialAutoCacheEntry>,
    ir_min_pid: FxHashMap<IrHash, Nat>,
    reverse_matrix_pids: FxHashMap<MatrixHash, Nat>,
    reverse_leaf_pids: FxHashMap<LeafMatrixHash, Nat>,
    dirty_irs: FxHashSet<IrHash>,
    dirty_matrices: FxHashSet<MatrixHash>,
    dirty_supports: FxHashSet<SupportHash>,
    ephemeral_matrices: FxHashSet<MatrixHash>,
    ephemeral_supports: FxHashSet<SupportHash>,
    dirty_summaries: FxHashSet<IrHash>,
    dirty_d0_links: FxHashSet<IrHash>,
    dirty_reverse_pids: FxHashSet<(u8, [u8; 16])>,
    dirty_power_plans: FxHashSet<MatrixHash>,
    dirty_power_products: FxHashSet<(MatrixHash, Nat)>,
    dirty_leaf_matrices: FxHashSet<IrHash>,
    dirty_guard_flows: FxHashSet<GuardKey>,
    clean_hier_fps: FxHashMap<IrHash, u64>,
    first_zero_hits: u64,
    first_zero_misses: u64,
    quotient_cache: QuotientCache,
    pub(crate) hoist_plans: FxHashMap<IrHash, Option<Arc<blind_ir::HoistPlan>>>,
}

impl Default for Pool {
    fn default() -> Self {
        Self::new(PoolConfig::default())
    }
}

impl Pool {
    #[must_use]
    pub fn new(config: PoolConfig) -> Self {
        let stats = PoolStats {
            max_ram_bytes: config.max_ram_bytes,
            ..PoolStats::default()
        };
        Self {
            config,
            clock: 0,
            tracked_bytes: 0,
            stats,
            evict_heap: EvictHeap::default(),
            power_cache: MatrixPowerCache::default(),
            pid_index: pid_index::PidIndex::default(),
            ir_cache: FxHashMap::default(),
            decomp_cache: FxHashMap::default(),
            matrix_cache: FxHashMap::default(),
            support_cache: FxHashMap::default(),
            leaf_matrices: FxHashMap::default(),
            guard_flows: FxHashMap::default(),
            child_summaries: FxHashMap::default(),
            hier_cache: FxHashMap::default(),
            d0_ir_to_pair: FxHashMap::default(),
            canonical_irs: FxHashSet::default(),
            partial_auto_plans: FxHashMap::default(),
            ir_min_pid: FxHashMap::default(),
            reverse_matrix_pids: FxHashMap::default(),
            reverse_leaf_pids: FxHashMap::default(),
            dirty_irs: FxHashSet::default(),
            dirty_matrices: FxHashSet::default(),
            dirty_supports: FxHashSet::default(),
            ephemeral_matrices: FxHashSet::default(),
            ephemeral_supports: FxHashSet::default(),
            dirty_summaries: FxHashSet::default(),
            dirty_d0_links: FxHashSet::default(),
            dirty_reverse_pids: FxHashSet::default(),
            dirty_power_plans: FxHashSet::default(),
            dirty_power_products: FxHashSet::default(),
            dirty_leaf_matrices: FxHashSet::default(),
            dirty_guard_flows: FxHashSet::default(),
            clean_hier_fps: FxHashMap::default(),
            first_zero_hits: 0,
            first_zero_misses: 0,
            quotient_cache: QuotientCache::new(),
            hoist_plans: FxHashMap::default(),
        }
    }

    #[must_use]
    pub const fn quotient_cache(&self) -> &QuotientCache {
        &self.quotient_cache
    }

    pub fn quotient_cache_mut(&mut self) -> &mut QuotientCache {
        &mut self.quotient_cache
    }

    #[must_use]
    pub const fn config(&self) -> PoolConfig {
        self.config
    }

    #[must_use]
    pub fn remaining_cache_bytes(&self) -> usize {
        self.config.max_ram_bytes.saturating_sub(self.tracked_bytes)
    }

    #[must_use]
    pub const fn power_cache(&self) -> &MatrixPowerCache {
        &self.power_cache
    }

    #[must_use]
    pub fn stats(&self) -> PoolStats {
        let mut s = self.stats;
        s.tracked_bytes = self.tracked_bytes;
        s.max_ram_bytes = self.config.max_ram_bytes;
        s.ir_entries = self.ir_cache.len();
        s.matrix_entries = self.matrix_cache.len();
        s.support_entries = self.support_cache.len();
        s.guard_face_entries = self.guard_flows.values().map(|e| e.value.faces.len()).sum();
        s.summary_entries = self.child_summaries.len();
        s
    }

    #[inline]
    fn tick(&mut self) -> u64 {
        self.clock = self.clock.wrapping_add(1);
        self.clock
    }

    #[inline]
    pub(crate) fn is_canonical_ir(&self, hash: &IrHash) -> bool {
        self.canonical_irs.contains(hash) || self.ir_cache.contains_key(hash)
    }

    pub(crate) fn register_canonical_tree(&mut self, region: &RegionIr) {
        if self.canonical_irs.insert(region.ir_hash) {
            for item in &region.items {
                if let blind_ir::RegionItem::CallNode { child, .. } = item {
                    self.register_canonical_tree(child);
                }
            }
        }
    }

    pub(crate) fn register_canonical_decomp(
        &mut self,
        parent: &IrHash,
        decomp: &RegionDecomposition,
    ) {
        if self.is_canonical_ir(parent) {
            for part in &decomp.parts {
                self.register_canonical_tree(&part.region);
            }
        }
    }

    pub(crate) fn with_partial_auto_cache<R>(
        &mut self,
        hash: IrHash,
        init: impl FnOnce() -> PartialAutoCacheEntry,
        f: impl FnOnce(&mut PartialAutoCacheEntry) -> R,
    ) -> R {
        if !self.partial_auto_plans.contains_key(&hash) && self.partial_auto_plans.len() >= 512 {
            self.partial_auto_plans.clear();
        }
        let entry = self.partial_auto_plans.entry(hash).or_insert_with(init);
        f(entry)
    }

    /// Analyze (cook) a PID under `Limits`, sharing `RegionIr` across sublanguages via `IrHash`.
    pub fn analyze(
        &mut self,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
    ) -> Result<Arc<RegionIr>, EvalError> {
        let key = (pid.clone(), *limits);
        if let Some(hash) = self.pid_index.forward.get(&key).copied() {
            let now = self.tick();
            if let Some(entry) = self.ir_cache.get_mut(&hash) {
                // Instruction limits belong to this request, not the one that warmed the IR.
                if max_instructions
                    .is_some_and(|limit| crate::hierarchy::region_ops_count(&entry.value) > limit)
                {
                    return Err(blind_codec::CodecError::InstructionLimitExceeded.into());
                }
                entry.last_used = now;
                let ir = Arc::clone(&entry.value);
                self.stats.ir_hits += 1;
                self.record_touch(now, EvictKey::Ir(hash));
                self.register_canonical_tree(&ir);
                return Ok(ir);
            }
        }
        self.stats.ir_misses += 1;
        let nodes = decode(pid, limits, max_instructions)?;
        let ir = lower_tree(&nodes)?;
        let canonical_pid = if *limits == Limits::default() {
            pid.clone()
        } else {
            encode(&nodes, &Limits::default())?.0
        };
        self.register_canonical_tree(&ir);
        self.intern_ir(ir.clone());
        self.pid_index.insert(key, ir.ir_hash, true);
        update_min_pid(&mut self.ir_min_pid, ir.ir_hash, &canonical_pid);
        self.record_d0_reverse_pid(&ir, &canonical_pid);
        self.enforce_budget();
        Ok(ir)
    }

    fn record_d0_reverse_pid(&mut self, ir: &RegionIr, canonical_pid: &Nat) {
        if ir.has_deltas || ir.has_calls || ir.depth != 0 {
            return;
        }
        let Some(ops) = ir.flat_ops() else {
            return;
        };
        if !ir.has_guards {
            let mhash = self
                .d0_ir_to_pair
                .get(&ir.ir_hash)
                .map(|&(mh, _)| mh)
                .unwrap_or_else(|| NatMatrix::from_d0_ops(ops, ir.width).hash);
            if update_min_pid(&mut self.reverse_matrix_pids, mhash, canonical_pid) {
                self.dirty_reverse_pids.insert((1, mhash.0));
            }
        } else {
            let now = self.tick();
            if let Some(h) = self.get_or_compile_leaf_matrix(ir.ir_hash, ops, ir.width, now) {
                if update_min_pid(&mut self.reverse_leaf_pids, h, canonical_pid) {
                    self.dirty_reverse_pids.insert((2, h.0));
                }
            }
        }
    }

    fn get_or_compile_leaf_matrix(
        &mut self,
        ir_hash: IrHash,
        ops: &[CompactOp],
        width: usize,
        now: u64,
    ) -> Option<LeafMatrixHash> {
        if let Some(entry) = self.leaf_matrices.get_mut(&ir_hash) {
            entry.last_used = now;
            let h = entry.value.hash;
            self.record_touch(now, EvictKey::LeafMatrix(ir_hash));
            return Some(h);
        }
        let lm = compile_leaf_matrix(ops, width, MAX_LEAF_REL_VARS)?;
        let h = lm.hash;
        self.insert_compiled_leaf_matrix(ir_hash, lm, now);
        Some(h)
    }

    pub fn intern_ir(&mut self, ir: Arc<RegionIr>) -> IrHash {
        let hash = ir.ir_hash;
        let now = self.tick();
        if let Some(entry) = self.ir_cache.get_mut(&hash) {
            entry.last_used = now;
            self.record_touch(now, EvictKey::Ir(hash));
            return hash;
        }
        let bytes = ir_tracked_bytes(&ir, self.ir_cache.is_empty(), self.config.max_ram_bytes);
        self.tracked_bytes += bytes;
        self.ir_cache.insert(
            hash,
            CacheEntry {
                value: ir,
                bytes,
                last_used: now,
            },
        );
        if self.canonical_irs.contains(&hash) {
            self.dirty_irs.insert(hash);
        }
        self.record_touch(now, EvictKey::Ir(hash));
        hash
    }

    pub fn intern_matrix_and_support(
        &mut self,
        mat: NatMatrix,
    ) -> (MatrixHash, SupportHash, Arc<NatMatrix>) {
        self.intern_matrix_and_support_opt(mat, true)
    }

    #[must_use]
    pub fn lookup_matrix_pid(&self, h: &MatrixHash) -> Option<&Nat> {
        self.reverse_matrix_pids.get(h)
    }

    #[must_use]
    pub fn lookup_leaf_matrix_pid(&self, h: &LeafMatrixHash) -> Option<&Nat> {
        self.reverse_leaf_pids.get(h)
    }

    /// Look up the minimal PID known to map to `ir_hash`.
    #[must_use]
    pub fn lookup_ir_min_pid(&self, h: &IrHash) -> Option<&Nat> {
        self.ir_min_pid.get(h)
    }

    pub fn get_ir(&self, hash: &IrHash) -> Option<&Arc<RegionIr>> {
        self.ir_cache.get(hash).map(|e| &e.value)
    }

    pub fn get_matrix(&self, hash: &MatrixHash) -> Option<&Arc<NatMatrix>> {
        self.matrix_cache.get(hash).map(|e| &e.value)
    }

    /// Return `Some(decomp)` for multi-component/sink regions, or `None` for singletons
    /// without cloning `RegionIr` into `decomp_cache`.
    pub fn get_or_decompose(&mut self, region: &RegionIr) -> Option<Arc<RegionDecomposition>> {
        let hash = region.ir_hash;
        let now = self.tick();
        if let Some(entry) = self.decomp_cache.get_mut(&hash) {
            entry.last_used = now;
            let res = match &entry.value {
                CachedDecomp::Singleton => None,
                CachedDecomp::Multi(d) => Some(Arc::clone(d)),
            };
            self.record_touch(now, EvictKey::Decomp(hash));
            if let Some(ref d) = res {
                if self.is_canonical_ir(&hash)
                    && d.parts
                        .first()
                        .is_some_and(|p| !self.canonical_irs.contains(&p.region.ir_hash))
                {
                    self.register_canonical_decomp(&hash, d);
                }
            }
            return res;
        }
        let decomp = decompose_region(region);
        if decomp.parts.len() <= 1 && decomp.write_only_sinks.is_empty() {
            let bytes = decomp_singleton_bytes();
            self.tracked_bytes += bytes;
            self.decomp_cache.insert(
                hash,
                CacheEntry {
                    value: CachedDecomp::Singleton,
                    bytes,
                    last_used: now,
                },
            );
            self.record_touch(now, EvictKey::Decomp(hash));
            self.enforce_budget();
            return None;
        }
        let decomp = Arc::new(decomp);
        self.register_canonical_decomp(&hash, &decomp);
        let bytes = decomp_tracked_bytes(&decomp);
        self.tracked_bytes += bytes;
        self.decomp_cache.insert(
            hash,
            CacheEntry {
                value: CachedDecomp::Multi(Arc::clone(&decomp)),
                bytes,
                last_used: now,
            },
        );
        self.record_touch(now, EvictKey::Decomp(hash));
        self.enforce_budget();
        Some(decomp)
    }

    pub fn get_support(&self, hash: &SupportHash) -> Option<&SupportGraph> {
        self.support_cache.get(hash).map(|e| &e.value)
    }

    pub fn get_summary(&self, hash: &IrHash) -> Option<&ChildSummary> {
        self.child_summaries.get(hash).map(|e| &e.value)
    }

    pub fn get_d0_link(&self, hash: &IrHash) -> Option<&(MatrixHash, SupportHash)> {
        self.d0_ir_to_pair.get(hash)
    }

    /// Ensure a `ChildSummary` is cached for `region` without cloning it on hits.
    pub fn warm_child_summary(&mut self, region: &RegionIr) {
        let ir_hash = region.ir_hash;
        let now = self.tick();
        if let Some(entry) = self.child_summaries.get_mut(&ir_hash) {
            entry.last_used = now;
            self.stats.summary_hits += 1;
            self.record_touch(now, EvictKey::Summary(ir_hash));
            return;
        }
        let _ = self.build_and_insert_child_summary(region, now);
    }

    pub fn get_or_build_child_summary(&mut self, region: &RegionIr) -> ChildSummary {
        let ir_hash = region.ir_hash;
        let now = self.tick();
        if let Some(entry) = self.child_summaries.get_mut(&ir_hash) {
            entry.last_used = now;
            let val = entry.value.clone();
            self.stats.summary_hits += 1;
            self.record_touch(now, EvictKey::Summary(ir_hash));
            return val;
        }
        self.build_and_insert_child_summary(region, now)
    }

    fn build_and_insert_child_summary(&mut self, region: &RegionIr, now: u64) -> ChildSummary {
        let ir_hash = region.ir_hash;
        let persist = self.is_canonical_ir(&ir_hash);
        self.stats.summary_misses += 1;

        // Need to split borrow cleanly using a temporary collection or building matrix outside.
        let mut built_mat: Option<NatMatrix> = None;
        let summary = build_child_summary(region, |m| {
            let mhash = m.hash;
            let smat = SupportMatrix::from_nat_matrix(&m);
            let shash = smat.hash;
            let arc = Arc::new(m.clone());
            built_mat = Some(m);
            (mhash, shash, arc)
        });
        if let Some(mat) = built_mat {
            self.intern_matrix_and_support_opt(mat, persist);
        }
        let bytes = summary_tracked_bytes(&summary);
        self.tracked_bytes += bytes;
        self.child_summaries.insert(
            ir_hash,
            CacheEntry {
                value: summary.clone(),
                bytes,
                last_used: now,
            },
        );
        if persist {
            self.dirty_summaries.insert(ir_hash);
        }
        self.record_touch(now, EvictKey::Summary(ir_hash));
        self.enforce_budget();
        summary
    }

    #[inline]
    pub fn eval_d0_cached(
        &mut self,
        ir_hash: IrHash,
        ops: &[CompactOp],
        width: usize,
        initial: &[Nat],
        steps: &Nat,
        stop_variable: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        self.eval_pure_d0_cached(ir_hash, ops, width, initial, steps, stop_variable)
    }

    pub fn eval_pure_d0_cached(
        &mut self,
        ir_hash: IrHash,
        ops: &[CompactOp],
        width: usize,
        initial: &[Nat],
        steps: &Nat,
        stop_variable: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let persist = self.is_canonical_ir(&ir_hash);
        let (mhash, shash) = if let Some(&pair) = self.d0_ir_to_pair.get(&ir_hash) {
            pair
        } else {
            let mat = NatMatrix::from_d0_ops(ops, width);
            let (mh, sh, _) = self.intern_matrix_and_support_opt(mat, persist);
            self.d0_ir_to_pair.insert(ir_hash, (mh, sh));
            if persist {
                self.dirty_d0_links.insert(ir_hash);
            }
            (mh, sh)
        };
        if let Some(min_pid) = self.ir_min_pid.get(&ir_hash) {
            if update_min_pid(&mut self.reverse_matrix_pids, mhash, min_pid) {
                self.dirty_reverse_pids.insert((1, mhash.0));
            }
        }

        if let Some(sv) = stop_variable {
            if !self.matrix_cache.contains_key(&mhash) || !self.support_cache.contains_key(&shash) {
                let mat = NatMatrix::from_d0_ops(ops, width);
                self.intern_matrix_and_support_opt(mat, persist);
            } else {
                let now = self.tick();
                if let Some(me) = self.matrix_cache.get_mut(&mhash) {
                    me.last_used = now;
                    self.stats.matrix_hits += 1;
                    self.record_touch(now, EvictKey::Matrix(mhash));
                }
                if let Some(se) = self.support_cache.get_mut(&shash) {
                    se.last_used = now;
                    self.stats.support_hits += 1;
                    self.record_touch(now, EvictKey::Support(shash));
                }
            }
            let mat = Arc::clone(&self.matrix_cache[&mhash].value);
            let start_mask = MaskKey::from_state(initial);
            let sentry = self.support_cache.get_mut(&shash).unwrap();
            let (fz_h0, fz_m0) = (sentry.value.first_zero_hits, sentry.value.first_zero_misses);
            let old_nodes_len = sentry.value.nodes.len();
            let old_fz_len = sentry.value.first_zeros.len();
            let old_bytes = sentry.bytes;
            let stop_res = sentry.value.first_zero(&start_mask, sv);
            let new_bytes = sentry.value.approx_bytes();
            sentry.bytes = new_bytes;
            let d_hits = sentry.value.first_zero_hits - fz_h0;
            let d_misses = sentry.value.first_zero_misses - fz_m0;
            let dirty = new_bytes != old_bytes
                || sentry.value.nodes.len() != old_nodes_len
                || sentry.value.first_zeros.len() != old_fz_len
                || !sentry.value.dirty_first_zeros.is_empty();
            if persist {
                if dirty {
                    self.dirty_supports.insert(shash);
                }
                self.first_zero_hits += d_hits;
                self.first_zero_misses += d_misses;
            }
            self.tracked_bytes = self.tracked_bytes.saturating_sub(old_bytes) + new_bytes;
            self.enforce_budget();

            let (t_eval, first_zero, terminated) = match stop_res {
                StopResult::Found(t) if &t <= steps => (t.clone(), StopResult::Found(t), true),
                known => (steps.clone(), known, false),
            };
            let values = self.run_power_cached_opt(&mat, initial, &t_eval, persist)?;
            return Ok(EvalResult {
                values,
                steps: t_eval,
                first_zero,
                terminated,
            });
        }

        let now = self.tick();
        let mat = if let Some(me) = self.matrix_cache.get_mut(&mhash) {
            me.last_used = now;
            let arc = Arc::clone(&me.value);
            self.stats.matrix_hits += 1;
            self.record_touch(now, EvictKey::Matrix(mhash));
            arc
        } else {
            let mat = NatMatrix::from_d0_ops(ops, width);
            self.intern_matrix_and_support_opt(mat, persist).2
        };

        let values = self.run_power_cached_opt(&mat, initial, steps, persist)?;
        Ok(EvalResult {
            values,
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        })
    }

    fn run_power_cached_opt(
        &mut self,
        mat: &NatMatrix,
        initial: &[Nat],
        steps: &Nat,
        persist: bool,
    ) -> Result<Vec<Nat>, EvalError> {
        let now = self.tick();
        let plan_misses_before = self.power_cache.plan_misses;
        let had_prod = self
            .power_cache
            .products
            .contains_key(&(mat.hash, steps.clone()));
        let prev_plan_sig = self.power_plan_sig(&mat.hash);
        let (values, touches) = match self.power_cache.eval_power(
            mat,
            initial,
            steps,
            &self.config.bit_budget,
            self.config.max_ram_bytes,
            now,
            &mut self.tracked_bytes,
        ) {
            Ok(res) => res,
            Err(err) => {
                self.rebuild_evict_heap();
                self.enforce_budget();
                return Err(err);
            }
        };
        if persist {
            self.note_power_mutations(mat.hash, steps, had_prod, prev_plan_sig);
        } else {
            self.power_cache.plan_misses = plan_misses_before;
        }
        self.record_power_touches(&touches);
        self.enforce_budget();
        Ok(values)
    }

    pub(crate) fn eval_matrix_power_cached(
        &mut self,
        mat: &NatMatrix,
        initial: &[Nat],
        steps: &Nat,
    ) -> Result<Vec<Nat>, EvalError> {
        self.run_power_cached_opt(mat, initial, steps, true)
    }

    pub(crate) fn get_or_build_support_for_d0(&mut self, region: &RegionIr) -> SupportGraph {
        if let Some(ops) = region.flat_ops() {
            let persist = self.is_canonical_ir(&region.ir_hash);
            let mat = NatMatrix::from_d0_ops(ops, region.width);
            let (_, sh, _) = self.intern_matrix_and_support_opt(mat, persist);
            // The caller needs an owned graph even when it cannot fit in the LRU.
            let graph = self.support_cache[&sh].value.clone();
            self.enforce_budget();
            return graph;
        }
        SupportGraph::new(SupportMatrix::from_nat_matrix(&NatMatrix::identity(
            region.width,
        )))
    }

    pub fn eval_guard_flow(
        &mut self,
        ir_hash: IrHash,
        ops: &[CompactOp],
        width: usize,
        initial: &[Nat],
        steps: &Nat,
        stop_variable: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let now = self.tick();
        let key = if self.guard_flows.contains_key(&GuardKey::Ir(ir_hash)) {
            GuardKey::Ir(ir_hash)
        } else if let Some(h) = self.get_or_compile_leaf_matrix(ir_hash, ops, width, now) {
            if let Some(min_pid) = self.ir_min_pid.get(&ir_hash) {
                if update_min_pid(&mut self.reverse_leaf_pids, h, min_pid) {
                    self.dirty_reverse_pids.insert((2, h.0));
                }
            }
            GuardKey::Leaf(h)
        } else {
            GuardKey::Ir(ir_hash)
        };
        let gf_misses_before = self.stats.guard_face_misses;
        let prev_gf_sig = self.guard_flow_sig(&key);
        let res = {
            let entry = get_or_insert_guard(
                &mut self.guard_flows,
                key,
                (ops, width, now),
                (&mut self.tracked_bytes, &mut self.stats),
            );
            entry.last_used = now;
            let old_bytes = entry.bytes;
            let r = entry
                .value
                .evaluate(initial, steps, stop_variable, &self.config.bit_budget)?;
            entry.bytes = guard_flow_tracked_bytes(&entry.value);
            self.tracked_bytes = self.tracked_bytes.saturating_sub(old_bytes) + entry.bytes;
            r
        };
        let persist = self.is_canonical_ir(&ir_hash);
        if persist {
            self.note_guard_flow_mutation(key, gf_misses_before, prev_gf_sig);
        }
        self.record_touch(now, EvictKey::GuardFlow(key));
        self.enforce_budget();
        Ok(res)
    }

    /// Evaluate a `RegionIr` directly.
    pub fn evaluate(
        &mut self,
        region: &RegionIr,
        initial: &[Nat],
        steps: &Nat,
        stop_variable: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        if !self.canonical_irs.contains(&region.ir_hash)
            && self.ir_cache.contains_key(&region.ir_hash)
        {
            self.register_canonical_tree(region);
        }
        eval_region_with_pool(self, region, initial, steps, stop_variable)
    }

    /// Evaluate only the earliest zero-crossing date of `stop_variable` on `region`.
    pub fn first_zero_until(
        &mut self,
        region: &RegionIr,
        initial: &[Nat],
        steps: &Nat,
        stop_variable: usize,
    ) -> Result<StopResult, EvalError> {
        if !self.canonical_irs.contains(&region.ir_hash)
            && self.ir_cache.contains_key(&region.ir_hash)
        {
            self.register_canonical_tree(region);
        }
        crate::hierarchy::stop::first_zero_until(self, region, initial, steps, stop_variable)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_codec::Limits;
    use blind_ir::region_from_flat_ops;

    #[test]
    fn d0_support_survives_immediate_eviction() {
        let ir = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1])], 2);
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: 1,
            ..Default::default()
        });
        let mut graph = pool.get_or_build_support_for_d0(&ir);
        assert_eq!(pool.stats().support_entries, 0);
        assert_eq!(
            graph.first_zero(&MaskKey::from_u64(1), 0),
            StopResult::Found(Nat::ONE)
        );
    }

    #[test]
    fn decomp_cache_reuses_and_evicts_under_budget() {
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: 2048,
            ..PoolConfig::default()
        });
        let ir = pool
            .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
            .unwrap();
        assert!(pool.get_or_decompose(&ir).is_none());
        assert!(pool.get_or_decompose(&ir).is_none());

        let multi = region_from_flat_ops(
            vec![
                CompactOp::from_slices(&[0], &[], &[1]),
                CompactOp::from_slices(&[2], &[], &[3]),
            ],
            4,
        );
        let d1 = pool.get_or_decompose(&multi).unwrap();
        let d2 = pool.get_or_decompose(&multi).unwrap();
        assert!(Arc::ptr_eq(&d1, &d2));
        for p in 1u64..=60 {
            let ir_p = pool
                .analyze(&Nat::from_u64(p), &Limits::l0(), None)
                .unwrap();
            let _ = pool.get_or_decompose(&ir_p);
        }
        assert!(pool.stats().evictions > 0);
        assert!(pool.stats().tracked_bytes <= 2048 + 1024);
    }

    #[test]
    fn leaf_matrix_sharing_reuses_guard_flow_plan_and_tracks_min_pid() {
        use blind_codec::{encode, Node, Row};
        use smallvec::smallvec;
        let r = |s, g: &[u32], t: &[u32]| Node::Ordinary(Row::new(smallvec![s], g, t));
        let (pid_a, _) = encode(
            &[r(1, &[0], &[2]), r(2, &[0], &[1]), r(3, &[], &[])],
            &Limits::default(),
        )
        .unwrap();
        let (pid_b, _) = encode(
            &[
                r(1, &[0], &[2]),
                r(1, &[0, 3], &[2]),
                r(2, &[0], &[1]),
                r(3, &[], &[]),
            ],
            &Limits::default(),
        )
        .unwrap();
        assert_ne!(pid_a, pid_b);

        let mut pool = Pool::default();
        let ir_b = pool.analyze(&pid_b, &Limits::default(), None).unwrap();
        let ir_a = pool.analyze(&pid_a, &Limits::default(), None).unwrap();
        assert_ne!(ir_a.ir_hash, ir_b.ir_hash);
        let lm_a = compile_leaf_matrix(ir_a.flat_ops().unwrap(), ir_a.width, 8).unwrap();
        let lm_b = compile_leaf_matrix(ir_b.flat_ops().unwrap(), ir_b.width, 8).unwrap();
        assert_eq!(lm_a.hash, lm_b.hash);

        let init = [
            Nat::from_u64(5),
            Nat::from_u64(7),
            Nat::from_u64(0),
            Nat::from_u64(9),
        ];
        let res_b = pool
            .evaluate(&ir_b, &init, &Nat::from_u64(25), None)
            .unwrap();
        assert_eq!(pool.stats().guard_face_misses, 1);

        let (misses_before, hits_before) =
            (pool.stats().guard_face_misses, pool.stats().guard_face_hits);
        let res_a = pool
            .evaluate(&ir_a, &init, &Nat::from_u64(25), None)
            .unwrap();
        assert_eq!(res_a, res_b);
        assert_eq!(pool.stats().guard_face_misses, misses_before);
        assert_eq!(pool.stats().guard_face_hits, hits_before + 1);
        assert_eq!(
            pool.lookup_leaf_matrix_pid(&lm_b.hash),
            Some(&pid_b.min(pid_a))
        );
    }

    #[test]
    fn eval_d0_cached_warms_fib_scc_and_unipotent_12var() {
        let mut pool = Pool::default();
        let fib_ir = region_from_flat_ops(
            vec![
                CompactOp::from_slices(&[0], &[], &[1, 2]),
                CompactOp::from_slices(&[1], &[], &[0]),
                CompactOp::from_slices(&[2], &[], &[1]),
            ],
            3,
        );
        let (x_fib, t200) = ([Nat::ONE, Nat::ONE, Nat::ZERO], Nat::from_u64(200));
        let r1 = pool.evaluate(&fib_ir, &x_fib, &t200, None).unwrap();
        let r2 = pool.evaluate(&fib_ir, &x_fib, &t200, None).unwrap();
        let mat_fib = NatMatrix::from_d0_ops(fib_ir.flat_ops().unwrap(), 3);
        let exp_fib = mat_fib
            .apply_binary_power_vec(&x_fib, &t200, &pool.config().bit_budget)
            .unwrap();
        assert_eq!((&r1.values, &r1.values), (&r2.values, &exp_fib));
        assert!(pool.power_cache().product_hits >= 1);

        let mut scc_ops = Vec::new();
        for blk in 0..3u32 {
            let b = blk * 4;
            scc_ops.push(CompactOp::from_slices(&[b], &[], &[b + 2]));
            scc_ops.push(CompactOp::from_slices(&[b + 1], &[], &[b + 3]));
            scc_ops.push(CompactOp::from_slices(&[b + 2], &[], &[b + 1]));
            let mut dst = vec![b];
            if blk < 2 {
                dst.push(b + 4);
            }
            scc_ops.push(CompactOp::from_slices(&[b + 3], &[], &dst));
        }
        let scc_ir = region_from_flat_ops(scc_ops, 12);
        let mut xs = vec![Nat::ZERO; 12];
        (xs[0], xs[4], xs[8]) = (Nat::from_u64(2), Nat::ONE, Nat::from_u64(3));
        let t1e9 = Nat::from_u64(1_000_000_000);
        let s1 = pool.evaluate(&scc_ir, &xs, &t1e9, None).unwrap();
        let hits_before = pool.power_cache().product_hits;
        let s2 = pool.evaluate(&scc_ir, &xs, &t1e9, None).unwrap();
        let mat_scc = NatMatrix::from_d0_ops(scc_ir.flat_ops().unwrap(), 12);
        let exp_scc = mat_scc
            .apply_binary_power_vec(&xs, &t1e9, &pool.config().bit_budget)
            .unwrap();
        assert_eq!(
            (&s1.values, &s1.values, pool.power_cache().product_hits),
            (&s2.values, &exp_scc, hits_before + 1)
        );

        let mut uni_ops = Vec::new();
        for i in (0..12u32).rev() {
            uni_ops.push(CompactOp::from_slices(&[i], &[], &[12]));
            if i + 1 < 12 {
                uni_ops.push(CompactOp::from_slices(&[12], &[], &[i, i + 1]));
            } else {
                uni_ops.push(CompactOp::from_slices(&[12], &[], &[i]));
            }
        }
        let uni_ir = region_from_flat_ops(uni_ops, 13);
        let mut xu: Vec<Nat> = (1..=12).map(Nat::from_u64).collect();
        xu.push(Nat::ZERO);
        let p2 = |k| {
            Nat::from_u64(2)
                .pow_u64_budget(k, &pool.config().bit_budget)
                .unwrap()
        };
        let (t96, t512) = (p2(96).add_u64(31337), p2(512).add_u64(7));
        let ph_before = pool.power_cache().plan_hits;
        let u96 = pool.evaluate(&uni_ir, &xu, &t96, None).unwrap();
        let u512 = pool.evaluate(&uni_ir, &xu, &t512, None).unwrap();
        assert!(pool.power_cache().plan_hits > ph_before);
        assert_eq!(
            (&u96.values[0], &u96.values[1]),
            (&Nat::ONE, &t96.add_u64(2))
        );
        assert_eq!(
            (&u512.values[0], &u512.values[1]),
            (&Nat::ONE, &t512.add_u64(2))
        );
        assert!(u512.values[11].bit_len() > 2500);
    }

    #[test]
    fn tight_ram_indexed_heap_evicts_lru_and_recooks() {
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: 2048,
            ..PoolConfig::default()
        });
        let hot_ir = region_from_flat_ops(
            vec![
                CompactOp::from_slices(&[0], &[], &[1, 2]),
                CompactOp::from_slices(&[1], &[], &[0]),
                CompactOp::from_slices(&[2], &[], &[1]),
            ],
            3,
        );
        let (hot_x, t50) = ([Nat::ONE, Nat::ONE, Nat::ZERO], Nat::from_u64(50));
        let expected = pool.evaluate(&hot_ir, &hot_x, &t50, None).unwrap().values;
        for step in 0..40u32 {
            let (a, b) = (1 + (step % 7), 1 + ((step / 7) % 6));
            let cold = region_from_flat_ops(
                vec![
                    CompactOp::from_slices(&[0], &[], &[a]),
                    CompactOp::from_slices(&[a], &[], &[8]),
                    CompactOp::from_slices(&[b], &[], &[0]),
                ],
                9,
            );
            let _ = pool.evaluate(&cold, &[Nat::ONE; 9], &t50, None).unwrap();
            assert_eq!(
                pool.evaluate(&hot_ir, &hot_x, &t50, None).unwrap().values,
                expected
            );
            assert!(pool.stats().tracked_bytes <= 2048);
        }
        assert!(pool.stats().evictions > 0);
        assert!(pool.evict_heap.len() <= pool.live_cache_entries() * 2 + 64);
    }
}
