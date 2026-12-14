pub(crate) mod budget;
mod disk_api;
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
use blind_ir::{lower_tree, CompactOp, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

use crate::d0::{
    compile_leaf_matrix, GuardFlowPlan, LeafMatrix, LeafMatrixHash, MatrixHash, MatrixPowerCache,
    NatMatrix, SupportGraph, SupportHash,
};
use crate::hierarchy::partial_auto::PartialAutoCacheEntry;
use crate::hierarchy::summary::ChildSummary;
use crate::pool::disk_api::PhaseAtlasCache;
use crate::types::{EvalError, PoolConfig, PoolStats};

use budget::ir_tracked_bytes;
use evict::{update_min_pid, CacheEntry, CachedDecomp, EvictHeap, EvictKey, GuardKey};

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
    pub(crate) l2_alg_plans:
        FxHashMap<IrHash, Option<Arc<crate::hierarchy::l2_alg_loops::L2AlgPlan>>>,
    phase_atlases: PhaseAtlasCache,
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
            l2_alg_plans: FxHashMap::default(),
            phase_atlases: PhaseAtlasCache::default(),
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
        self.config.max_ram_bytes.saturating_sub(self.cache_bytes())
    }

    #[must_use]
    pub const fn power_cache(&self) -> &MatrixPowerCache {
        &self.power_cache
    }

    #[must_use]
    pub fn stats(&self) -> PoolStats {
        let mut s = self.stats;
        s.tracked_bytes = self.cache_bytes();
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::d0::MaskKey;
    use crate::StopResult;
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

    #[test]
    fn phase_atlas_cache_hits_fast_prove_never_and_evicts_under_budget() {
        let mut pool = Pool::default();
        let ir = region_from_flat_ops(vec![CompactOp::from_slices(&[0, 1], &[], &[2])], 3);
        let a1 = pool.get_or_build_phase_atlas(&ir, 0).unwrap();
        let a2 = pool.get_or_build_phase_atlas(&ir, 0).unwrap();
        assert!(Arc::ptr_eq(&a1, &a2));
        assert_eq!(pool.phase_atlas_cache_stats(), (1, 1, 1));

        // Fast-path prove_never uses cached PhaseAtlas and returns a verified certificate.
        let init = [Nat::from_u64(7), Nat::from_u64(3), Nat::from_u64(1)];
        let cert = pool.prove_never(&ir, &init, 0, None).unwrap();
        crate::verify_proof_certificate(ir.flat_ops().unwrap(), ir.width, &init, &cert).unwrap();
        assert!(pool.phase_atlas_cache_stats().1 >= 2);
        // Halting state returns None cleanly.
        assert!(pool
            .prove_never(
                &ir,
                &[Nat::from_u64(3), Nat::from_u64(7), Nat::ONE],
                0,
                None
            )
            .is_none());

        // Tight budget evicts PhaseAtlas entries cleanly with zero tracked_bytes drift.
        let mut tight = Pool::new(PoolConfig {
            max_ram_bytes: 4096,
            ..PoolConfig::default()
        });
        for p in 1u64..=80 {
            let ir_p = tight
                .analyze(&Nat::from_u64(p), &Limits::l0(), None)
                .unwrap();
            let _ = tight.get_or_build_phase_atlas(&ir_p, 0);
            assert!(tight.stats().tracked_bytes <= 4096 + 1024);
        }
        assert!(tight.stats().evictions > 0);
        tight.shrink_to_fit();
        assert!(tight.stats().tracked_bytes <= 4096);
    }
}
