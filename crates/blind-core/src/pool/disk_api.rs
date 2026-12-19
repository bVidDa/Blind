use blind_bigint::Nat;
use blind_ir::{decompose_region, CompactOp, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::FxHashMap;
use std::sync::Arc;

use super::budget::{
    decomp_singleton_bytes, decomp_tracked_bytes, guard_flow_tracked_bytes,
    phase_atlas_tracked_bytes, summary_tracked_bytes,
};
use super::evict::{
    get_or_insert_guard, update_min_pid, CacheEntry, CachedDecomp, EvictKey, GuardKey,
};
use super::Pool;
use crate::d0::{
    LeafMatrixHash, MaskKey, MatrixHash, NatMatrix, SupportGraph, SupportHash, SupportMatrix,
};
use crate::hierarchy::eval_region_with_pool;
use crate::hierarchy::summary::{build_child_summary, ChildSummary};
use crate::l0::phase_atlas::{build_phase_atlas, try_certify_never_from_atlas, PhaseAtlas};
use crate::proof_cert::{prove_never_certificate, ProofCertificate};
use crate::types::{EvalError, EvalResult, StopResult};

/// Bounded LRU-evictable cache of `Arc<PhaseAtlas>` keyed by `(IrHash, stop_var as u32)`,
/// governed by `Pool::evict_heap` (`EvictKey::PhaseAtlas`) and `Pool::config.max_ram_bytes`.
#[derive(Debug, Default)]
pub(super) struct PhaseAtlasCache {
    pub(super) entries: FxHashMap<(IrHash, u32), CacheEntry<Arc<PhaseAtlas>>>,
    pub(super) hits: u64,
    pub(super) misses: u64,
}

impl Pool {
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
        self.ir_cache.get(h).and_then(|e| e.value.min_pid.as_ref())
    }

    pub fn get_ir(&self, hash: &IrHash) -> Option<&Arc<RegionIr>> {
        self.ir_cache.get(hash).map(|e| &e.value.ir)
    }

    pub fn get_matrix(&self, hash: &MatrixHash) -> Option<&Arc<NatMatrix>> {
        self.matrix_cache.get(hash).map(|e| &e.value)
    }

    /// Return `Some(decomp)` for multi-component/sink regions, or `None` for singletons
    /// without cloning `RegionIr` into `decomp_cache`.
    pub fn get_or_decompose(&mut self, region: &RegionIr) -> Option<Arc<RegionDecomposition>> {
        let hash = region.ir_hash;
        let now = self.tick();
        if let Some(entry) = self.ir_cache.get(&hash) {
            if entry.value.is_singleton_decomp() {
                return None;
            }
        }
        if let Some(entry) = self.decomp_cache.get_mut(&hash) {
            entry.set_timestamp(now);
            let res = match &entry.value {
                CachedDecomp::Singleton => None,
                CachedDecomp::Multi(d) => Some(Arc::clone(d)),
            };
            self.record_touch(now, EvictKey::Decomp(hash));
            if let Some(ref d) = res {
                if self.is_canonical_ir(&hash)
                    && d.parts
                        .first()
                        .is_some_and(|p| !self.is_canonical_ir(&p.region.ir_hash))
                {
                    self.register_canonical_decomp(&hash, d);
                }
            }
            return res;
        }
        let mut decomp = decompose_region(region);
        if decomp.parts.len() <= 1 && decomp.write_only_sinks.is_empty() {
            if let Some(entry) = self.ir_cache.get_mut(&hash) {
                entry.value.flags |= super::budget::IR_FLAG_SINGLETON_DECOMP;
                return None;
            }
            if region.width <= 1
                || (!region.has_calls && region.flat_ops().is_some_and(|o| o.len() <= 1))
            {
                return None;
            }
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
        decomp.parts.shrink_to_fit();
        decomp.untouched_vars.shrink_to_fit();
        decomp.write_only_sinks.shrink_to_fit();
        for p in &mut decomp.parts {
            if let Some(existing) = self.ir_cache.get(&p.region.ir_hash) {
                p.region = Arc::clone(&existing.value.ir);
            } else if let Some(existing) = self
                .sub_ir_intern
                .get(&p.region.ir_hash)
                .and_then(std::sync::Weak::upgrade)
            {
                p.region = existing;
            } else {
                self.sub_ir_intern
                    .insert(p.region.ir_hash, Arc::downgrade(&p.region));
            }
            p.local_to_parent.shrink_to_fit();
            p.additive_local_sinks.shrink_to_fit();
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
        self.ir_cache
            .get(hash)
            .and_then(|e| e.value.d0_pair.as_deref())
            .or_else(|| self.d0_sub_links.get(hash))
    }

    /// Ensure a `ChildSummary` is cached for `region` without cloning it on hits.
    pub fn warm_child_summary(&mut self, region: &RegionIr) {
        let ir_hash = region.ir_hash;
        let now = self.tick();
        if let Some(entry) = self.child_summaries.get_mut(&ir_hash) {
            entry.set_timestamp(now);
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
            entry.set_timestamp(now);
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

        if let Some(sv) = stop_variable {
            let (mhash, shash) = if let Some(&pair) = self.get_d0_link(&ir_hash) {
                pair
            } else {
                let mat = NatMatrix::from_d0_ops(ops, width);
                let (mh, sh, _) = self.intern_matrix_and_support_opt(mat, persist);
                self.set_d0_link(ir_hash, (mh, sh));
                if persist {
                    self.dirty_d0_links.insert(ir_hash);
                }
                (mh, sh)
            };
            if let Some(min_pid) = self.lookup_ir_min_pid(&ir_hash).cloned() {
                if update_min_pid(&mut self.reverse_matrix_pids, mhash, &min_pid) {
                    self.dirty_reverse_pids.insert((1, mhash.0));
                }
            }
            if !self.matrix_cache.contains_key(&mhash) || !self.support_cache.contains_key(&shash) {
                let mat = NatMatrix::from_d0_ops(ops, width);
                self.intern_matrix_and_support_opt(mat, persist);
            } else {
                let now = self.tick();
                if let Some(me) = self.matrix_cache.get_mut(&mhash) {
                    me.set_timestamp(now);
                    self.stats.matrix_hits += 1;
                    self.record_touch(now, EvictKey::Matrix(mhash));
                }
                if let Some(se) = self.support_cache.get_mut(&shash) {
                    se.set_timestamp(now);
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

        // Lazy SupportGraph path: when stop_variable is None, avoid constructing or caching
        // SupportGraph while still recording `(mhash, shash)` in `d0_links`.
        let (mhash, mat) = if let Some(&(mh, _)) = self.get_d0_link(&ir_hash) {
            let now = self.tick();
            if let Some(me) = self.matrix_cache.get_mut(&mh) {
                me.set_timestamp(now);
                let arc = Arc::clone(&me.value);
                self.stats.matrix_hits += 1;
                self.record_touch(now, EvictKey::Matrix(mh));
                (mh, arc)
            } else {
                let mat = NatMatrix::from_d0_ops(ops, width);
                let (mh, _, arc) = self.intern_matrix_only_opt(mat, persist);
                (mh, arc)
            }
        } else {
            let mat = NatMatrix::from_d0_ops(ops, width);
            let (mh, sh, arc) = self.intern_matrix_only_opt(mat, persist);
            self.set_d0_link(ir_hash, (mh, sh));
            if persist {
                self.dirty_d0_links.insert(ir_hash);
            }
            (mh, arc)
        };
        if let Some(min_pid) = self.lookup_ir_min_pid(&ir_hash).cloned() {
            if update_min_pid(&mut self.reverse_matrix_pids, mhash, &min_pid) {
                self.dirty_reverse_pids.insert((1, mhash.0));
            }
        }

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
        let (values, touches) = match self.power_cache.eval_power_opt(
            mat,
            initial,
            steps,
            &self.config.bit_budget,
            self.config.max_ram_bytes,
            now,
            &mut self.tracked_bytes,
            persist,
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

    pub(crate) fn eval_matrix_power_cached_ephemeral(
        &mut self,
        mat: &NatMatrix,
        initial: &[Nat],
        steps: &Nat,
    ) -> Result<Vec<Nat>, EvalError> {
        self.run_power_cached_opt(mat, initial, steps, false)
    }

    pub(crate) fn pow_matrix_cached_ephemeral(
        &mut self,
        mat: &NatMatrix,
        steps: &Nat,
    ) -> Result<NatMatrix, EvalError> {
        let now = self.tick();
        let plan_misses_before = self.power_cache.plan_misses;
        let (prod, touches) = match self.power_cache.pow_matrix_cached(
            mat,
            steps,
            &self.config.bit_budget,
            self.config.max_ram_bytes,
            now,
            &mut self.tracked_bytes,
            false,
        ) {
            Ok(res) => res,
            Err(err) => {
                self.rebuild_evict_heap();
                self.enforce_budget();
                return Err(err);
            }
        };
        self.power_cache.plan_misses = plan_misses_before;
        self.record_power_touches(&touches);
        self.enforce_budget();
        Ok(prod)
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
            if let Some(min_pid) = self.lookup_ir_min_pid(&ir_hash).cloned() {
                if update_min_pid(&mut self.reverse_leaf_pids, h, &min_pid) {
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
            entry.set_timestamp(now);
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
        if self
            .ir_cache
            .get(&region.ir_hash)
            .is_some_and(|e| !e.value.is_canonical())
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
        if self
            .ir_cache
            .get(&region.ir_hash)
            .is_some_and(|e| !e.value.is_canonical())
        {
            self.register_canonical_tree(region);
        }
        crate::hierarchy::stop::first_zero_until(self, region, initial, steps, stop_variable)
    }

    /// Returns `(cached_entries, hits, misses)` for the Pool's `PhaseAtlas` cache.
    #[must_use]
    pub fn phase_atlas_cache_stats(&self) -> (usize, u64, u64) {
        (
            self.phase_atlases.entries.len(),
            self.phase_atlases.hits,
            self.phase_atlases.misses,
        )
    }

    /// Borrow a cached `PhaseAtlas` for `(ir_hash, stop_var)` without mutating LRU order.
    #[must_use]
    pub fn get_phase_atlas(&self, ir_hash: &IrHash, stop_var: usize) -> Option<&Arc<PhaseAtlas>> {
        let sv = u32::try_from(stop_var).ok()?;
        self.phase_atlases
            .entries
            .get(&(*ir_hash, sv))
            .map(|e| &e.value)
    }

    /// Hydrate a persisted `PhaseAtlas` into the Pool under `max_ram_bytes` budget control.
    pub fn insert_loaded_phase_atlas(&mut self, ir_hash: IrHash, atlas: PhaseAtlas) {
        let Ok(sv) = u32::try_from(atlas.stop_var) else {
            return;
        };
        let key = (ir_hash, sv);
        if self.phase_atlases.entries.contains_key(&key) {
            return;
        }
        let now = self.tick();
        let bytes = phase_atlas_tracked_bytes(&atlas);
        let arc = Arc::new(atlas);
        self.tracked_bytes += bytes;
        self.phase_atlases.entries.insert(
            key,
            CacheEntry {
                value: arc,
                bytes,
                last_used: now,
            },
        );
        self.record_touch(now, EvictKey::PhaseAtlas(ir_hash, sv));
        self.stats.disk_loads += 1;
        self.enforce_budget();
    }

    /// Look up or build and cache an exact `Arc<PhaseAtlas>` for a flat L0 `region` and `stop_var`.
    pub fn get_or_build_phase_atlas(
        &mut self,
        region: &RegionIr,
        stop_var: usize,
    ) -> Option<Arc<PhaseAtlas>> {
        let sv = u32::try_from(stop_var).ok()?;
        let key = (region.ir_hash, sv);
        let now = self.tick();
        if let Some(entry) = self.phase_atlases.entries.get_mut(&key) {
            entry.set_timestamp(now);
            let arc = Arc::clone(&entry.value);
            self.phase_atlases.hits += 1;
            self.record_touch(now, EvictKey::PhaseAtlas(region.ir_hash, sv));
            return Some(arc);
        }
        let ops = region.flat_ops()?;
        self.phase_atlases.misses += 1;
        let atlas = build_phase_atlas(ops, region.width, stop_var)?;
        let bytes = phase_atlas_tracked_bytes(&atlas);
        let arc = Arc::new(atlas);
        self.tracked_bytes += bytes;
        self.phase_atlases.entries.insert(
            key,
            CacheEntry {
                value: Arc::clone(&arc),
                bytes,
                last_used: now,
            },
        );
        self.record_touch(now, EvictKey::PhaseAtlas(region.ir_hash, sv));
        self.enforce_budget();
        Some(arc)
    }

    /// Fast-path non-termination prover backed by the Pool's cached `PhaseAtlas`.
    ///
    /// When a `PhaseAtlas` is cached for `(region.ir_hash, stop_var)`, classifies `initial`
    /// in ~50-150 ns via `try_certify_never_from_atlas` before falling back to full proof search.
    pub fn prove_never(
        &mut self,
        region: &RegionIr,
        initial: &[Nat],
        stop_var: usize,
        pid: Option<&Nat>,
    ) -> Option<ProofCertificate> {
        if let Some(ops) = region.flat_ops() {
            let cached = if let Ok(sv) = u32::try_from(stop_var) {
                let key = (region.ir_hash, sv);
                let now = self.tick();
                if let Some(entry) = self.phase_atlases.entries.get_mut(&key) {
                    entry.set_timestamp(now);
                    let arc = Arc::clone(&entry.value);
                    self.phase_atlases.hits += 1;
                    self.record_touch(now, EvictKey::PhaseAtlas(region.ir_hash, sv));
                    Some(arc)
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(atlas) = cached {
                if matches!(
                    atlas.classify_state(initial).phase,
                    crate::l0::PhaseKind::Halts { .. }
                ) {
                    return None;
                }
                if let Some(mut cert) = try_certify_never_from_atlas(ops, &atlas, initial) {
                    cert.pid = pid.map(Nat::to_decimal_string);
                    return Some(cert);
                }
            }
            return prove_never_certificate(ops, region.width, initial, stop_var, pid);
        }
        crate::hierarchy::prove_never_region_certificate(region, initial, stop_var, pid)
    }
}
