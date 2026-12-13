use super::{pid_index::Alias, Pool};
use crate::EvalError;
use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, IrHash, RegionIr};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::sync::Arc;

const REGISTRY_PRUNE_FLOOR: usize = 1024;

struct ProgramSlot {
    hash: IrHash,
    refs: u32,
    alias: Alias,
}

/// Opaque IDs for one bridge pool. Never recycle an ID, even after LRU eviction.
/// Legacy C IDs live as long as their pool. Managed clients release each reference.
/// Both modes keep at most one hot C program alive outside the cache.
#[derive(Default)]
pub struct ProgramRegistry {
    next_id: u64,
    pool_lifetime_ids: bool,
    live_slots: usize,
    slots: FxHashMap<u64, ProgramSlot>,
    ids: FxHashMap<IrHash, u64>,
    recent: Option<(u64, IrHash)>,
    last: Option<(u64, Arc<RegionIr>)>,
}

impl ProgramRegistry {
    /// For callers of the original C ABI, which has no mandatory release operation.
    pub fn with_pool_lifetime_ids() -> Self {
        Self {
            pool_lifetime_ids: true,
            ..Self::default()
        }
    }

    fn analyze_inner(
        &mut self,
        pool: &mut Pool,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
        track_ref: bool,
    ) -> Result<(u64, Arc<RegionIr>), EvalError> {
        // Even a repeated handle must respect the current request's limits.
        let ir = pool.analyze(pid, limits, max_instructions)?;
        let hash = ir.ir_hash;
        let id = if let Some((rid, rhash)) = self.recent {
            // prune_dead invalidates recent when its slot disappears.
            if rhash == hash {
                rid
            } else {
                self.intern_hash(pid, limits, hash)
            }
        } else {
            self.intern_hash(pid, limits, hash)
        };
        self.recent = Some((id, hash));
        if track_ref {
            self.acquire(id);
        }
        // A sweep must reclaim roughly half the table to amortize its cost.
        // Live and resident slots may overlap, so their sum is an upper bound.
        if !self.pool_lifetime_ids
            && self.slots.len() > REGISTRY_PRUNE_FLOOR
            && self.slots.len() / 2 >= self.live_slots + pool.ir_cache.len()
        {
            self.prune_dead(pool, Some(id));
        }
        Ok((id, ir))
    }

    fn intern_hash(&mut self, pid: &Nat, limits: &Limits, hash: IrHash) -> u64 {
        match self.ids.entry(hash) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let id = self.next_id;
                self.next_id = self.next_id.saturating_add(1);
                self.slots.insert(
                    id,
                    ProgramSlot {
                        hash,
                        refs: 0,
                        alias: Alias::new(pid, limits),
                    },
                );
                entry.insert(id);
                id
            }
        }
    }

    /// The caller owns the IR without reference-counted release (e.g. direct Rust/C tests).
    pub fn analyze(
        &mut self,
        pool: &mut Pool,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
    ) -> Result<(u64, Arc<RegionIr>), EvalError> {
        self.analyze_inner(pool, pid, limits, max_instructions, false)
    }

    /// The caller owns a reference-counted handle and will call [`Self::release`] on drop.
    pub fn analyze_tracked(
        &mut self,
        pool: &mut Pool,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
    ) -> Result<(u64, Arc<RegionIr>), EvalError> {
        self.analyze_inner(pool, pid, limits, max_instructions, true)
    }

    /// The C caller receives only an ID. Move its Arc into a single hot slot
    /// so even immediately evicted IRs can be evaluated without decoding again.
    /// Managed pools transfer one reference to the caller, including on an alias hit.
    pub fn analyze_handle(
        &mut self,
        pool: &mut Pool,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
    ) -> Result<(u64, &RegionIr), EvalError> {
        let (id, ir) =
            self.analyze_inner(pool, pid, limits, max_instructions, !self.pool_lifetime_ids)?;
        let slot = self.last.insert((id, ir));
        Ok((id, &slot.1))
    }

    /// Mark an existing handle ID as held by a live wrapper (e.g. Python `ctypes` `AnalyzedProgram`).
    #[inline]
    pub fn acquire(&mut self, id: u64) {
        if let Some(slot) = self.slots.get_mut(&id) {
            self.live_slots += usize::from(slot.refs == 0);
            slot.refs = slot.refs.saturating_add(1);
        }
    }

    /// Release one live wrapper reference to `id`.
    #[inline]
    pub fn release(&mut self, id: u64) {
        if let Some(slot) = self.slots.get_mut(&id) {
            self.live_slots -= usize::from(slot.refs == 1);
            slot.refs = slot.refs.saturating_sub(1);
        }
    }

    /// Reclaim dead registry entries (`refs == 0` and already evicted from `pool`) and shrink maps.
    pub fn prune_and_shrink(&mut self, pool: &Pool) {
        if !self.pool_lifetime_ids {
            self.prune_dead(pool, None);
        }
        self.slots.shrink_to_fit();
        self.ids.shrink_to_fit();
    }

    fn prune_dead(&mut self, pool: &Pool, keep_id: Option<u64>) {
        let last_id = self.last.as_ref().map(|(id, _)| *id);
        let ids = &mut self.ids;
        self.slots.retain(|&id, slot| {
            let keep = slot.refs > 0
                || Some(id) == keep_id
                || Some(id) == last_id
                || pool.get_ir(&slot.hash).is_some();
            if !keep && ids.get(&slot.hash) == Some(&id) {
                ids.remove(&slot.hash);
            }
            keep
        });
        if let Some((rid, _)) = self.recent {
            if !self.slots.contains_key(&rid) {
                self.recent = None;
            }
        }
        if self.slots.capacity() > 4 * self.slots.len().max(64) {
            self.slots.shrink_to_fit();
            self.ids.shrink_to_fit();
        }
    }

    #[inline]
    pub fn resolve(&mut self, pool: &Pool, id: u64) -> Option<Arc<RegionIr>> {
        if let Some((cached, ir)) = &self.last {
            if *cached == id {
                return Some(Arc::clone(ir));
            }
        }
        let hash = self.slots.get(&id)?.hash;
        if let Some(ir) = pool.get_ir(&hash) {
            return Some(Arc::clone(ir));
        }
        let ir = self.rebuild(pool, id, hash)?;
        self.last = Some((id, Arc::clone(&ir)));
        Some(ir)
    }

    // Reconstruction is not a new analysis. Leave LRU, dirty sets and stats alone.
    #[cold]
    fn rebuild(&self, pool: &Pool, id: u64, hash: IrHash) -> Option<Arc<RegionIr>> {
        let nodes = if let Some(canonical_pid) = pool.lookup_ir_min_pid(&hash) {
            decode(canonical_pid, &Limits::default(), None)
        } else {
            self.slots
                .get(&id)?
                .alias
                .with_key(|(pid, limits)| decode(pid, limits, None))
        }
        .ok()?;
        let ir = lower_tree(&nodes).ok()?;
        (ir.ir_hash == hash).then_some(ir)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PoolConfig;

    fn tiny_pool() -> Pool {
        Pool::new(PoolConfig {
            max_ram_bytes: 1,
            ..PoolConfig::default()
        })
    }

    #[test]
    fn aliases_share_one_handle_and_release_evicted_irs() {
        let mut pool = tiny_pool();
        let mut programs = ProgramRegistry::default();
        let (id, ir) = programs
            .analyze_handle(&mut pool, &Nat::from_u64(343), &Limits::l0(), None)
            .unwrap();
        let hash = ir.ir_hash;
        assert_eq!(id, 0);
        assert!(pool.get_ir(&hash).is_none());
        let weak = Arc::downgrade(&programs.resolve(&pool, id).unwrap());
        let default = Limits::default();
        let (other, _) = programs
            .analyze_handle(&mut pool, &Nat::from_u64(7), &default, None)
            .unwrap();
        assert_ne!(id, other);
        assert!(weak.upgrade().is_none());
        let rebuilt = programs.resolve(&pool, id).unwrap();
        assert_eq!(rebuilt.ir_hash, hash);
        assert!(Arc::ptr_eq(&rebuilt, &programs.resolve(&pool, id).unwrap()));
        assert!(programs.resolve(&pool, u64::MAX).is_none());
        let (alias, _) = programs
            .analyze(&mut pool, &Nat::from_u64(507), &default, None)
            .unwrap();
        assert_eq!(id, alias);
        assert_eq!(programs.slots.len(), 2);
    }

    #[test]
    fn loaded_handle_retains_original_limits_and_checks_rebuilt_hash() {
        let mut pool = tiny_pool();
        let mut programs = ProgramRegistry::default();
        let pid = Nat::from_u64(343);
        let limits = Limits::l0();
        let ir = lower_tree(&decode(&pid, &limits, None).unwrap()).unwrap();
        let hash = ir.ir_hash;
        pool.insert_loaded_ir(ir);
        pool.insert_loaded_pid_index(pid.clone(), limits, hash);
        let (id, _) = programs.analyze(&mut pool, &pid, &limits, None).unwrap();
        assert!(programs.analyze(&mut pool, &pid, &limits, Some(0)).is_err());
        assert_eq!(programs.slots.len(), 1);
        pool.enforce_budget();
        assert!(pool.get_ir(&hash).is_none());
        assert!(pool.lookup_ir_min_pid(&hash).is_none());
        assert_eq!(programs.resolve(&pool, id).unwrap().ir_hash, hash);
        programs.last = None;
        programs.slots.get_mut(&0).unwrap().alias =
            Alias::new(&Nat::from_u64(7), &Limits::default());
        assert!(programs.resolve(&pool, id).is_none());
    }

    #[test]
    fn managed_aliases_survive_until_last_release_then_prune() {
        let mut pool = tiny_pool();
        let mut programs = ProgramRegistry::default();
        let mut held = Vec::new();
        for pid in 1..=REGISTRY_PRUNE_FLOOR + 2 {
            let (id, _) = programs
                .analyze_handle(&mut pool, &Nat::from_u64(pid as u64), &Limits::l0(), None)
                .unwrap();
            held.push(id);
        }
        let (alias, _) = programs
            .analyze_handle(&mut pool, &Nat::ONE, &Limits::default(), None)
            .unwrap();
        assert_eq!(alias, held[0]);
        assert_eq!(programs.live_slots, held.len());
        for id in held {
            programs.release(id);
        }
        assert_eq!(programs.live_slots, 1);
        let (next, _) = programs
            .analyze_handle(&mut pool, &Nat::from_u64(2), &Limits::l0(), None)
            .unwrap();
        assert_eq!(programs.slots.len(), 2);
        assert_eq!(programs.live_slots, 2);
        programs.release(alias);
        programs.prune_and_shrink(&pool);
        assert!(programs.resolve(&pool, alias).is_none());
        assert!(programs.resolve(&pool, next).is_some());
        programs.release(next);
    }

    #[test]
    fn streaming_evictions_bound_registry_without_recycling_ids() {
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: 64 * 1024,
            ..PoolConfig::default()
        });
        let mut programs = ProgramRegistry::default();
        let limits = Limits::l0();
        let (live_id, live_ir) = programs
            .analyze_tracked(&mut pool, &Nat::from_u64(2), &limits, None)
            .unwrap();
        let mut prev_max_id = live_id;
        for pid in 3..=4000u64 {
            let (id, _) = programs
                .analyze_tracked(&mut pool, &Nat::from_u64(pid), &limits, None)
                .unwrap();
            assert!(id >= live_id);
            if id > prev_max_id {
                prev_max_id = id;
            }
            programs.release(id);
        }
        programs.prune_and_shrink(&pool);
        assert!(
            programs.slots.len() <= pool.stats().ir_entries + 4,
            "registry leaked dead entries: slots={} ir={}",
            programs.slots.len(),
            pool.stats().ir_entries
        );
        // Live referenced handle survives pruning and remains resolvable.
        assert_eq!(
            programs.resolve(&pool, live_id).unwrap().ir_hash,
            live_ir.ir_hash
        );
        programs.release(live_id);
    }
}
