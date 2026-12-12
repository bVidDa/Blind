use super::{pid_index::Alias, Pool};
use crate::EvalError;
use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, IrHash, RegionIr};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::sync::Arc;

/// Opaque IDs for one bridge pool. Never recycle an ID, even after LRU eviction.
/// Keep only the last C program (or one reconstruction) alive outside the cache.
#[derive(Default)]
pub struct ProgramRegistry {
    hashes: Vec<IrHash>,
    ids: FxHashMap<IrHash, usize>,
    // Persisted PID index hits can predate the in-memory canonical PID map.
    disk_inputs: FxHashMap<usize, Alias>,
    recent: usize,
    last: Option<(u64, Arc<RegionIr>)>,
}

impl ProgramRegistry {
    /// The caller owns the IR (e.g. a Python AnalyzedProgram).
    pub fn analyze(
        &mut self,
        pool: &mut Pool,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
    ) -> Result<(u64, Arc<RegionIr>), EvalError> {
        // Even a repeated handle must respect the current request's limits.
        let ir = pool.analyze(pid, limits, max_instructions)?;
        let hash = ir.ir_hash;
        if self.hashes.get(self.recent) != Some(&hash) {
            self.recent = match self.ids.entry(hash) {
                Entry::Occupied(entry) => *entry.get(),
                Entry::Vacant(entry) => {
                    let id = self.hashes.len();
                    if pool.lookup_ir_min_pid(&hash).is_none() {
                        self.disk_inputs.insert(id, Alias::new(pid, limits));
                    }
                    self.hashes.push(hash);
                    entry.insert(id);
                    id
                }
            };
        }
        Ok((self.recent as u64, ir))
    }

    /// The C caller receives only an ID. Move its Arc into a single hot slot
    /// so even immediately evicted IRs can be evaluated without decoding again.
    pub fn analyze_handle(
        &mut self,
        pool: &mut Pool,
        pid: &Nat,
        limits: &Limits,
        max_instructions: Option<usize>,
    ) -> Result<(u64, &RegionIr), EvalError> {
        let (id, ir) = self.analyze(pool, pid, limits, max_instructions)?;
        let slot = self.last.insert((id, ir));
        Ok((id, &slot.1))
    }

    #[inline]
    pub fn resolve(&mut self, pool: &Pool, id: u64) -> Option<Arc<RegionIr>> {
        if let Some((cached, ir)) = &self.last {
            if *cached == id {
                return Some(Arc::clone(ir));
            }
        }
        let index = usize::try_from(id).ok()?;
        let hash = *self.hashes.get(index)?;
        if let Some(ir) = pool.get_ir(&hash) {
            return Some(Arc::clone(ir));
        }
        let ir = self.rebuild(pool, index, hash)?;
        self.last = Some((id, Arc::clone(&ir)));
        Some(ir)
    }

    // Reconstruction is not a new analysis. Leave LRU, dirty sets and stats alone.
    #[cold]
    fn rebuild(&self, pool: &Pool, index: usize, hash: IrHash) -> Option<Arc<RegionIr>> {
        let nodes = match self.disk_inputs.get(&index) {
            Some(alias) => alias.with_key(|(pid, limits)| decode(pid, limits, None)),
            None => decode(pool.lookup_ir_min_pid(&hash)?, &Limits::default(), None),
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
        assert_eq!(programs.hashes.len(), 2);
        assert!(programs.disk_inputs.is_empty());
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
        assert_eq!(programs.hashes.len(), 1);
        pool.enforce_budget();
        assert!(pool.get_ir(&hash).is_none());
        assert!(pool.lookup_ir_min_pid(&hash).is_none());
        assert_eq!(programs.resolve(&pool, id).unwrap().ir_hash, hash);
        programs.last = None;
        programs
            .disk_inputs
            .insert(0, Alias::new(&Nat::from_u64(7), &Limits::default()));
        assert!(programs.resolve(&pool, id).is_none());
    }
}
