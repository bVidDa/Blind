//! Keep one full lookup key. Pending writes and eviction share compact owner lists.
use super::{FxHashMap, IrHash, Limits, Nat};
use smallvec::SmallVec;
use std::collections::hash_map::Entry;

type Key = (Nat, Limits);
type Owners = FxHashMap<IrHash, SmallVec<[Alias; 1]>>;

#[derive(PartialEq, Eq)]
pub(super) enum Alias {
    Default(u64),
    L0(u64),
    D0(u64),
    Other(Box<Key>),
}

impl Alias {
    pub(super) fn new(pid: &Nat, limits: &Limits) -> Self {
        if let Some(pid) = pid.to_u64() {
            if *limits == Limits::default() {
                return Self::Default(pid);
            }
            if *limits == Limits::l0() {
                return Self::L0(pid);
            }
            if *limits == Limits::d0() {
                return Self::D0(pid);
            }
        }
        Self::Other(Box::new((pid.clone(), *limits)))
    }

    pub(super) fn with_key<T>(&self, f: impl FnOnce(&Key) -> T) -> T {
        match self {
            Self::Default(pid) => f(&(Nat::from_u64(*pid), Limits::default())),
            Self::L0(pid) => f(&(Nat::from_u64(*pid), Limits::l0())),
            Self::D0(pid) => f(&(Nat::from_u64(*pid), Limits::d0())),
            Self::Other(key) => f(key),
        }
    }
}

#[derive(Default)]
pub(super) struct PidIndex {
    pub(super) forward: FxHashMap<Key, IrHash>,
    // Both the forward key and its eviction alias may own a BigUint.
    pub(super) pid_heap_bytes: usize,
    dirty: Owners,
    // Clean snapshots need no duplicate bookkeeping until the first actual eviction.
    clean: Option<Owners>,
}

fn unlink(owners: &mut Owners, hash: IrHash, alias: &Alias) -> bool {
    let Entry::Occupied(mut entry) = owners.entry(hash) else {
        return false;
    };
    let Some(i) = entry.get().iter().position(|a| a == alias) else {
        return false;
    };
    entry.get_mut().swap_remove(i);
    if entry.get().is_empty() {
        entry.remove();
    }
    true
}

impl PidIndex {
    /// Returns true only for a newly inserted key. A reload cannot cancel a pending write.
    pub(super) fn insert(&mut self, key: Key, hash: IrHash, mut dirty: bool) -> bool {
        let (fresh, alias) = match self.forward.entry(key) {
            Entry::Vacant(entry) => {
                self.pid_heap_bytes += 2 * entry.key().0.heap_bytes();
                if !dirty && self.clean.is_none() {
                    entry.insert(hash);
                    return true;
                }
                let alias = Alias::new(&entry.key().0, &entry.key().1);
                entry.insert(hash);
                (true, alias)
            }
            Entry::Occupied(mut entry) => {
                if *entry.get() == hash && !dirty {
                    return false;
                }
                let old = entry.insert(hash);
                let alias = Alias::new(&entry.key().0, &entry.key().1);
                dirty |= unlink(&mut self.dirty, old, &alias);
                if let Some(clean) = &mut self.clean {
                    unlink(clean, old, &alias);
                }
                (false, alias)
            }
        };
        if dirty {
            self.dirty.entry(hash).or_default().push(alias);
        } else if let Some(clean) = &mut self.clean {
            clean.entry(hash).or_default().push(alias);
        }
        fresh
    }

    pub(super) fn shrink_to_fit(&mut self) {
        self.forward.shrink_to_fit();
        self.dirty.shrink_to_fit();
        if let Some(clean) = &mut self.clean {
            clean.shrink_to_fit();
        }
    }

    pub(super) fn is_bloated(&self, floor: usize) -> bool {
        self.dirty.capacity() > 4 * self.dirty.len().max(floor)
            || self
                .clean
                .as_ref()
                .is_some_and(|c| c.capacity() > 4 * c.len().max(floor))
    }

    pub(super) fn evict(&mut self, hash: IrHash) {
        if self.clean.is_none() {
            let mut owners = Owners::default();
            // The common streaming case has one pending alias for every key.
            // Mixed snapshots need a single linear partition, even for many aliases.
            if self.dirty.len() != self.forward.len()
                && self.dirty.values().map(|keys| keys.len()).sum::<usize>() != self.forward.len()
            {
                let pending: super::FxHashSet<_> = self.pending().map(|(key, _)| key).collect();
                for (key, &owner) in &self.forward {
                    if !pending.contains(key) {
                        owners
                            .entry(owner)
                            .or_default()
                            .push(Alias::new(&key.0, &key.1));
                    }
                }
            }
            self.clean = Some(owners);
        }
        let clean = self.clean.as_mut().unwrap();
        for owners in [&mut self.dirty, clean] {
            if let Some(keys) = owners.remove(&hash) {
                for alias in keys {
                    alias.with_key(|key| {
                        if self.forward.remove(key).is_some() {
                            self.pid_heap_bytes -= 2 * key.0.heap_bytes();
                        }
                    });
                }
            }
        }
    }

    pub(super) fn pending(&self) -> impl Iterator<Item = (&Key, &IrHash)> {
        self.dirty
            .values()
            .flatten()
            .filter_map(|alias| alias.with_key(|key| self.forward.get_key_value(key)))
    }

    pub(super) fn has_dirty(&self) -> bool {
        !self.dirty.is_empty()
    }

    pub(super) fn clear_dirty(&mut self) {
        if let Some(clean) = &mut self.clean {
            for (owner, aliases) in self.dirty.drain() {
                clean.entry(owner).or_default().extend(aliases);
            }
        } else {
            self.dirty.clear();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Pool, PoolConfig};

    fn limits(i: u64) -> Limits {
        Limits {
            max_depth: Some(i),
            ..Limits::default()
        }
    }

    #[test]
    fn aliases_pay_once_and_follow_their_owner_on_eviction() {
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: 65_536,
            ..PoolConfig::default()
        });
        let ir = pool.analyze(&Nat::ONE, &limits(1), None).unwrap();
        let base = pool.stats().tracked_bytes;
        pool.analyze(&Nat::ONE, &limits(2), None).unwrap();
        let pair = pool.stats().tracked_bytes;
        assert!(pair > base);
        pool.clear_dirty();
        pool.insert_loaded_pid_index(Nat::ONE, limits(2), ir.ir_hash);
        pool.analyze(&Nat::ONE, &limits(2), None).unwrap();
        assert_eq!(pool.stats().tracked_bytes, pair);
        assert_eq!(pool.remaining_cache_bytes(), 65_536 - pair);
        for i in 3..=10_000 {
            let current = pool.analyze(&Nat::ONE, &limits(i), None).unwrap();
            assert_eq!(current.ir_hash, ir.ir_hash);
            assert!(pool.stats().tracked_bytes <= 65_536);
            assert!(pool.pid_index().len() < 1024);
        }
        assert!(pool.stats().evictions > 0);
        pool.config.max_ram_bytes = 1;
        pool.enforce_budget();
        assert!(pool.pid_index().is_empty());
        assert_eq!(pool.dirty_pid_index_entries().count(), 0);
        assert_eq!(pool.stats().tracked_bytes, 0);
    }

    #[test]
    fn clean_alias_admission_is_bounded_in_both_load_orders() {
        let ir = Pool::default()
            .analyze(&Nat::ONE, &limits(1), None)
            .unwrap();
        for keys_first in [false, true] {
            let mut pool = Pool::new(PoolConfig {
                max_ram_bytes: 65_536,
                ..PoolConfig::default()
            });
            if !keys_first {
                pool.insert_loaded_ir(ir.clone());
            }
            for i in 1..=10_000 {
                pool.insert_loaded_pid_index(Nat::ONE, limits(i), ir.ir_hash);
            }
            let n = pool.pid_index().len();
            assert!((2..1024).contains(&n));
            assert_eq!(pool.stats().disk_loads, n as u64 + u64::from(!keys_first));
            if keys_first {
                pool.insert_loaded_ir(ir.clone());
            }
            pool.enforce_budget();
            assert!(pool.stats().tracked_bytes <= 65_536);
            assert_eq!(pool.pid_index().len(), n);
            assert!(!pool.has_dirty());
            assert_eq!(
                pool.analyze(&Nat::ONE, &limits(1), None).unwrap().ir_hash,
                ir.ir_hash
            );
            assert_eq!(pool.stats().ir_hits, 1);
        }
    }

    #[test]
    fn mixed_aliases_survive_reload_save_and_owner_changes() {
        let mut index = PidIndex::default();
        let a = IrHash([1; 16]);
        let b = IrHash([2; 16]);
        let loaded = (Nat::from_u64(343), Limits::l0());
        let local = (Nat::from_u64(507), Limits::default());
        let moved = (Nat::from_u64(u64::MAX), Limits::d0());
        let large = (
            Nat::from_decimal_str("18446744073709551616").unwrap(),
            Limits {
                max_children: Some(5),
                ..Limits::default()
            },
        );
        assert!(index.insert(loaded.clone(), a, false));
        assert!(index.insert(local.clone(), a, true));
        assert!(index.insert(moved.clone(), a, true));
        assert!(index.insert(large.clone(), b, true));
        assert_eq!(index.pid_heap_bytes, 2 * large.0.heap_bytes());
        assert!(!index.insert(local.clone(), a, false));
        assert!(!index.insert(moved.clone(), b, false));
        assert_eq!(index.pending().count(), 3);
        assert!(index
            .pending()
            .any(|(key, owner)| *key == moved && *owner == b));

        index.evict(a);
        assert!(!index.forward.contains_key(&loaded));
        assert!(!index.forward.contains_key(&local));
        assert_eq!(index.pending().count(), 2);
        index.clear_dirty();
        assert!(!index.has_dirty());
        assert_eq!(index.forward[&large], b);
        assert!(!index.insert(moved.clone(), a, false));
        assert!(!index.insert(large.clone(), b, true));
        index.evict(b);
        assert_eq!(index.pid_heap_bytes, 0);
        assert!(!index.has_dirty());
        assert_eq!(index.forward.len(), 1);
        assert_eq!(index.forward[&moved], a);
        index.evict(a);
        assert!(index.forward.is_empty());
    }
}
