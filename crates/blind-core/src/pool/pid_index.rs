//! Compact `Alias`-keyed PID index (`16 B` keys vs `80 B` `(Nat, Limits)`).
use super::{FxHashMap, IrHash, Limits, Nat};
use smallvec::SmallVec;
use std::collections::hash_map::Entry;

type Key = (Nat, Limits);
type Owners = FxHashMap<IrHash, SmallVec<[Alias; 1]>>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Alias {
    Default(u64),
    L0(u64),
    D0(u64),
    Other(Box<Key>),
}

impl Alias {
    #[inline]
    pub(super) fn new(pid: &Nat, limits: &Limits) -> Self {
        if let Some(u) = pid.to_u64() {
            if *limits == Limits::default() {
                return Self::Default(u);
            }
            if *limits == Limits::l0() {
                return Self::L0(u);
            }
            if *limits == Limits::d0() {
                return Self::D0(u);
            }
        }
        Self::Other(Box::new((pid.clone(), *limits)))
    }

    #[inline]
    pub(super) fn from_owned(pid: Nat, limits: Limits) -> Self {
        if let Some(u) = pid.to_u64() {
            if limits == Limits::default() {
                return Self::Default(u);
            }
            if limits == Limits::l0() {
                return Self::L0(u);
            }
            if limits == Limits::d0() {
                return Self::D0(u);
            }
        }
        Self::Other(Box::new((pid, limits)))
    }

    #[inline]
    pub(super) fn with_key<T>(&self, f: impl FnOnce(&Key) -> T) -> T {
        match self {
            Self::Default(pid) => f(&(Nat::from_u64(*pid), Limits::default())),
            Self::L0(pid) => f(&(Nat::from_u64(*pid), Limits::l0())),
            Self::D0(pid) => f(&(Nat::from_u64(*pid), Limits::d0())),
            Self::Other(key) => f(key),
        }
    }

    #[inline]
    pub(super) fn to_key(&self) -> Key {
        match self {
            Self::Default(pid) => (Nat::from_u64(*pid), Limits::default()),
            Self::L0(pid) => (Nat::from_u64(*pid), Limits::l0()),
            Self::D0(pid) => (Nat::from_u64(*pid), Limits::d0()),
            Self::Other(key) => (**key).clone(),
        }
    }

    #[inline]
    pub(super) fn pid_heap_bytes(&self) -> usize {
        match self {
            Self::Other(key) => key.0.heap_bytes(),
            _ => 0,
        }
    }
}

/// Compact read-only handle to the Pool's `(PID, Limits) -> IrHash` index.
#[derive(Default)]
pub struct PidIndex {
    pub(super) forward: FxHashMap<Alias, IrHash>,
    // Both the forward alias and its eviction owner alias may own a BigUint.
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
    /// Number of indexed `(PID, Limits)` aliases currently in RAM.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.forward.len()
    }

    /// True iff no `(PID, Limits)` aliases are currently indexed.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.forward.is_empty()
    }

    /// True iff `(pid, limits)` is present in the index.
    #[inline]
    #[must_use]
    pub fn contains_key(&self, key: &(Nat, Limits)) -> bool {
        self.forward.contains_key(&Alias::new(&key.0, &key.1))
    }

    /// Look up the `IrHash` mapped from `(pid, limits)`.
    #[inline]
    #[must_use]
    pub fn get(&self, key: &(Nat, Limits)) -> Option<&IrHash> {
        self.forward.get(&Alias::new(&key.0, &key.1))
    }

    /// Returns true only for a newly inserted alias. A reload cannot cancel a pending write.
    pub(super) fn insert(&mut self, alias: Alias, hash: IrHash, mut dirty: bool) -> bool {
        let (fresh, owner_alias) = match self.forward.entry(alias) {
            Entry::Vacant(entry) => {
                self.pid_heap_bytes += 2 * entry.key().pid_heap_bytes();
                if !dirty && self.clean.is_none() {
                    entry.insert(hash);
                    return true;
                }
                let cloned = entry.key().clone();
                entry.insert(hash);
                (true, cloned)
            }
            Entry::Occupied(mut entry) => {
                if *entry.get() == hash && !dirty {
                    return false;
                }
                let old = entry.insert(hash);
                let cloned = entry.key().clone();
                dirty |= unlink(&mut self.dirty, old, &cloned);
                if let Some(clean) = &mut self.clean {
                    unlink(clean, old, &cloned);
                }
                (false, cloned)
            }
        };
        if dirty {
            self.dirty.entry(hash).or_default().push(owner_alias);
        } else if let Some(clean) = &mut self.clean {
            clean.entry(hash).or_default().push(owner_alias);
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
            if self.dirty.len() != self.forward.len()
                && self.dirty.values().map(|keys| keys.len()).sum::<usize>() != self.forward.len()
            {
                let pending: super::FxHashSet<Alias> =
                    self.dirty.values().flatten().cloned().collect();
                for (alias, &owner) in &self.forward {
                    if !pending.contains(alias) {
                        owners.entry(owner).or_default().push(alias.clone());
                    }
                }
            }
            self.clean = Some(owners);
        }
        let clean = self.clean.as_mut().unwrap();
        for owners in [&mut self.dirty, clean] {
            if let Some(keys) = owners.remove(&hash) {
                for alias in keys {
                    if self.forward.remove(&alias).is_some() {
                        self.pid_heap_bytes -= 2 * alias.pid_heap_bytes();
                    }
                }
            }
        }
    }

    pub(super) fn pending(&self) -> impl Iterator<Item = (Key, &IrHash)> {
        self.dirty
            .values()
            .flatten()
            .filter_map(|alias| self.forward.get(alias).map(|h| (alias.to_key(), h)))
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
        assert_eq!(core::mem::size_of::<Alias>(), 16);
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
        let mk = |k: &Key| Alias::new(&k.0, &k.1);
        assert!(index.insert(mk(&loaded), a, false));
        assert!(index.insert(mk(&local), a, true));
        assert!(index.insert(mk(&moved), a, true));
        assert!(index.insert(mk(&large), b, true));
        assert_eq!(index.pid_heap_bytes, 2 * large.0.heap_bytes());
        assert!(!index.insert(mk(&local), a, false));
        assert!(!index.insert(mk(&moved), b, false));
        assert_eq!(index.pending().count(), 3);
        assert!(index
            .pending()
            .any(|(key, owner)| key == moved && *owner == b));

        index.evict(a);
        assert!(!index.contains_key(&loaded));
        assert!(!index.contains_key(&local));
        assert_eq!(index.pending().count(), 2);
        index.clear_dirty();
        assert!(!index.has_dirty());
        assert_eq!(index.get(&large), Some(&b));
        assert!(!index.insert(mk(&moved), a, false));
        assert!(!index.insert(mk(&large), b, true));
        index.evict(b);
        assert_eq!(index.pid_heap_bytes, 0);
        assert!(!index.has_dirty());
        assert_eq!(index.len(), 1);
        assert_eq!(index.get(&moved), Some(&a));
        index.evict(a);
        assert!(index.is_empty());
    }
}
