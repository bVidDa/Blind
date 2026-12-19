//! Semantic `Quotient-Cache` & automatic cross-PID duality detector.
//!
//! Maps `(quotient_hash: [u8; 32], stop_var: usize)` to cached classification & proof
//! outcomes (`QuotientCacheEntry`), automatically detecting distinct PIDs that collapse
//! to the exact same semantic quotient (`dualities()`).

use blind_ir::{prune_dead_at_cut, CompactOp, Hasher128, RegionIr};
use rustc_hash::FxHashMap;
use serde::Serialize;

use crate::d0::{compile_edge_dd, compile_leaf_matrix, NatMatrix};
use crate::hierarchy::summary::quotient::quotient_key;

const DEFAULT_LEAF_BUDGET: usize = 8;
pub const MAX_QUOTIENT_ENTRIES: usize = 65_536;
pub const MAX_STRICT_CLASSES: usize = 131_072;
pub const MAX_COLLIDED_PIDS_PER_ENTRY: usize = 64;

/// Cached semantic outcome for a `(quotient_hash, stop_var)` key.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct QuotientCacheEntry {
    pub canonical_pid: String,
    pub engine_class: String,
    pub never_proved: Option<bool>,
    pub hit_count: u64,
    pub collided_pids: Vec<String>,
}

/// Summary statistics for [`QuotientCache`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct QuotientCacheStats {
    pub entries: usize,
    pub hits: u64,
    pub misses: u64,
    pub dualities_detected: u64,
}

/// A detected cross-PID semantic duality sharing the exact same 32-byte `quotient_hash`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct QuotientDuality {
    pub quotient_hash: [u8; 32],
    pub stop_var: usize,
    pub canonical_pid: String,
    pub dual_pid: String,
    pub engine_class: String,
}

/// Outcome returned by [`QuotientCache::record_or_lookup`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuotientLookupResult {
    /// First time this `(quotient_hash, stop_var)` was observed; inserted into cache.
    Miss(QuotientCacheEntry),
    /// Existing entry matched this `(quotient_hash, stop_var)`; `new_duality` is true iff a
    /// previously unseen distinct PID collided with `entry.canonical_pid`.
    Hit {
        entry: QuotientCacheEntry,
        new_duality: bool,
    },
}

impl QuotientLookupResult {
    /// True iff this call hit an existing cache entry.
    #[must_use]
    pub const fn is_hit(&self) -> bool {
        matches!(self, Self::Hit { .. })
    }

    /// Borrow the resulting cache entry.
    #[must_use]
    pub const fn entry(&self) -> &QuotientCacheEntry {
        match self {
            Self::Miss(e) | Self::Hit { entry: e, .. } => e,
        }
    }
}

/// Dual-lane 256-bit deterministic hasher built on `blind_ir::Hasher128`.
struct Hasher256 {
    lo: Hasher128,
    hi: Hasher128,
}

impl Hasher256 {
    fn new(tag: u8) -> Self {
        let mut lo = Hasher128::new();
        let mut hi = Hasher128::new();
        lo.write_bytes(b"blind-qcache-v1-lo");
        lo.write_u8(tag);
        hi.write_bytes(b"blind-qcache-v1-hi");
        hi.write_u8(tag ^ 0xA5);
        Self { lo, hi }
    }

    fn write_u8(&mut self, v: u8) {
        self.lo.write_u8(v);
        self.hi.write_u8(v);
    }

    fn write_u32(&mut self, v: u32) {
        self.lo.write_u32(v);
        self.hi.write_u32(v);
    }

    fn write_u64(&mut self, v: u64) {
        self.lo.write_u64(v);
        self.hi.write_u64(v);
    }

    fn write_bytes(&mut self, bytes: &[u8]) {
        self.lo.write_bytes(bytes);
        self.hi.write_bytes(bytes);
    }

    fn finish(self) -> [u8; 32] {
        let a = self.lo.finish().0;
        let b = self.hi.finish().0;
        let mut out = [0u8; 32];
        out[..16].copy_from_slice(&a);
        out[16..].copy_from_slice(&b);
        out
    }
}

fn hash_pruned_ops(tag: u8, width: usize, ops: &[CompactOp]) -> [u8; 32] {
    let mut h = Hasher256::new(tag);
    h.write_u64(width as u64);
    h.write_u64(ops.len() as u64);
    for op in ops {
        h.write_u8(op.nsrc);
        h.write_u8(op.nguard);
        h.write_u8(op.ntarget);
        for &s in op.src_slice() {
            h.write_u32(s);
        }
        for &g in op.guard_slice() {
            h.write_u32(g);
        }
        for &t in op.target_slice() {
            h.write_u32(t);
        }
    }
    h.finish()
}

/// Compute a deterministic 32-byte semantic quotient hash for a flat `CompactOp` program.
///
/// Two distinct PIDs that compile to the exact same `NatMatrix` (`PureD0`), `LeafMatrix` /
/// `EdgeDd` (`GuardFlowD0`), or dead-at-cut pruned `L0` instruction stream map to the exact
/// same `[u8; 32]` digest.
#[must_use]
pub fn compute_quotient_hash_from_ops(ops: &[CompactOp], width: usize) -> [u8; 32] {
    let pruned = prune_dead_at_cut(ops, width);
    if !pruned.iter().any(|o| o.is_delta() || o.nguard > 0) {
        let mat = NatMatrix::from_d0_ops(&pruned, width);
        let mut h = Hasher256::new(1);
        h.write_u64(width as u64);
        h.write_bytes(&mat.hash.0);
        return h.finish();
    }
    if !pruned.iter().any(CompactOp::is_delta) {
        if let Some(lm) = compile_leaf_matrix(&pruned, width, DEFAULT_LEAF_BUDGET) {
            let mut h = Hasher256::new(2);
            h.write_u64(width as u64);
            h.write_bytes(&lm.hash.0);
            return h.finish();
        }
        if let Some(ed) = compile_edge_dd(&pruned, width, None) {
            let mut h = Hasher256::new(3);
            h.write_u64(width as u64);
            h.write_bytes(&ed.hash.0);
            return h.finish();
        }
        return hash_pruned_ops(4, width, &pruned);
    }
    hash_pruned_ops(5, width, &pruned)
}

/// Compute a deterministic 32-byte semantic quotient hash for any `RegionIr` (flat or hierarchical).
#[must_use]
pub fn compute_quotient_hash(ir: &RegionIr) -> [u8; 32] {
    if let Some(ops) = ir.flat_ops() {
        return compute_quotient_hash_from_ops(ops, ir.width);
    }
    let mut h = Hasher256::new(6);
    h.write_u64(ir.width as u64);
    h.write_u64(ir.depth as u64);
    h.write_bytes(&quotient_key(ir).0);
    h.finish()
}

/// Semantic quotient cache keyed by `(quotient_hash: [u8; 32], stop_var: usize)`.
#[derive(Clone, Debug, Default)]
pub struct QuotientCache {
    entries: FxHashMap<([u8; 32], usize), QuotientCacheEntry>,
    strict_min_pid: FxHashMap<[u8; 16], u64>,
    hits: u64,
    misses: u64,
    dualities_detected: u64,
}

impl QuotientCache {
    /// Construct an empty semantic quotient cache.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Look up `(quotient_hash, stop_var)` without mutating statistics.
    #[must_use]
    pub fn lookup(&self, quotient_hash: [u8; 32], stop_var: usize) -> Option<&QuotientCacheEntry> {
        self.entries.get(&(quotient_hash, stop_var))
    }

    /// Record a `(quotient_hash, stop_var)` observation or return the existing cached entry.
    ///
    /// When a distinct `canonical_pid` collides with an already-cached `quotient_hash`, it is
    /// recorded in `entry.collided_pids` and counted as a cross-PID semantic duality.
    pub fn record_or_lookup(
        &mut self,
        quotient_hash: [u8; 32],
        stop_var: usize,
        canonical_pid: impl Into<String>,
        engine_class: impl Into<String>,
        never_proved: Option<bool>,
    ) -> QuotientLookupResult {
        let pid = canonical_pid.into();
        let key = (quotient_hash, stop_var);
        if let Some(entry) = self.entries.get_mut(&key) {
            self.hits += 1;
            entry.hit_count += 1;
            if entry.never_proved.is_none() && never_proved.is_some() {
                entry.never_proved = never_proved;
            }
            let mut new_duality = false;
            if !pid.is_empty() && pid != entry.canonical_pid && !entry.collided_pids.contains(&pid)
            {
                if entry.collided_pids.len() < MAX_COLLIDED_PIDS_PER_ENTRY {
                    entry.collided_pids.push(pid);
                }
                self.dualities_detected += 1;
                new_duality = true;
            }
            return QuotientLookupResult::Hit {
                entry: entry.clone(),
                new_duality,
            };
        }

        self.misses += 1;
        let entry = QuotientCacheEntry {
            canonical_pid: pid,
            engine_class: engine_class.into(),
            never_proved,
            hit_count: 0,
            collided_pids: Vec::new(),
        };
        if self.entries.len() < MAX_QUOTIENT_ENTRIES {
            self.entries.insert(key, entry.clone());
        }
        QuotientLookupResult::Miss(entry)
    }

    /// Current cache size, hit/miss counters, and cross-PID dualities detected.
    #[must_use]
    pub fn stats(&self) -> QuotientCacheStats {
        QuotientCacheStats {
            entries: self.entries.len(),
            hits: self.hits,
            misses: self.misses,
            dualities_detected: self.dualities_detected,
        }
    }

    /// Deterministically list all pairs of distinct PIDs sharing the exact same `quotient_hash`.
    #[must_use]
    pub fn dualities(&self) -> Vec<QuotientDuality> {
        let mut out = Vec::new();
        for (&(qhash, stop_var), entry) in &self.entries {
            for dual_pid in &entry.collided_pids {
                out.push(QuotientDuality {
                    quotient_hash: qhash,
                    stop_var,
                    canonical_pid: entry.canonical_pid.clone(),
                    dual_pid: dual_pid.clone(),
                    engine_class: entry.engine_class.clone(),
                });
            }
        }
        out.sort_by(|a, b| {
            a.canonical_pid
                .cmp(&b.canonical_pid)
                .then_with(|| a.dual_pid.cmp(&b.dual_pid))
                .then_with(|| a.stop_var.cmp(&b.stop_var))
        });
        out
    }

    /// Record an exact Level-1 `strict_hash -> min_pid` class in RAM (never modifies disk schema).
    /// Returns `(min_pid, collided)` where `collided` is true iff the class was already present.
    pub fn record_strict_class(&mut self, strict_hash: [u8; 16], pid: u64) -> (u64, bool) {
        if let Some(min_pid) = self.strict_min_pid.get_mut(&strict_hash) {
            if pid < *min_pid {
                *min_pid = pid;
            }
            (*min_pid, true)
        } else {
            if self.strict_min_pid.len() < MAX_STRICT_CLASSES {
                self.strict_min_pid.insert(strict_hash, pid);
            }
            (pid, false)
        }
    }

    /// Look up the minimum PID observed for an exact Level-1 `strict_hash`.
    #[must_use]
    pub fn lookup_strict_min_pid(&self, strict_hash: [u8; 16]) -> Option<u64> {
        self.strict_min_pid.get(&strict_hash).copied()
    }

    /// Number of distinct exact Level-1 `strict_hash` classes tracked in RAM.
    #[must_use]
    pub fn strict_class_count(&self) -> usize {
        self.strict_min_pid.len()
    }

    /// Clear all cached entries and reset counters.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.strict_min_pid.clear();
        self.hits = 0;
        self.misses = 0;
        self.dualities_detected = 0;
    }
}
