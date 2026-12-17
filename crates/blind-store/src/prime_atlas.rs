//! Wave 58 / Wave 64A: "Tabla Periodica de Primos" — `PrimeAtlas` v2 exact irreducible L0 prime
//! index with Forest of the Past taxonomy and compact deterministic binary snapshot (`BLNDPRAT` v2).
//!
//! Indexes ONLY genuinely irreducible flat L0 primes (`prime_factorize_l0(...).is_irreducible_prime`)
//! along with their exact structural hashes, `ZeroTestCapable` classification, engine class,
//! Forest of the Past taxonomy (`is_conservative`, `goe_permille`, `finite_basin_depth`),
//! and 4 canonical deterministic I/O probe fingerprints (2 non-zero + 2 zero-containing probes).
//!
//! Completely independent of SQLite `SCHEMA_VERSION = 5` and `BLNDSUCC` v1.

use std::collections::BTreeMap;

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::census::classify_region_engine;
use blind_core::l0::{classify_ops_monotonicity, decode_l0_u64_to_compact, MonotonicityClass};
use blind_core::literal::{exec_op_nat, try_step_ops_u64};
use blind_ir::past::{box_goe_permille, compute_backward_basin, is_conservative_ops};
use blind_ir::{irreducible_prime_hash_l0, lower_tree, region_from_flat_ops, CompactOp};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::StoreError;

pub const PRIME_ATLAS_MAGIC: &[u8; 8] = b"BLNDPRAT";
pub const PRIME_ATLAS_VERSION: u32 = 2;
const HEADER_LEN: usize = 40;
const STACK_OPS_CAP: usize = 32;
const FNV1A_64_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01b3;

const SMALL_PRIMES: [u64; 32] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131,
];

/// Exact metadata, Past-Forest taxonomy, and 4-probe behavioral fingerprint for one irreducible TIPL prime PID.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrimeAtlasEntry {
    pub pid: u128,
    pub width: u16,
    pub ops_count: u16,
    pub strict_hash: u64,
    pub behavioral_hash: u64,
    pub is_zero_test_capable: bool,
    pub is_conservative: bool,
    pub goe_permille: u32,
    pub finite_basin_depth: Option<u16>,
    pub engine_class: String,
    pub io_probes: Vec<Vec<u64>>,
}

impl PrimeAtlasEntry {
    /// Decimal string representation of this prime PID.
    #[must_use]
    pub fn pid_decimal(&self) -> String {
        self.pid.to_string()
    }
}

/// Summary statistics for a [`PrimeAtlas`] snapshot (strictly zero-float).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrimeAtlasStats {
    pub entry_count: usize,
    pub scanned_pids: u64,
    pub zero_test_capable_count: usize,
    pub monotone_count: usize,
    pub conservative_count: usize,
    pub dissipative_count: usize,
    pub mean_goe_permille: u32,
    pub saturated_basin_count: usize,
    pub distinct_strict_hashes: usize,
    pub distinct_behavioral_hashes: usize,
    pub max_width: u16,
    pub max_ops_count: u16,
    pub engine_class_counts: Vec<(String, usize)>,
}

/// Compact indexed atlas of irreducible flat L0 prime PIDs ("Tabla Periodica de Primos").
#[derive(Debug, Clone)]
pub struct PrimeAtlas {
    limits_kind: String,
    scanned_pids: u64,
    entries: Vec<PrimeAtlasEntry>,
    by_pid: FxHashMap<u128, usize>,
    by_probe_hash: FxHashMap<u64, usize>,
    next_probe: Vec<usize>,
    by_width: FxHashMap<u16, Vec<usize>>,
}

impl PartialEq for PrimeAtlas {
    fn eq(&self, other: &Self) -> bool {
        self.limits_kind == other.limits_kind
            && self.scanned_pids == other.scanned_pids
            && self.entries == other.entries
    }
}

impl Eq for PrimeAtlas {}

/// Normalize `limits_kind` string into canonical label and `Limits`.
#[must_use]
pub(crate) fn parse_limits_kind(limits_kind: &str) -> (&'static str, Limits) {
    match limits_kind.trim().to_ascii_lowercase().as_str() {
        "d0" => ("d0", Limits::d0()),
        "l1h1_d0" | "l1h1d0" | "l1_d0" => ("l1h1_d0", Limits::l1h1_d0()),
        "canonical" | "full" | "default" | "unlimited" => ("canonical", Limits::default()),
        _ => ("l0", Limits::l0()),
    }
}

fn limits_kind_to_tag(kind: &str) -> u32 {
    match kind {
        "d0" => 1,
        "canonical" => 2,
        "l1h1_d0" => 3,
        _ => 0,
    }
}

fn limits_tag_to_kind(tag: u32) -> Result<&'static str, StoreError> {
    match tag {
        0 => Ok("l0"),
        1 => Ok("d0"),
        2 => Ok("canonical"),
        3 => Ok("l1h1_d0"),
        other => Err(StoreError::Decode(format!(
            "unknown BLNDPRAT limits tag {other}"
        ))),
    }
}

#[inline]
fn fnv1a_64_bytes(mut h: u64, data: &[u8]) -> u64 {
    for &b in data {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV1A_64_PRIME);
    }
    h
}

#[inline]
fn fnv1a_64_u64(h: u64, v: u64) -> u64 {
    fnv1a_64_bytes(h, &v.to_le_bytes())
}

/// Deterministically fold a 128-bit `strict_hash` into `u64` preserving all 128 bits.
#[inline]
#[must_use]
pub(crate) fn fold_hash128_to_u64(h128: [u8; 16]) -> u64 {
    let hi = u64::from_be_bytes(h128[0..8].try_into().unwrap());
    let lo = u64::from_be_bytes(h128[8..16].try_into().unwrap());
    let mixed = fnv1a_64_u64(fnv1a_64_u64(FNV1A_64_OFFSET, hi), lo);
    hi ^ lo.rotate_left(29) ^ mixed
}

/// Deterministic 64-bit hash over exact `io_probes` outputs (for O(1) lookup and behavioral fingerprint).
#[must_use]
pub fn hash_io_probes(io_probes: &[Vec<u64>]) -> u64 {
    let mut h = fnv1a_64_bytes(FNV1A_64_OFFSET, b"BLNDPRAT-IO-V1");
    h = fnv1a_64_u64(h, io_probes.len() as u64);
    for vec in io_probes {
        h = fnv1a_64_u64(h, vec.len() as u64);
        for &v in vec {
            h = fnv1a_64_u64(h, v);
        }
    }
    h
}

/// Construct the 4 canonical deterministic probe vectors for `width`:
/// - Probe 0: strictly increasing non-zero primes (`[2, 3, 5, 7, ...]`)
/// - Probe 1: strictly decreasing non-zero values (`[width+1, width, ..., 2]`)
/// - Probe 2: zero-containing even-zero mask (`[0, 3, 0, 5, ...]`)
/// - Probe 3: zero-containing odd-zero mask (`[2, 0, 4, 0, ...]`)
///
/// Including both non-zero and zero-containing probes ensures `ZeroTestCapable` / guarded
/// transitions are explicitly fingerprinted.
#[must_use]
pub fn prime_atlas_probes(width: usize) -> [Vec<u64>; 4] {
    let p0: Vec<u64> = (0..width)
        .map(|i| {
            SMALL_PRIMES
                .get(i)
                .copied()
                .unwrap_or_else(|| 137 + 2 * ((i - SMALL_PRIMES.len()) as u64))
        })
        .collect();
    let p1: Vec<u64> = (0..width).map(|i| (width - i + 1) as u64).collect();
    let p2: Vec<u64> = (0..width)
        .map(|i| if i % 2 == 0 { 0 } else { (i as u64) + 2 })
        .collect();
    let p3: Vec<u64> = (0..width)
        .map(|i| if i % 2 == 0 { (i as u64) + 2 } else { 0 })
        .collect();
    [p0, p1, p2, p3]
}

/// Execute 1 pass of flat L0 `ops` on `input` into `out` with zero heap allocations
/// on the `u64` fast path (falling back to `Nat` only on `u64` overflow).
#[inline]
pub(crate) fn step_ops_exact_u64_into(
    ops: &[CompactOp],
    input: &[u64],
    out: &mut SmallVec<[u64; 8]>,
) -> bool {
    out.clear();
    out.extend_from_slice(input);
    if try_step_ops_u64(ops, out.as_mut_slice()) {
        return true;
    }
    let mut nat_state: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    for op in ops {
        exec_op_nat(op, &mut nat_state);
    }
    out.clear();
    for v in nat_state {
        let Some(u) = v.to_u64() else {
            return false;
        };
        out.push(u);
    }
    true
}

/// Execute 1 pass of flat L0 `ops` on `input` exactly (with `Nat` overflow fallback).
#[must_use]
pub(crate) fn step_ops_exact_u64(ops: &[CompactOp], input: &[u64]) -> Option<Vec<u64>> {
    let mut state = input.to_vec();
    if try_step_ops_u64(ops, &mut state) {
        return Some(state);
    }
    let mut nat_state: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    for op in ops {
        exec_op_nat(op, &mut nat_state);
    }
    nat_state.into_iter().map(|v| v.to_u64()).collect()
}

/// Compute the 4 canonical 1-step probe outputs for a flat L0 program of width `width`.
#[must_use]
pub fn eval_prime_atlas_probes(ops: &[CompactOp], width: usize) -> Option<Vec<Vec<u64>>> {
    let probes = prime_atlas_probes(width);
    let mut out = Vec::with_capacity(4);
    for p in &probes {
        out.push(step_ops_exact_u64(ops, p)?);
    }
    Some(out)
}

pub(crate) struct FlatDecoder {
    stack_buf: [CompactOp; STACK_OPS_CAP],
    fallback_buf: Vec<CompactOp>,
}

impl FlatDecoder {
    pub(crate) fn new() -> Self {
        Self {
            stack_buf: [CompactOp {
                sources: [0; 2],
                guards: [0; 2],
                targets: [0; 2],
                nsrc: 0,
                nguard: 0,
                ntarget: 0,
            }; STACK_OPS_CAP],
            fallback_buf: Vec::new(),
        }
    }

    pub(crate) fn decode(
        &mut self,
        pid: u128,
        is_l0: bool,
        limits: &Limits,
    ) -> Option<(&[CompactOp], usize)> {
        if pid == 0 {
            return None;
        }
        if is_l0 {
            if let Ok(pid_u64) = u64::try_from(pid) {
                if let Some((len, width)) = decode_l0_u64_to_compact(pid_u64, &mut self.stack_buf) {
                    return Some((&self.stack_buf[..len], width));
                }
            }
        }
        let nodes = decode(&Nat::from_u128(pid), limits, None).ok()?;
        let ir = lower_tree(&nodes).ok()?;
        let ops = ir.flat_ops()?;
        self.fallback_buf.clear();
        self.fallback_buf.extend_from_slice(ops);
        Some((self.fallback_buf.as_slice(), ir.width))
    }
}

fn scan_chunk(
    start: u128,
    count: u64,
    is_l0: bool,
    limits: Limits,
    include_taxonomy: bool,
) -> Vec<PrimeAtlasEntry> {
    let mut decoder = FlatDecoder::new();
    let mut out = Vec::new();

    for off in 0..count {
        let Some(pid) = start.checked_add(u128::from(off)) else {
            break;
        };
        if pid == 0 {
            continue;
        }
        let Some((ops, width)) = decoder.decode(pid, is_l0, &limits) else {
            continue;
        };
        let len = ops.len();
        if width == 0 || width > usize::from(u16::MAX) || len > usize::from(u16::MAX) {
            continue;
        }

        let Some(strict_hash_128) = irreducible_prime_hash_l0(ops, width) else {
            continue;
        };

        let Some(io_probes) = eval_prime_atlas_probes(ops, width) else {
            continue;
        };
        let behavioral_hash = hash_io_probes(&io_probes);
        let strict_hash = fold_hash128_to_u64(strict_hash_128);
        let is_zero_test_capable =
            classify_ops_monotonicity(ops, width) == MonotonicityClass::ZeroTestCapable;
        let (goe_permille, is_conservative, finite_basin_depth, engine_class) = if include_taxonomy
        {
            let (goe, cons) = box_goe_permille(ops, width, 3);
            let basin = compute_backward_basin(ops, width, 0, 4, 16);
            let depth = basin
                .saturated
                .then(|| u16::try_from(basin.layers).unwrap_or(u16::MAX));
            let ir = region_from_flat_ops(ops.to_vec(), width);
            let cls = classify_region_engine(&ir).label();
            (goe, cons, depth, cls)
        } else {
            (0, is_conservative_ops(ops), None, "InverseLite".to_string())
        };

        out.push(PrimeAtlasEntry {
            pid,
            width: width as u16,
            ops_count: len as u16,
            strict_hash,
            behavioral_hash,
            is_zero_test_capable,
            is_conservative,
            goe_permille,
            finite_basin_depth,
            engine_class,
            io_probes,
        });
    }
    out
}

/// Size of the intersection of the requested interval with positive u128 PIDs.
fn representable_count(p0: u128, count: u64) -> u64 {
    if p0 == 0 {
        return count.saturating_sub(1);
    }
    u128::from(count).min(u128::MAX - p0 + 1) as u64
}

impl PrimeAtlas {
    fn indexed(
        kind: &str,
        scanned_pids: u64,
        entries: Vec<PrimeAtlasEntry>,
        from_scan: bool,
    ) -> Self {
        let mut by_pid = FxHashMap::with_capacity_and_hasher(entries.len(), Default::default());
        let mut by_probe_hash =
            FxHashMap::with_capacity_and_hasher(entries.len(), Default::default());
        let mut next_probe = vec![usize::MAX; entries.len()];
        let mut by_width: FxHashMap<u16, Vec<usize>> = FxHashMap::default();
        for (idx, e) in entries.iter().enumerate() {
            by_pid.insert(e.pid, idx);
            by_width.entry(e.width).or_default().push(idx);
        }
        // Reverse insertion preserves ascending PID lookup order with one head per hash.
        for (idx, e) in entries.iter().enumerate().rev() {
            let hash = if from_scan {
                e.behavioral_hash
            } else {
                hash_io_probes(&e.io_probes)
            };
            if let Some(next) = by_probe_hash.insert(hash, idx) {
                next_probe[idx] = next;
            }
        }
        Self {
            limits_kind: kind.to_owned(),
            scanned_pids,
            entries,
            by_pid,
            by_probe_hash,
            next_probe,
            by_width,
        }
    }

    /// Validate an exact range for callers that cannot accept partial scans.
    pub fn validate_range(p0: u128, count: u64) -> Result<(), &'static str> {
        if p0 == 0 {
            return Err("p0 must be >= 1");
        }
        if representable_count(p0, count) != count {
            return Err("last PID in PrimeAtlas range exceeds u128");
        }
        Ok(())
    }

    fn build_range_inner(p0: u128, count: u64, limits_kind: &str, include_taxonomy: bool) -> Self {
        let count = representable_count(p0, count);
        let p0 = p0.max(1);
        let (canonical_kind, limits) = parse_limits_kind(limits_kind);
        let is_l0 = canonical_kind == "l0";
        if count == 0 {
            return Self::indexed(canonical_kind, 0, Vec::new(), true);
        }

        #[cfg(not(target_arch = "wasm32"))]
        let entries = {
            let n_threads = if count >= 4_096 {
                std::thread::available_parallelism()
                    .map(usize::from)
                    .unwrap_or(1)
                    .clamp(1, 16)
            } else {
                1
            };
            if n_threads <= 1 {
                scan_chunk(p0, count, is_l0, limits, include_taxonomy)
            } else {
                let chunk_size = count.div_ceil(n_threads as u64);
                let mut merged = Vec::new();
                std::thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(n_threads);
                    for ti in 0..n_threads {
                        let off = (ti as u64).saturating_mul(chunk_size);
                        if off >= count {
                            break;
                        }
                        let Some(c_start) = p0.checked_add(u128::from(off)) else {
                            break;
                        };
                        let c_len = (count - off).min(chunk_size);
                        handles.push(scope.spawn(move || {
                            scan_chunk(c_start, c_len, is_l0, limits, include_taxonomy)
                        }));
                    }
                    for h in handles {
                        merged.extend(h.join().expect("PrimeAtlas worker panicked"));
                    }
                });
                merged
            }
        };

        #[cfg(target_arch = "wasm32")]
        let entries = scan_chunk(p0, count, is_l0, limits, include_taxonomy);

        // Workers are joined in ascending range order.
        Self::indexed(canonical_kind, count, entries, true)
    }

    /// Scan `[p0, p0 + count)` under `limits_kind` (`"l0"`, `"d0"`, or `"canonical"`)
    /// and index ONLY genuinely irreducible flat L0 primes.
    #[must_use]
    pub fn build_range(p0: u128, count: u64, limits_kind: &str) -> Self {
        Self::build_range_inner(p0, count, limits_kind, true)
    }

    /// Scan `[p0, p0 + count)` under `limits_kind` (`"l0"`, `"d0"`, or `"canonical"`)
    /// for compositional inverse synthesis, skipping expensive Forest-of-the-Past taxonomy
    /// (`box_goe_permille`, `compute_backward_basin`, `classify_region_engine`).
    #[must_use]
    pub fn build_range_for_inverse(p0: u128, count: u64, limits_kind: &str) -> Self {
        Self::build_range_inner(p0, count, limits_kind, false)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[must_use]
    pub fn limits_kind(&self) -> &str {
        &self.limits_kind
    }

    #[must_use]
    pub const fn scanned_pids(&self) -> u64 {
        self.scanned_pids
    }

    #[must_use]
    pub fn entries(&self) -> &[PrimeAtlasEntry] {
        &self.entries
    }

    /// Look up an irreducible prime entry by exact PID.
    #[must_use]
    pub fn get_by_pid(&self, pid: u128) -> Option<&PrimeAtlasEntry> {
        self.by_pid.get(&pid).map(|&idx| &self.entries[idx])
    }

    /// Look up all prime entries whose 4 canonical probe outputs match `io_probes` exactly.
    #[must_use]
    pub fn find_by_probes(&self, io_probes: &[Vec<u64>]) -> Vec<&PrimeAtlasEntry> {
        let h = hash_io_probes(io_probes);
        let mut matches = Vec::new();
        if let Some(&head) = self.by_probe_hash.get(&h) {
            let mut idx = head;
            while let Some(entry) = self.entries.get(idx) {
                if entry.io_probes.as_slice() == io_probes {
                    matches.push(entry);
                }
                idx = self.next_probe[idx];
            }
        }
        matches
    }

    /// Return all indexed prime entries with exact `width`, in ascending PID order.
    #[must_use]
    pub fn entries_for_width(&self, width: u16) -> Vec<&PrimeAtlasEntry> {
        self.by_width
            .get(&width)
            .map(|indices| indices.iter().map(|&idx| &self.entries[idx]).collect())
            .unwrap_or_default()
    }

    /// Compute exact zero-float summary statistics over this atlas.
    #[must_use]
    pub fn stats(&self) -> PrimeAtlasStats {
        let mut ztc = 0usize;
        let mut conservative_count = 0usize;
        let mut saturated_basin_count = 0usize;
        let mut goe_sum = 0u64;
        let mut strict_set = FxHashSet::default();
        let mut beh_set = FxHashSet::default();
        let mut max_width = 0u16;
        let mut max_ops = 0u16;
        let mut class_map: BTreeMap<String, usize> = BTreeMap::new();

        for e in &self.entries {
            if e.is_zero_test_capable {
                ztc += 1;
            }
            if e.is_conservative {
                conservative_count += 1;
            }
            if e.finite_basin_depth.is_some() {
                saturated_basin_count += 1;
            }
            goe_sum = goe_sum.saturating_add(u64::from(e.goe_permille));
            strict_set.insert(e.strict_hash);
            beh_set.insert(e.behavioral_hash);
            max_width = max_width.max(e.width);
            max_ops = max_ops.max(e.ops_count);
            *class_map.entry(e.engine_class.clone()).or_insert(0) += 1;
        }
        let mean_goe_permille = if self.entries.is_empty() {
            0
        } else {
            (goe_sum / (self.entries.len() as u64)) as u32
        };
        let mut engine_class_counts: Vec<(String, usize)> = class_map.into_iter().collect();
        engine_class_counts.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

        PrimeAtlasStats {
            entry_count: self.entries.len(),
            scanned_pids: self.scanned_pids,
            zero_test_capable_count: ztc,
            monotone_count: self.entries.len().saturating_sub(ztc),
            conservative_count,
            dissipative_count: self.entries.len().saturating_sub(conservative_count),
            mean_goe_permille,
            saturated_basin_count,
            distinct_strict_hashes: strict_set.len(),
            distinct_behavioral_hashes: beh_set.len(),
            max_width,
            max_ops_count: max_ops,
            engine_class_counts,
        }
    }

    /// Serialize to compact deterministic `BLNDPRAT` v2 binary format with 64-bit integrity checksum.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut body = Vec::with_capacity(self.entries.len().saturating_mul(104));
        for e in &self.entries {
            body.extend_from_slice(&e.pid.to_le_bytes());
            body.extend_from_slice(&e.width.to_le_bytes());
            body.extend_from_slice(&e.ops_count.to_le_bytes());
            body.extend_from_slice(&e.strict_hash.to_le_bytes());
            body.extend_from_slice(&e.behavioral_hash.to_le_bytes());
            body.push(u8::from(e.is_zero_test_capable));
            body.push(u8::from(e.is_conservative));
            body.extend_from_slice(&e.goe_permille.to_le_bytes());
            match e.finite_basin_depth {
                None => body.push(0),
                Some(d) => {
                    body.push(1);
                    body.extend_from_slice(&d.to_le_bytes());
                }
            }

            let cls_bytes = e.engine_class.as_bytes();
            let cls_len = u16::try_from(cls_bytes.len()).unwrap_or(u16::MAX);
            body.extend_from_slice(&cls_len.to_le_bytes());
            body.extend_from_slice(&cls_bytes[..usize::from(cls_len)]);

            let outer_len = u16::try_from(e.io_probes.len()).unwrap_or(u16::MAX);
            body.extend_from_slice(&outer_len.to_le_bytes());
            for probe in e.io_probes.iter().take(usize::from(outer_len)) {
                let inner_len = u16::try_from(probe.len()).unwrap_or(u16::MAX);
                body.extend_from_slice(&inner_len.to_le_bytes());
                for &v in probe.iter().take(usize::from(inner_len)) {
                    body.extend_from_slice(&v.to_le_bytes());
                }
            }
        }

        let mut out = Vec::with_capacity(HEADER_LEN + body.len());
        out.extend_from_slice(PRIME_ATLAS_MAGIC);
        out.extend_from_slice(&PRIME_ATLAS_VERSION.to_le_bytes());
        out.extend_from_slice(&limits_kind_to_tag(&self.limits_kind).to_le_bytes());
        out.extend_from_slice(&(self.entries.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.scanned_pids.to_le_bytes());
        let checksum = compute_checksum(&out[..32], &body);
        out.extend_from_slice(&checksum.to_le_bytes());
        out.extend_from_slice(&body);
        out
    }

    /// Deserialize and strictly verify a `BLNDPRAT` v2 binary snapshot.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, StoreError> {
        if bytes.len() < HEADER_LEN {
            return Err(StoreError::Decode(format!(
                "BLNDPRAT truncated header: {} bytes < {HEADER_LEN}",
                bytes.len()
            )));
        }
        if &bytes[0..8] != PRIME_ATLAS_MAGIC {
            return Err(StoreError::Decode("invalid BLNDPRAT magic header".into()));
        }
        let version = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
        if version != PRIME_ATLAS_VERSION {
            return Err(StoreError::Decode(format!(
                "unsupported BLNDPRAT version {version}, expected {PRIME_ATLAS_VERSION}"
            )));
        }
        let limits_tag = u32::from_le_bytes(bytes[12..16].try_into().unwrap());
        let limits_kind = limits_tag_to_kind(limits_tag)?;
        let entry_count_u64 = u64::from_le_bytes(bytes[16..24].try_into().unwrap());
        let scanned_pids = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
        let expected_checksum = u64::from_le_bytes(bytes[32..40].try_into().unwrap());
        let body = &bytes[HEADER_LEN..];
        let actual_checksum = compute_checksum(&bytes[0..32], body);
        if actual_checksum != expected_checksum {
            return Err(StoreError::Decode(format!(
                "BLNDPRAT checksum mismatch: expected {expected_checksum:#018x}, got {actual_checksum:#018x}"
            )));
        }

        let entry_count = usize::try_from(entry_count_u64)
            .map_err(|_| StoreError::Decode("BLNDPRAT entry_count overflow".into()))?;
        let mut cursor = SliceCursor::new(body);
        let mut entries = Vec::with_capacity(entry_count.min(1_048_576));
        let mut prev_pid: Option<u128> = None;

        for _ in 0..entry_count {
            let pid = cursor.read_u128()?;
            if let Some(prev) = prev_pid {
                if pid <= prev {
                    return Err(StoreError::Decode(
                        "BLNDPRAT entries must be strictly sorted by PID".into(),
                    ));
                }
            }
            prev_pid = Some(pid);

            let width = cursor.read_u16()?;
            let ops_count = cursor.read_u16()?;
            let strict_hash = cursor.read_u64()?;
            let behavioral_hash = cursor.read_u64()?;
            let is_zero_test_capable = cursor.read_bool()?;
            let is_conservative = cursor.read_bool()?;
            let goe_permille = cursor.read_u32()?;
            if goe_permille > 1_000 {
                return Err(StoreError::Decode(format!(
                    "invalid BLNDPRAT goe_permille {goe_permille} > 1000"
                )));
            }
            let finite_basin_depth = match cursor.read_u8()? {
                0 => None,
                1 => Some(cursor.read_u16()?),
                other => {
                    return Err(StoreError::Decode(format!(
                        "invalid BLNDPRAT option tag {other}"
                    )))
                }
            };
            let cls_len = usize::from(cursor.read_u16()?);
            let cls_slice = cursor.read_bytes(cls_len)?;
            let engine_class = std::str::from_utf8(cls_slice)
                .map_err(|e| StoreError::Decode(format!("invalid BLNDPRAT UTF-8: {e}")))?
                .to_string();

            let outer_len = usize::from(cursor.read_u16()?);
            let mut io_probes = Vec::with_capacity(outer_len);
            for _ in 0..outer_len {
                let inner_len = usize::from(cursor.read_u16()?);
                let mut vec = Vec::with_capacity(inner_len);
                for _ in 0..inner_len {
                    vec.push(cursor.read_u64()?);
                }
                io_probes.push(vec);
            }

            entries.push(PrimeAtlasEntry {
                pid,
                width,
                ops_count,
                strict_hash,
                behavioral_hash,
                is_zero_test_capable,
                is_conservative,
                goe_permille,
                finite_basin_depth,
                engine_class,
                io_probes,
            });
        }

        if cursor.remaining() != 0 {
            return Err(StoreError::Decode(format!(
                "BLNDPRAT trailing bytes: {}",
                cursor.remaining()
            )));
        }

        Ok(Self::indexed(limits_kind, scanned_pids, entries, false))
    }
}

fn compute_checksum(hdr_prefix: &[u8], body: &[u8]) -> u64 {
    let mut h = fnv1a_64_bytes(FNV1A_64_OFFSET, b"BLNDPRAT-CRC-V2");
    h = fnv1a_64_bytes(h, hdr_prefix);
    h = fnv1a_64_bytes(h, body);
    h ^ (h >> 33)
}

struct SliceCursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> SliceCursor<'a> {
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    const fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], StoreError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| StoreError::Decode("BLNDPRAT cursor overflow".into()))?;
        if end > self.buf.len() {
            return Err(StoreError::Decode("BLNDPRAT unexpected EOF".into()));
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, StoreError> {
        Ok(self.read_bytes(1)?[0])
    }

    fn read_bool(&mut self) -> Result<bool, StoreError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(StoreError::Decode(format!(
                "invalid BLNDPRAT bool byte {other}"
            ))),
        }
    }

    fn read_u16(&mut self) -> Result<u16, StoreError> {
        Ok(u16::from_le_bytes(self.read_bytes(2)?.try_into().unwrap()))
    }

    fn read_u32(&mut self) -> Result<u32, StoreError> {
        Ok(u32::from_le_bytes(self.read_bytes(4)?.try_into().unwrap()))
    }

    fn read_u64(&mut self) -> Result<u64, StoreError> {
        Ok(u64::from_le_bytes(self.read_bytes(8)?.try_into().unwrap()))
    }

    fn read_u128(&mut self) -> Result<u128, StoreError> {
        Ok(u128::from_le_bytes(
            self.read_bytes(16)?.try_into().unwrap(),
        ))
    }
}
