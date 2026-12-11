//! Exact 128-bit behavioral fingerprinting (`FNV-1a`) and `BLNDSUCC` v1 snapshot builder.
//!
//! Shared bit-for-bit contract with `blind_tipl.chemistry`: 6 canonical probes (`p=0..6`),
//! evaluated at `t=1, 2` (`stop_var=None`), framed as
//! `"B1|w={w}|"` + `"p={p}|t={t}|{v0},...,{v_{w-1}};"`, hashed with standard 128-bit FNV-1a
//! over UTF-8 bytes and serialized big-endian (`[u8; 16]`, 32 lowercase hex chars).

use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::census::{classify_region_engine, EngineClass};
use blind_core::{Pool, PoolConfig};
use blind_ir::RegionIr;
use rustc_hash::FxHashMap;

use crate::seq_search::{DyadicWeight, SequenceAtlas};
use crate::succinct_store::{SuccinctCluster, SuccinctQuotientBuilder};
use crate::StoreError;
pub const FNV1A_128_OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
pub const FNV1A_128_PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
pub const PROBE5_PRIMES: [u64; 8] = [2, 5, 3, 7, 11, 13, 17, 19];

#[inline]
#[must_use]
pub fn fnv1a_128_update(mut h: u128, bytes: &[u8]) -> u128 {
    for &b in bytes {
        h ^= u128::from(b);
        h = h.wrapping_mul(FNV1A_128_PRIME);
    }
    h
}

/// Construct the 6 canonical behavioral input probes for width `w`.
#[must_use]
pub fn canonical_probes(width: usize) -> [Vec<Nat>; 6] {
    let mut p0 = vec![Nat::ZERO; width];
    if width > 0 {
        p0[0] = Nat::ONE;
    }
    let p1 = match width {
        0 => Vec::new(),
        1 => vec![Nat::from_u64(2)],
        _ => {
            let mut v = vec![Nat::ZERO; width];
            v[1] = Nat::ONE;
            v
        }
    };
    let p2 = (1..=width).map(|i| Nat::from_u64(i as u64)).collect();
    let p3 = (0..width)
        .map(|i| Nat::from_u64((width - i) as u64))
        .collect();
    let mut p4 = vec![Nat::from_u64(2); width];
    if width > 0 {
        p4[0] = Nat::from_u64(3);
    }
    let p5 = (0..width)
        .map(|i| Nat::from_u64(PROBE5_PRIMES[i % PROBE5_PRIMES.len()]))
        .collect();
    [p0, p1, p2, p3, p4, p5]
}

/// Parse a 32-character hexadecimal 128-bit hash string into `[u8; 16]`.
pub fn parse_hash16_hex(hex: &str) -> Result<[u8; 16], StoreError> {
    let s = hex.trim();
    if s.len() != 32 {
        return Err(StoreError::Decode(format!(
            "expected 32 hex chars, got {}",
            s.len()
        )));
    }
    let mut out = [0u8; 16];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| {
            StoreError::Decode(format!("invalid hex byte at offset {}: {e}", 2 * i))
        })?;
    }
    Ok(out)
}

#[must_use]
pub const fn engine_class_to_tag(ec: EngineClass) -> u8 {
    match ec {
        EngineClass::TrivialNoOp => 1,
        EngineClass::PureD0Unguarded => 2,
        EngineClass::GuardFlowD0 => 3,
        EngineClass::NonrenewableL0 => 4,
        EngineClass::FiniteSupplyL0 => 5,
        EngineClass::ResourceLoopDeltaClosed => 6,
        EngineClass::ResourceLoopAutonomousD0 => 7,
        EngineClass::ResourceLoopMixed => 8,
        EngineClass::SynchronizedPairL0 => 9,
        EngineClass::PostPass1PrefixL0 => 10,
        EngineClass::GradedKerFaceL0 => 11,
        EngineClass::OuterD0QuotientL0 => 12,
        EngineClass::ConeClosedL0 => 13,
        EngineClass::ParametricClosedL0 => 14,
        EngineClass::GeneralL0 => 15,
        EngineClass::Hierarchical(_) => 16,
    }
}

const ENGINE_TAG_NAMES: [&str; 17] = [
    "Unknown",
    "TrivialNoOp",
    "PureD0Unguarded",
    "GuardFlowD0",
    "NonrenewableL0",
    "FiniteSupplyL0",
    "ResourceLoopDeltaClosed",
    "ResourceLoopAutonomousD0",
    "ResourceLoopMixed",
    "SynchronizedPairL0",
    "PostPass1PrefixL0",
    "GradedKerFaceL0",
    "OuterD0QuotientL0",
    "ConeClosedL0",
    "ParametricClosedL0",
    "GeneralL0",
    "Hierarchical",
];

#[must_use]
pub const fn engine_tag_name(tag: u8) -> &'static str {
    let idx = tag as usize;
    if idx < ENGINE_TAG_NAMES.len() {
        ENGINE_TAG_NAMES[idx]
    } else {
        "Unknown"
    }
}

/// Compute the exact 128-bit behavioral hash of an analyzed `RegionIr` using `pool`.
pub fn behavioral_hash_ir(pool: &mut Pool, ir: &Arc<RegionIr>) -> Result<[u8; 16], StoreError> {
    let width = ir.width;
    let probes = canonical_probes(width);
    let one = Nat::ONE;
    let mut h = FNV1A_128_OFFSET;
    let mut frame = String::with_capacity(128);
    let _ = write!(frame, "B1|w={width}|");
    h = fnv1a_128_update(h, frame.as_bytes());

    for (p, probe) in probes.iter().enumerate() {
        let r1 = pool
            .evaluate(ir, probe, &one, None)
            .map_err(|e| StoreError::Decode(format!("behavioral eval p={p} t=1 failed: {e}")))?;
        let r2 = pool
            .evaluate(ir, &r1.values, &one, None)
            .map_err(|e| StoreError::Decode(format!("behavioral eval p={p} t=2 failed: {e}")))?;
        for (t, vals) in [(1usize, &r1.values), (2usize, &r2.values)] {
            frame.clear();
            let _ = write!(frame, "p={p}|t={t}|");
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    frame.push(',');
                }
                frame.push_str(&v.to_decimal_string());
            }
            frame.push(';');
            h = fnv1a_128_update(h, frame.as_bytes());
        }
    }
    Ok(h.to_be_bytes())
}

/// Compute the exact 128-bit behavioral hash of `pid` under `limits` using an existing `Pool`.
pub fn behavioral_hash_with_pool(
    pool: &mut Pool,
    pid: &Nat,
    limits: &Limits,
) -> Result<[u8; 16], StoreError> {
    if pid.is_zero() {
        return Err(StoreError::Decode("pid must be >= 1".into()));
    }
    let ir = pool
        .analyze(pid, limits, None)
        .map_err(|e| StoreError::Decode(format!("analyze failed: {e}")))?;
    behavioral_hash_ir(pool, &ir)
}

/// Compute the exact 128-bit behavioral hash of `pid` under `limits` with a fresh generous `Pool`.
pub fn behavioral_hash_program(pid: &Nat, limits: &Limits) -> Result<[u8; 16], StoreError> {
    let mut pool = Pool::new(PoolConfig::default());
    behavioral_hash_with_pool(&mut pool, pid, limits)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SuccinctIndexMode {
    Behavioral,
    Quotient,
}

impl SuccinctIndexMode {
    pub fn parse(mode: &str) -> Result<Self, StoreError> {
        match mode.trim().to_ascii_lowercase().as_str() {
            "behavioral" => Ok(Self::Behavioral),
            "quotient" => Ok(Self::Quotient),
            other => Err(StoreError::Decode(format!(
                "invalid succinct store mode {other:?}; expected 'behavioral' or 'quotient'"
            ))),
        }
    }

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Behavioral => "behavioral",
            Self::Quotient => "quotient",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuccinctBuildStats {
    pub indexed_pids: u64,
    pub skipped_pids: u64,
    pub clusters: usize,
    pub file_bytes: usize,
    pub mode: SuccinctIndexMode,
}

/// Sweep `[start, start + count)` under `limits`, aggregate exact dyadic weights and `min_pid`
/// clusters in `"behavioral"` or `"quotient"` mode, and write an immutable `BLNDSUCC` v1 file.
pub fn build_succinct_store_from_range(
    path: &Path,
    start: &Nat,
    count: u64,
    limits: &Limits,
    mode: &str,
) -> Result<SuccinctBuildStats, StoreError> {
    if start.is_zero() {
        return Err(StoreError::Decode("start PID must be >= 1".into()));
    }
    let idx_mode = SuccinctIndexMode::parse(mode)?;
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }

    let mut pool = Pool::new(PoolConfig::default());
    let mut builder = SuccinctQuotientBuilder::new();
    let (indexed_pids, skipped_pids, clusters) = match idx_mode {
        SuccinctIndexMode::Quotient => {
            let mut atlas = SequenceAtlas::new(*limits);
            let indexed = atlas.index_range(&mut pool, start, count);
            let mut n = 0usize;
            for c in atlas.clusters() {
                if let Some(min_pid) = c.min_pid.to_u64() {
                    builder.push(SuccinctCluster {
                        quotient_hash: c.quotient_hash,
                        min_pid,
                        pid_count: c.pid_count,
                        weight: c.weight,
                        width: c.width.min(u16::MAX as usize) as u16,
                        engine_tag: engine_class_to_tag(c.engine_class),
                    });
                    n += 1;
                }
            }
            (indexed, count.saturating_sub(indexed), n)
        }
        SuccinctIndexMode::Behavioral => {
            let mut ir_memo: FxHashMap<[u8; 16], Option<[u8; 16]>> = FxHashMap::default();
            let mut map: FxHashMap<[u8; 16], SuccinctCluster> = FxHashMap::default();
            let (mut cur, mut indexed, mut skipped) = (start.clone(), 0u64, 0u64);
            for _ in 0..count {
                let Some(pid_u64) = cur.to_u64() else {
                    return Err(StoreError::Decode(
                        "PID range exceeds u64 Elias-Fano bound".into(),
                    ));
                };
                let Ok(ir) = pool.analyze(&cur, limits, None) else {
                    skipped += 1;
                    cur = cur.add_u64(1);
                    continue;
                };
                let bhash_opt = match ir_memo.get(&ir.ir_hash.0) {
                    Some(&cached) => cached,
                    None => {
                        let computed = behavioral_hash_ir(&mut pool, &ir).ok();
                        ir_memo.insert(ir.ir_hash.0, computed);
                        computed
                    }
                };
                let Some(bhash) = bhash_opt else {
                    skipped += 1;
                    cur = cur.add_u64(1);
                    continue;
                };
                let w = DyadicWeight::from_pid(&cur);
                let width = ir.width.min(u16::MAX as usize) as u16;
                indexed += 1;
                if let Some(c) = map.get_mut(&bhash) {
                    c.pid_count += 1;
                    c.weight = c.weight.add(&w);
                    if pid_u64 < c.min_pid {
                        c.min_pid = pid_u64;
                        c.width = width;
                        c.engine_tag = engine_class_to_tag(classify_region_engine(&ir));
                    }
                } else {
                    map.insert(
                        bhash,
                        SuccinctCluster {
                            quotient_hash: bhash,
                            min_pid: pid_u64,
                            pid_count: 1,
                            weight: w,
                            width,
                            engine_tag: engine_class_to_tag(classify_region_engine(&ir)),
                        },
                    );
                }
                cur = cur.add_u64(1);
            }
            let n = map.len();
            for (_, c) in map {
                builder.push(c);
            }
            (indexed, skipped, n)
        }
    };

    let file_bytes = builder.build_to_file(path)?;
    Ok(SuccinctBuildStats {
        indexed_pids,
        skipped_pids,
        clusters,
        file_bytes,
        mode: idx_mode,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::seq_search::hash16_hex;
    use crate::succinct_store::SuccinctQuotientStore;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn fnv1a_128_reference_vector() {
        assert_eq!(fnv1a_128_update(FNV1A_128_OFFSET, b""), FNV1A_128_OFFSET);
        let h = fnv1a_128_update(FNV1A_128_OFFSET, b"foobar");
        assert_eq!(
            hash16_hex(&h.to_be_bytes()),
            "343e1662793c64bf6f0d3597ba446f18"
        );
    }

    #[test]
    fn behavioral_hash_matches_direct_t2_eval() {
        let (mut pool, lim) = (Pool::default(), Limits::default());
        for pid_u in [1u64, 2, 7, 19, 1_223_239] {
            let pid = Nat::from_u64(pid_u);
            let ir = pool.analyze(&pid, &lim, None).unwrap();
            let mut framed = format!("B1|w={}|", ir.width);
            for (p, probe) in canonical_probes(ir.width).iter().enumerate() {
                for t in [1u64, 2u64] {
                    let r = pool.evaluate(&ir, probe, &Nat::from_u64(t), None).unwrap();
                    let vals: Vec<String> = r.values.iter().map(Nat::to_decimal_string).collect();
                    let _ = write!(framed, "p={p}|t={t}|{};", vals.join(","));
                }
            }
            let expected = fnv1a_128_update(FNV1A_128_OFFSET, framed.as_bytes()).to_be_bytes();
            assert_eq!(behavioral_hash_program(&pid, &lim).unwrap(), expected);
        }
    }

    #[test]
    fn build_and_lookup_behavioral_and_quotient_stores() {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        for mode in ["behavioral", "quotient"] {
            let path = std::env::temp_dir().join(format!("blind_w35_{mode}_{stamp}.blndsucc"));
            let stats =
                build_succinct_store_from_range(&path, &Nat::ONE, 200, &Limits::default(), mode)
                    .unwrap();
            assert_eq!(stats.indexed_pids, 200);
            let store = SuccinctQuotientStore::open(&path).unwrap();
            assert_eq!(store.len(), stats.clusters);
            if mode == "behavioral" {
                let h7 = behavioral_hash_program(&Nat::from_u64(7), &Limits::default()).unwrap();
                assert!(store.lookup_hash(&h7).unwrap().min_pid <= 7);
            }
            for cid in 0..store.len() {
                let c = store.get(cid).unwrap();
                assert_eq!(store.lookup_hash(&c.quotient_hash), Some(c));
            }
            drop(store);
            let _ = std::fs::remove_file(&path);
        }
    }
}
