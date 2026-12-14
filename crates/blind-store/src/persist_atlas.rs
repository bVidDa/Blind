//! Wave 72: `DiskStore v5` Persistent Slots `110..114` (ZERO schema bump — `SCHEMA_VERSION == 5`).
//!
//! Reuses the existing `hier_entries (ir_hash BLOB, slot INTEGER, entry_key BLOB, value BLOB,
//! updated_at INTEGER) WITHOUT ROWID` table to persist v2.3.0 mathematical objects with compact
//! zero-float binary codecs and `O(log N)` SQLite B-tree prefix lookups:
//! - Slot `110` (`SLOT_PAST_FOREST`): exact `PastForestRecord` keyed by `(ir_hash, 110, b"forest_v1")`.
//! - Slot `111` (`SLOT_PHASE_ATLAS`): exact `PhaseAtlasRecord` keyed by `(ir_hash, 111, stop_var.to_le_bytes())`.
//! - Slot `112` (`SLOT_QUOTIENT_FORWARD`): `QuotientRecord` keyed by `(ir_hash, 112, b"q")`.
//! - Slot `113` (`SLOT_QUOTIENT_REVERSE`): reverse index keyed by
//!   `(SENTINEL_GLOBAL_HASH, 113, behavioral_hash(16) || ir_hash(16))` for `O(log N)` prefix range scans.
//! - Slot `114` (`SLOT_PRIME_ATLAS`): full `PrimeAtlas` (`BLNDPRAT` binary snapshot) keyed by
//!   `(SENTINEL_GLOBAL_HASH, 114, limits_key(36) || p0_bytes_len(4) || p0_bytes || count(8))`.

use blind_bigint::Nat;
use blind_core::l0::phase_atlas_arith::ArithFilter;
use blind_core::pool::Limits;
use blind_ir::past::{PastCone, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS};
use blind_ir::IrHash;
use rusqlite::{params, OptionalExtension};
use smallvec::SmallVec;

use crate::codec_bin::{BinReader, BinWriter};
use crate::prime_atlas::PrimeAtlas;
use crate::schema::encode_limits;
use crate::{unix_now, DiskStore, StoreError};

#[path = "persist_atlas_phase.rs"]
mod phase_bridge;

/// Sentinel global `ir_hash` used by cross-program indices (`SLOT_QUOTIENT_REVERSE`, `SLOT_PRIME_ATLAS`).
pub const SENTINEL_GLOBAL_HASH: [u8; 16] = [0u8; 16];

/// `hier_entries` slot for persisted exact Past-Forest metadata and backward basin cones.
pub const SLOT_PAST_FOREST: i64 = 110;
/// `hier_entries` slot for persisted exact `PhaseAtlasRecord` partitions per `(ir_hash, stop_var)`.
pub const SLOT_PHASE_ATLAS: i64 = 111;
/// `hier_entries` slot for forward `ir_hash -> QuotientRecord` mapping.
pub const SLOT_QUOTIENT_FORWARD: i64 = 112;
/// `hier_entries` slot for `O(log N)` reverse `behavioral_hash -> Vec<QuotientRecord>` index.
pub const SLOT_QUOTIENT_REVERSE: i64 = 113;
/// `hier_entries` slot for persisted `PrimeAtlas` (`BLNDPRAT`) binary snapshots.
pub const SLOT_PRIME_ATLAS: i64 = 114;

const KEY_PAST_FOREST_V1: &[u8] = b"forest_v1";
const KEY_QUOTIENT_FWD: &[u8] = b"q";

const CODEC_VERSION_V1: u8 = 1;
const CODEC_VERSION_V2: u8 = 2;

/// Exact homogeneous linear inequality `sum_i coeffs[i] * x_i >= 0` (or `> 0` if `strict`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConeIneqRecord {
    pub coeffs: Vec<i64>,
    pub strict: bool,
}

/// Persisted homogeneous mixed cone over `N^{width}` (lossless bridge to [`PastCone`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConeRecord {
    pub width: u32,
    pub zero_mask: u16,
    pub pos_mask: u16,
    pub ineqs: Vec<ConeIneqRecord>,
}

impl From<&PastCone> for ConeRecord {
    fn from(cone: &PastCone) -> Self {
        let k = cone.k.min(MAX_PAST_VARS);
        let ineqs = cone
            .ineqs
            .iter()
            .map(|(expr, strict)| ConeIneqRecord {
                coeffs: expr.c[..k].to_vec(),
                strict: *strict,
            })
            .collect();
        Self {
            width: k as u32,
            zero_mask: cone.zero_mask,
            pos_mask: cone.pos_mask,
            ineqs,
        }
    }
}

impl TryFrom<&ConeRecord> for PastCone {
    type Error = String;

    fn try_from(rec: &ConeRecord) -> Result<Self, Self::Error> {
        let k = rec.width as usize;
        if k > MAX_PAST_VARS {
            return Err(format!(
                "ConeRecord width {k} exceeds MAX_PAST_VARS ({MAX_PAST_VARS})"
            ));
        }
        if rec.ineqs.len() > MAX_PAST_INEQS {
            return Err(format!(
                "ConeRecord ineq count {} exceeds MAX_PAST_INEQS ({MAX_PAST_INEQS})",
                rec.ineqs.len()
            ));
        }
        let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
        for ineq in &rec.ineqs {
            if ineq.coeffs.len() > k {
                return Err(format!(
                    "ConeIneqRecord coeffs length {} exceeds cone width {k}",
                    ineq.coeffs.len()
                ));
            }
            ineqs.push((PastExpr::from_slice(&ineq.coeffs), ineq.strict));
        }
        Ok(Self {
            k,
            zero_mask: rec.zero_mask,
            pos_mask: rec.pos_mask,
            ineqs,
        })
    }
}

/// Slot `110` payload: exact Forest-of-the-Past summary for a single canonical `RegionIr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PastForestRecord {
    pub width: u32,
    pub exact_goe_num: Nat,
    pub exact_goe_den: Nat,
    pub in_degree_counts: Vec<(u32, u64)>,
    pub saturated_basin_cones: Option<Vec<ConeRecord>>,
}

/// One exact phase region inside a persisted [`PhaseAtlasRecord`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhaseRegionRecord {
    pub zero_mask: u16,
    pub pos_mask: u16,
    pub ineqs: Vec<ConeIneqRecord>,
    pub phase_tag: u8,
    pub phase_param: u64,
    pub cert_tag: u8,
    pub density_num: Nat,
    pub density_den: Nat,
    pub arith_filter: Option<ArithFilter>,
}

/// Exact zero-float rational aggregate density for a single phase tag (`num / den`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhaseDensityRecord {
    pub phase_tag: u8,
    pub num: Nat,
    pub den: Nat,
}

/// Slot `111` payload: exact state-space phase partition for `(ir_hash, stop_var)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhaseAtlasRecord {
    pub width: u32,
    pub stop_var: u32,
    pub regions: Vec<PhaseRegionRecord>,
    pub aggregate_densities: Vec<PhaseDensityRecord>,
    pub backward_basin_cones: Option<Vec<ConeRecord>>,
}

/// Slots `112` & `113` payload: behavioral quotient record for a canonical PID.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuotientRecord {
    pub behavioral_hash: [u8; 16],
    pub level: u8,
    pub width: u32,
    pub pid_dec: String,
    pub limits_tag: u8,
}

#[inline]
const fn zigzag_encode(v: i64) -> u64 {
    ((v << 1) ^ (v >> 63)) as u64
}

#[inline]
const fn zigzag_decode(u: u64) -> i64 {
    ((u >> 1) as i64) ^ (-((u & 1) as i64))
}

fn read_u32_uleb(r: &mut BinReader<'_>) -> Result<u32, String> {
    u32::try_from(r.read_uleb()?).map_err(|_| "u32 overflow".into())
}

fn read_u16_uleb(r: &mut BinReader<'_>) -> Result<u16, String> {
    u16::try_from(r.read_uleb()?).map_err(|_| "u16 overflow".into())
}

fn read_usize_uleb(r: &mut BinReader<'_>) -> Result<usize, String> {
    usize::try_from(r.read_uleb()?).map_err(|_| "usize overflow".into())
}

fn read_bool(r: &mut BinReader<'_>) -> Result<bool, String> {
    match r.read_u8()? {
        0 => Ok(false),
        1 => Ok(true),
        other => Err(format!("invalid bool tag {other}")),
    }
}

fn write_ineqs(w: &mut BinWriter, ineqs: &[ConeIneqRecord]) {
    w.write_uleb(ineqs.len() as u64);
    for ineq in ineqs {
        w.write_u8(u8::from(ineq.strict));
        w.write_uleb(ineq.coeffs.len() as u64);
        for &c in &ineq.coeffs {
            w.write_uleb(zigzag_encode(c));
        }
    }
}

fn read_ineqs(r: &mut BinReader<'_>) -> Result<Vec<ConeIneqRecord>, String> {
    let n = read_usize_uleb(r)?;
    let mut out = Vec::with_capacity(n.min(4096));
    for _ in 0..n {
        let strict = read_bool(r)?;
        let len = read_usize_uleb(r)?;
        let mut coeffs = Vec::with_capacity(len.min(256));
        for _ in 0..len {
            coeffs.push(zigzag_decode(r.read_uleb()?));
        }
        out.push(ConeIneqRecord { coeffs, strict });
    }
    Ok(out)
}

fn write_opt_cones(w: &mut BinWriter, cones: &Option<Vec<ConeRecord>>) {
    match cones {
        None => w.write_u8(0),
        Some(list) => {
            w.write_u8(1);
            w.write_uleb(list.len() as u64);
            for c in list {
                w.write_uleb(u64::from(c.width));
                w.write_uleb(u64::from(c.zero_mask));
                w.write_uleb(u64::from(c.pos_mask));
                write_ineqs(w, &c.ineqs);
            }
        }
    }
}

fn read_opt_cones(r: &mut BinReader<'_>) -> Result<Option<Vec<ConeRecord>>, String> {
    match r.read_u8()? {
        0 => Ok(None),
        1 => {
            let n = read_usize_uleb(r)?;
            let mut out = Vec::with_capacity(n.min(4096));
            for _ in 0..n {
                let width = read_u32_uleb(r)?;
                let zero_mask = read_u16_uleb(r)?;
                let pos_mask = read_u16_uleb(r)?;
                let ineqs = read_ineqs(r)?;
                out.push(ConeRecord {
                    width,
                    zero_mask,
                    pos_mask,
                    ineqs,
                });
            }
            Ok(Some(out))
        }
        other => Err(format!("invalid optional cone list tag {other}")),
    }
}

/// Encode [`PastForestRecord`] into compact deterministic v1 binary form.
#[must_use]
pub fn encode_past_forest(rec: &PastForestRecord) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_u8(CODEC_VERSION_V1);
    w.write_uleb(u64::from(rec.width));
    w.write_nat(&rec.exact_goe_num);
    w.write_nat(&rec.exact_goe_den);
    w.write_uleb(rec.in_degree_counts.len() as u64);
    for &(deg, count) in &rec.in_degree_counts {
        w.write_uleb(u64::from(deg));
        w.write_uleb(count);
    }
    write_opt_cones(&mut w, &rec.saturated_basin_cones);
    w.buf
}

/// Decode [`PastForestRecord`] from compact deterministic v1 binary form.
pub fn decode_past_forest(data: &[u8]) -> Result<PastForestRecord, String> {
    let mut r = BinReader::new(data);
    let ver = r.read_u8()?;
    if ver != CODEC_VERSION_V1 {
        return Err(format!("unsupported PastForestRecord version {ver}"));
    }
    let width = read_u32_uleb(&mut r)?;
    let exact_goe_num = r.read_nat()?;
    let exact_goe_den = r.read_nat()?;
    let n_deg = read_usize_uleb(&mut r)?;
    let mut in_degree_counts = Vec::with_capacity(n_deg.min(4096));
    for _ in 0..n_deg {
        let deg = read_u32_uleb(&mut r)?;
        let count = r.read_uleb()?;
        in_degree_counts.push((deg, count));
    }
    let saturated_basin_cones = read_opt_cones(&mut r)?;
    r.finish_eof()?;
    Ok(PastForestRecord {
        width,
        exact_goe_num,
        exact_goe_den,
        in_degree_counts,
        saturated_basin_cones,
    })
}

fn write_i64_slice(w: &mut BinWriter, vals: &[i64]) {
    w.write_uleb(vals.len() as u64);
    for &c in vals {
        w.write_uleb(zigzag_encode(c));
    }
}

fn read_i64_sv(r: &mut BinReader<'_>) -> Result<SmallVec<[i64; 8]>, String> {
    let n = read_usize_uleb(r)?;
    let mut out = SmallVec::with_capacity(n.min(256));
    for _ in 0..n {
        out.push(zigzag_decode(r.read_uleb()?));
    }
    Ok(out)
}

fn write_arith_filter(w: &mut BinWriter, f: &ArithFilter) {
    match f {
        ArithFilter::LinearCongruence {
            coeffs,
            modulus,
            remainder,
            negated,
        } => {
            w.write_u8(0);
            write_i64_slice(w, coeffs);
            w.write_uleb(*modulus);
            w.write_uleb(*remainder);
            w.write_u8(u8::from(*negated));
        }
        ArithFilter::LinearDivisibility {
            dividend,
            divisor,
            negated,
        } => {
            w.write_u8(1);
            write_i64_slice(w, dividend);
            write_i64_slice(w, divisor);
            w.write_u8(u8::from(*negated));
        }
        ArithFilter::ModBound {
            dividend,
            divisor,
            bound,
            strict_lo,
            negated,
        } => {
            w.write_u8(2);
            write_i64_slice(w, dividend);
            write_i64_slice(w, divisor);
            write_i64_slice(w, bound);
            w.write_u8(u8::from(*strict_lo));
            w.write_u8(u8::from(*negated));
        }
        ArithFilter::And(parts) => {
            w.write_u8(3);
            w.write_uleb(parts.len() as u64);
            for p in parts {
                write_arith_filter(w, p);
            }
        }
    }
}

fn read_arith_filter(r: &mut BinReader<'_>, depth: u8) -> Result<ArithFilter, String> {
    if depth > 16 {
        return Err("ArithFilter nesting depth exceeded".into());
    }
    match r.read_u8()? {
        0 => Ok(ArithFilter::LinearCongruence {
            coeffs: read_i64_sv(r)?,
            modulus: r.read_uleb()?,
            remainder: r.read_uleb()?,
            negated: read_bool(r)?,
        }),
        1 => Ok(ArithFilter::LinearDivisibility {
            dividend: read_i64_sv(r)?,
            divisor: read_i64_sv(r)?,
            negated: read_bool(r)?,
        }),
        2 => Ok(ArithFilter::ModBound {
            dividend: read_i64_sv(r)?,
            divisor: read_i64_sv(r)?,
            bound: read_i64_sv(r)?,
            strict_lo: read_bool(r)?,
            negated: read_bool(r)?,
        }),
        3 => {
            let n = read_usize_uleb(r)?;
            let mut ps = Vec::with_capacity(n.min(256));
            for _ in 0..n {
                ps.push(read_arith_filter(r, depth + 1)?);
            }
            Ok(ArithFilter::And(ps))
        }
        t => Err(format!("unknown ArithFilter tag {t}")),
    }
}

/// Encode [`PhaseAtlasRecord`] into compact deterministic v1/v2 binary form (`SCHEMA_VERSION == 5`).
#[must_use]
pub fn encode_phase_atlas(rec: &PhaseAtlasRecord) -> Vec<u8> {
    let use_v2 = rec
        .regions
        .iter()
        .any(|reg| reg.arith_filter.is_some() || reg.cert_tag == 6);
    let mut w = BinWriter::new();
    w.write_u8(if use_v2 {
        CODEC_VERSION_V2
    } else {
        CODEC_VERSION_V1
    });
    w.write_uleb(u64::from(rec.width));
    w.write_uleb(u64::from(rec.stop_var));
    w.write_uleb(rec.regions.len() as u64);
    for reg in &rec.regions {
        w.write_uleb(u64::from(reg.zero_mask));
        w.write_uleb(u64::from(reg.pos_mask));
        write_ineqs(&mut w, &reg.ineqs);
        w.write_u8(reg.phase_tag);
        w.write_uleb(reg.phase_param);
        w.write_u8(reg.cert_tag);
        w.write_nat(&reg.density_num);
        w.write_nat(&reg.density_den);
        if use_v2 {
            match &reg.arith_filter {
                None => w.write_u8(0),
                Some(f) => {
                    w.write_u8(1);
                    write_arith_filter(&mut w, f);
                }
            }
        }
    }
    w.write_uleb(rec.aggregate_densities.len() as u64);
    for agg in &rec.aggregate_densities {
        w.write_u8(agg.phase_tag);
        w.write_nat(&agg.num);
        w.write_nat(&agg.den);
    }
    write_opt_cones(&mut w, &rec.backward_basin_cones);
    w.buf
}

/// Decode [`PhaseAtlasRecord`] from compact deterministic v1 or v2 binary form.
pub fn decode_phase_atlas(data: &[u8]) -> Result<PhaseAtlasRecord, String> {
    let mut r = BinReader::new(data);
    let ver = r.read_u8()?;
    if ver != CODEC_VERSION_V1 && ver != CODEC_VERSION_V2 {
        return Err(format!("unsupported PhaseAtlasRecord version {ver}"));
    }
    let width = read_u32_uleb(&mut r)?;
    let stop_var = read_u32_uleb(&mut r)?;
    let n_reg = read_usize_uleb(&mut r)?;
    let mut regions = Vec::with_capacity(n_reg.min(4096));
    for _ in 0..n_reg {
        let zero_mask = read_u16_uleb(&mut r)?;
        let pos_mask = read_u16_uleb(&mut r)?;
        let ineqs = read_ineqs(&mut r)?;
        let phase_tag = r.read_u8()?;
        let phase_param = r.read_uleb()?;
        let cert_tag = r.read_u8()?;
        let density_num = r.read_nat()?;
        let density_den = r.read_nat()?;
        let arith_filter = if ver == CODEC_VERSION_V2 {
            match r.read_u8()? {
                0 => None,
                1 => Some(read_arith_filter(&mut r, 0)?),
                t => return Err(format!("invalid optional ArithFilter tag {t}")),
            }
        } else {
            None
        };
        regions.push(PhaseRegionRecord {
            zero_mask,
            pos_mask,
            ineqs,
            phase_tag,
            phase_param,
            cert_tag,
            density_num,
            density_den,
            arith_filter,
        });
    }
    let n_agg = read_usize_uleb(&mut r)?;
    let mut aggregate_densities = Vec::with_capacity(n_agg.min(256));
    for _ in 0..n_agg {
        let phase_tag = r.read_u8()?;
        let num = r.read_nat()?;
        let den = r.read_nat()?;
        aggregate_densities.push(PhaseDensityRecord {
            phase_tag,
            num,
            den,
        });
    }
    let backward_basin_cones = read_opt_cones(&mut r)?;
    r.finish_eof()?;
    Ok(PhaseAtlasRecord {
        width,
        stop_var,
        regions,
        aggregate_densities,
        backward_basin_cones,
    })
}

/// Encode [`QuotientRecord`] into compact deterministic v1 binary form.
#[must_use]
pub fn encode_quotient_record(rec: &QuotientRecord) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_u8(CODEC_VERSION_V1);
    w.buf.extend_from_slice(&rec.behavioral_hash);
    w.write_u8(rec.level);
    w.write_uleb(u64::from(rec.width));
    w.write_bytes(rec.pid_dec.as_bytes());
    w.write_u8(rec.limits_tag);
    w.buf
}

/// Decode [`QuotientRecord`] from compact deterministic v1 binary form.
pub fn decode_quotient_record(data: &[u8]) -> Result<QuotientRecord, String> {
    let mut r = BinReader::new(data);
    let ver = r.read_u8()?;
    if ver != CODEC_VERSION_V1 {
        return Err(format!("unsupported QuotientRecord version {ver}"));
    }
    let bh_slice = r.read_exact(16)?;
    let mut behavioral_hash = [0u8; 16];
    behavioral_hash.copy_from_slice(bh_slice);
    let level = r.read_u8()?;
    let width = read_u32_uleb(&mut r)?;
    let pid_bytes = r.read_bytes()?;
    let pid_dec = std::str::from_utf8(pid_bytes)
        .map_err(|e| format!("invalid QuotientRecord UTF-8 pid_dec: {e}"))?
        .to_string();
    let limits_tag = r.read_u8()?;
    r.finish_eof()?;
    Ok(QuotientRecord {
        behavioral_hash,
        level,
        width,
        pid_dec,
        limits_tag,
    })
}

/// Build the 32-byte reverse quotient entry key `behavioral_hash(16) || ir_hash(16)`.
#[must_use]
pub fn encode_quotient_reverse_key(behavioral_hash: [u8; 16], ir_hash: &IrHash) -> [u8; 32] {
    let mut key = [0u8; 32];
    key[0..16].copy_from_slice(&behavioral_hash);
    key[16..32].copy_from_slice(&ir_hash.0);
    key
}

/// Compute the exclusive upper bound for a 16-byte prefix scan (`None` iff all bytes are `0xFF`).
#[must_use]
fn next_prefix_16(prefix: [u8; 16]) -> Option<[u8; 16]> {
    let mut out = prefix;
    for i in (0..16).rev() {
        if out[i] < u8::MAX {
            out[i] += 1;
            out[i + 1..].fill(0);
            return Some(out);
        }
    }
    None
}

/// Build the exact `SLOT_PRIME_ATLAS` key:
/// `limits_key(36) || p0_bytes_len(4) || p0_bytes || count(8)`.
#[must_use]
pub fn encode_prime_atlas_key(limits: &Limits, p0: &Nat, count: u64) -> Vec<u8> {
    let lim_key = encode_limits(limits);
    let p0_bytes = p0.to_le_bytes();
    let p0_len = u32::try_from(p0_bytes.len()).unwrap_or(u32::MAX);
    let mut key = Vec::with_capacity(36 + 4 + p0_bytes.len() + 8);
    key.extend_from_slice(&lim_key);
    key.extend_from_slice(&p0_len.to_le_bytes());
    key.extend_from_slice(&p0_bytes);
    key.extend_from_slice(&count.to_le_bytes());
    key
}

const UPSERT_HIER_SQL: &str =
    "INSERT INTO hier_entries (ir_hash, slot, entry_key, value, updated_at)
     VALUES (?1, ?2, ?3, ?4, ?5)
     ON CONFLICT(ir_hash, slot, entry_key) DO UPDATE SET
         value = excluded.value, updated_at = excluded.updated_at";

const SELECT_HIER_SQL: &str =
    "SELECT value FROM hier_entries WHERE ir_hash = ?1 AND slot = ?2 AND entry_key = ?3";

impl DiskStore {
    /// Persist a [`PastForestRecord`] under slot `110` (`SLOT_PAST_FOREST`).
    pub fn save_past_forest(
        &mut self,
        ir_hash: &IrHash,
        record: &PastForestRecord,
    ) -> Result<usize, StoreError> {
        let blob = encode_past_forest(record);
        let now = unix_now();
        self.conn.prepare_cached(UPSERT_HIER_SQL)?.execute(params![
            ir_hash.0.as_slice(),
            SLOT_PAST_FOREST,
            KEY_PAST_FOREST_V1,
            blob.as_slice(),
            now,
        ])?;
        self.payload_tracker.get_mut().invalidate();
        Ok(KEY_PAST_FOREST_V1.len() + blob.len())
    }

    /// Load a persisted [`PastForestRecord`] from slot `110` (`SLOT_PAST_FOREST`).
    pub fn load_past_forest(
        &self,
        ir_hash: &IrHash,
    ) -> Result<Option<PastForestRecord>, StoreError> {
        let blob: Option<Vec<u8>> = self
            .conn
            .prepare_cached(SELECT_HIER_SQL)?
            .query_row(
                params![ir_hash.0.as_slice(), SLOT_PAST_FOREST, KEY_PAST_FOREST_V1],
                |r| r.get(0),
            )
            .optional()?;
        blob.map(|b| decode_past_forest(&b).map_err(StoreError::Decode))
            .transpose()
    }

    /// Persist a [`PhaseAtlasRecord`] under slot `111` (`SLOT_PHASE_ATLAS`), keyed by `stop_var.to_le_bytes()`.
    pub fn save_phase_atlas(
        &mut self,
        ir_hash: &IrHash,
        record: &PhaseAtlasRecord,
    ) -> Result<usize, StoreError> {
        let key = record.stop_var.to_le_bytes();
        let blob = encode_phase_atlas(record);
        let now = unix_now();
        self.conn.prepare_cached(UPSERT_HIER_SQL)?.execute(params![
            ir_hash.0.as_slice(),
            SLOT_PHASE_ATLAS,
            key.as_slice(),
            blob.as_slice(),
            now,
        ])?;
        self.payload_tracker.get_mut().invalidate();
        Ok(key.len() + blob.len())
    }

    /// Load a persisted [`PhaseAtlasRecord`] for `(ir_hash, stop_var)` from slot `111`.
    pub fn load_phase_atlas(
        &self,
        ir_hash: &IrHash,
        stop_var: u32,
    ) -> Result<Option<PhaseAtlasRecord>, StoreError> {
        let key = stop_var.to_le_bytes();
        let blob: Option<Vec<u8>> = self
            .conn
            .prepare_cached(SELECT_HIER_SQL)?
            .query_row(
                params![ir_hash.0.as_slice(), SLOT_PHASE_ATLAS, key.as_slice()],
                |r| r.get(0),
            )
            .optional()?;
        blob.map(|b| decode_phase_atlas(&b).map_err(StoreError::Decode))
            .transpose()
    }

    /// Persist a [`QuotientRecord`] atomically into both forward slot `112` and reverse slot `113`.
    pub fn save_quotient(
        &mut self,
        ir_hash: &IrHash,
        record: &QuotientRecord,
    ) -> Result<usize, StoreError> {
        self.save_quotient_batch(&[(*ir_hash, record.clone())])
    }

    /// Persist a batch of `(IrHash, QuotientRecord)` pairs atomically into slots `112` and `113`.
    pub fn save_quotient_batch(
        &mut self,
        items: &[(IrHash, QuotientRecord)],
    ) -> Result<usize, StoreError> {
        if items.is_empty() {
            return Ok(0);
        }
        let now = unix_now();
        let tx = self.conn.transaction()?;
        let mut written_bytes = 0usize;
        {
            let mut get_prev = tx.prepare_cached(SELECT_HIER_SQL)?;
            let mut del_rev = tx.prepare_cached(
                "DELETE FROM hier_entries WHERE ir_hash = ?1 AND slot = ?2 AND entry_key = ?3",
            )?;
            let mut upsert = tx.prepare_cached(UPSERT_HIER_SQL)?;
            for (ir_hash, record) in items {
                // If this IR previously had a different behavioral_hash, remove its stale reverse key.
                if let Some(prev_blob) = get_prev
                    .query_row(
                        params![
                            ir_hash.0.as_slice(),
                            SLOT_QUOTIENT_FORWARD,
                            KEY_QUOTIENT_FWD
                        ],
                        |r| r.get::<_, Vec<u8>>(0),
                    )
                    .optional()?
                {
                    if let Ok(prev) = decode_quotient_record(&prev_blob) {
                        if prev.behavioral_hash != record.behavioral_hash {
                            let stale_key =
                                encode_quotient_reverse_key(prev.behavioral_hash, ir_hash);
                            del_rev.execute(params![
                                SENTINEL_GLOBAL_HASH.as_slice(),
                                SLOT_QUOTIENT_REVERSE,
                                stale_key.as_slice(),
                            ])?;
                        }
                    }
                }
                let blob = encode_quotient_record(record);
                let rev_key = encode_quotient_reverse_key(record.behavioral_hash, ir_hash);
                upsert.execute(params![
                    ir_hash.0.as_slice(),
                    SLOT_QUOTIENT_FORWARD,
                    KEY_QUOTIENT_FWD,
                    blob.as_slice(),
                    now,
                ])?;
                upsert.execute(params![
                    SENTINEL_GLOBAL_HASH.as_slice(),
                    SLOT_QUOTIENT_REVERSE,
                    rev_key.as_slice(),
                    blob.as_slice(),
                    now,
                ])?;
                written_bytes += KEY_QUOTIENT_FWD.len() + rev_key.len() + blob.len() * 2;
            }
        }
        tx.commit()?;
        self.payload_tracker.get_mut().invalidate();
        Ok(written_bytes)
    }

    /// Load a forward [`QuotientRecord`] by `ir_hash` from slot `112`.
    pub fn load_quotient(&self, ir_hash: &IrHash) -> Result<Option<QuotientRecord>, StoreError> {
        let blob: Option<Vec<u8>> = self
            .conn
            .prepare_cached(SELECT_HIER_SQL)?
            .query_row(
                params![
                    ir_hash.0.as_slice(),
                    SLOT_QUOTIENT_FORWARD,
                    KEY_QUOTIENT_FWD
                ],
                |r| r.get(0),
            )
            .optional()?;
        blob.map(|b| decode_quotient_record(&b).map_err(StoreError::Decode))
            .transpose()
    }

    /// `O(log N)` SQLite `WITHOUT ROWID` primary-key prefix range lookup of all [`QuotientRecord`]s
    /// sharing `bhash` from slot `113` (`SLOT_QUOTIENT_REVERSE`).
    pub fn lookup_quotient_by_hash(
        &self,
        bhash: [u8; 16],
    ) -> Result<Vec<QuotientRecord>, StoreError> {
        let mut out = Vec::new();
        if let Some(upper) = next_prefix_16(bhash) {
            let mut stmt = self.conn.prepare_cached(
                "SELECT value FROM hier_entries
                 WHERE ir_hash = ?1 AND slot = ?2
                   AND entry_key >= ?3 AND entry_key < ?4
                 ORDER BY entry_key ASC",
            )?;
            let mut rows = stmt.query(params![
                SENTINEL_GLOBAL_HASH.as_slice(),
                SLOT_QUOTIENT_REVERSE,
                bhash.as_slice(),
                upper.as_slice(),
            ])?;
            while let Some(row) = rows.next()? {
                let blob = row.get_ref(0)?.as_blob()?;
                out.push(decode_quotient_record(blob).map_err(StoreError::Decode)?);
            }
        } else {
            let mut stmt = self.conn.prepare_cached(
                "SELECT value FROM hier_entries
                 WHERE ir_hash = ?1 AND slot = ?2
                   AND entry_key >= ?3
                 ORDER BY entry_key ASC",
            )?;
            let mut rows = stmt.query(params![
                SENTINEL_GLOBAL_HASH.as_slice(),
                SLOT_QUOTIENT_REVERSE,
                bhash.as_slice(),
            ])?;
            while let Some(row) = rows.next()? {
                let blob = row.get_ref(0)?.as_blob()?;
                out.push(decode_quotient_record(blob).map_err(StoreError::Decode)?);
            }
        }
        Ok(out)
    }

    /// Persist a full [`PrimeAtlas`] in compact `BLNDPRAT` binary format under slot `114`.
    pub fn save_prime_atlas(
        &mut self,
        limits: &Limits,
        p0: &Nat,
        count: u64,
        atlas: &PrimeAtlas,
    ) -> Result<usize, StoreError> {
        let key = encode_prime_atlas_key(limits, p0, count);
        let blob = atlas.to_bytes();
        let now = unix_now();
        self.conn.prepare_cached(UPSERT_HIER_SQL)?.execute(params![
            SENTINEL_GLOBAL_HASH.as_slice(),
            SLOT_PRIME_ATLAS,
            key.as_slice(),
            blob.as_slice(),
            now,
        ])?;
        self.payload_tracker.get_mut().invalidate();
        Ok(key.len() + blob.len())
    }

    /// Load a persisted [`PrimeAtlas`] from slot `114` (`SLOT_PRIME_ATLAS`).
    pub fn load_prime_atlas(
        &self,
        limits: &Limits,
        p0: &Nat,
        count: u64,
    ) -> Result<Option<PrimeAtlas>, StoreError> {
        let key = encode_prime_atlas_key(limits, p0, count);
        let blob: Option<Vec<u8>> = self
            .conn
            .prepare_cached(SELECT_HIER_SQL)?
            .query_row(
                params![
                    SENTINEL_GLOBAL_HASH.as_slice(),
                    SLOT_PRIME_ATLAS,
                    key.as_slice(),
                ],
                |r| r.get(0),
            )
            .optional()?;
        blob.map(|b| PrimeAtlas::from_bytes(&b)).transpose()
    }
}
