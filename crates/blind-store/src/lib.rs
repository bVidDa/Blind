#[cfg(feature = "sqlite")]
pub mod behavioral_index;
#[cfg(feature = "sqlite")]
pub mod codec_bin;
#[cfg(feature = "sqlite")]
pub mod entries;
#[cfg(feature = "sqlite")]
pub mod fast_io;
pub mod hier_inverse;
#[cfg(feature = "sqlite")]
pub mod mmap_index;
pub mod orbit_bridge;
#[cfg(feature = "sqlite")]
pub mod persist_atlas;
#[cfg(feature = "sqlite")]
pub mod power_hier;
pub mod prime_atlas;
pub mod prime_inverse;
pub(crate) mod prime_inverse_d3;
pub(crate) mod prime_inverse_mitm;
pub(crate) mod prime_inverse_tensor;
#[cfg(feature = "sqlite")]
pub mod schema;
#[cfg(feature = "sqlite")]
pub mod select;
pub mod seq_search;
#[cfg(feature = "sqlite")]
pub mod succinct_store;
#[cfg(feature = "sqlite")]
pub mod window;

#[cfg(feature = "sqlite")]
use blind_core::d0::MatrixHash;
#[cfg(feature = "sqlite")]
use blind_core::Pool;
#[cfg(feature = "sqlite")]
use blind_ir::IrHash;
use core::fmt;
#[cfg(feature = "sqlite")]
use rusqlite::{params, Connection};
#[cfg(feature = "sqlite")]
use std::cell::{Cell, RefCell};
#[cfg(feature = "sqlite")]
use std::path::{Path, PathBuf};
#[cfg(feature = "sqlite")]
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(feature = "sqlite")]
use crate::codec_bin::{decode_matrix, decode_region};
#[cfg(feature = "sqlite")]
use crate::entries::EntryTracker;
#[cfg(feature = "sqlite")]
use crate::fast_io::{
    configure_wal_close_policy, init_connection_fast, load_into_pool_fast, open_readonly_fast,
    query_payload_bytes_fast, query_stats_fast, save_pool_fast, PayloadTracker,
};
#[cfg(feature = "sqlite")]
pub(crate) use crate::schema::encode_limits;

#[cfg(feature = "sqlite")]
pub use crate::behavioral_index::{
    behavioral_hash_ir, behavioral_hash_program, behavioral_hash_with_pool,
    build_succinct_store_from_range, canonical_probes, engine_class_to_tag, engine_tag_name,
    parse_hash16_hex, SuccinctBuildStats, SuccinctIndexMode, FNV1A_128_OFFSET, FNV1A_128_PRIME,
    PROBE5_PRIMES,
};
#[cfg(feature = "sqlite")]
pub use crate::entries::{DeltaSaveStats, SLOT_FIRST_ZERO, SLOT_LEAF_OR_GUARD, SLOT_SUPPORT_ORBIT};
pub use crate::hier_inverse::{inverse_search_hier, HierInverseResult};
#[cfg(feature = "sqlite")]
pub use crate::mmap_index::{
    encode_pid_key, MmapEntryRef, MmapIndex, MmapRecord, StratifiedMmapIndex,
};
#[cfg(feature = "sqlite")]
pub use crate::persist_atlas::{
    decode_past_forest, decode_phase_atlas, decode_quotient_record, encode_past_forest,
    encode_phase_atlas, encode_prime_atlas_key, encode_quotient_record,
    encode_quotient_reverse_key, ConeIneqRecord, ConeRecord, PastForestRecord, PhaseAtlasRecord,
    PhaseDensityRecord, PhaseRegionRecord, QuotientRecord, SENTINEL_GLOBAL_HASH, SLOT_PAST_FOREST,
    SLOT_PHASE_ATLAS, SLOT_PRIME_ATLAS, SLOT_QUOTIENT_FORWARD, SLOT_QUOTIENT_REVERSE,
};
#[cfg(feature = "sqlite")]
pub use crate::power_hier::{
    SLOT_HIER_DAG, SLOT_HIER_ORBIT, SLOT_HIER_PAYMENT, SLOT_HIER_STOP, SLOT_POWER_BASIS,
    SLOT_POWER_DOUBLING, SLOT_POWER_PLAN, SLOT_POWER_PRODUCT,
};
pub use crate::prime_atlas::{
    eval_prime_atlas_probes, hash_io_probes, prime_atlas_probes, PrimeAtlas, PrimeAtlasEntry,
    PrimeAtlasStats, PRIME_ATLAS_MAGIC, PRIME_ATLAS_VERSION,
};
pub use crate::prime_inverse::{
    inverse_search_primes, inverse_search_primes_batch, inverse_search_primes_partial,
    inverse_search_primes_partial_batch, InversePrimeResult, PartialIoPair,
};
#[cfg(feature = "sqlite")]
pub use crate::schema::{SyncMode, SCHEMA_VERSION};
#[cfg(feature = "sqlite")]
pub use crate::select::LoadStats;
pub use crate::seq_search::{
    hash16_hex, ClusterMatch, DyadicWeight, IoPrediction, IoSearchResult, NextPrediction,
    OrbitSearchResult, QuotientCluster, QuotientMode, SequenceAtlas,
};
#[cfg(feature = "sqlite")]
pub use crate::succinct_store::{
    CompactMphf, EliasFanoVec, SuccinctCluster, SuccinctQuotientBuilder, SuccinctQuotientStore,
};
#[cfg(feature = "sqlite")]
pub use crate::window::{DiskWindow, DiskWindowStats};

#[derive(Debug)]
pub enum StoreError {
    #[cfg(feature = "sqlite")]
    Sqlite(rusqlite::Error),
    Decode(String),
}

#[cfg(feature = "sqlite")]
impl From<rusqlite::Error> for StoreError {
    fn from(e: rusqlite::Error) -> Self {
        Self::Sqlite(e)
    }
}

#[cfg(feature = "sqlite")]
impl From<rusqlite::types::FromSqlError> for StoreError {
    fn from(e: rusqlite::types::FromSqlError) -> Self {
        Self::Decode(e.to_string())
    }
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            #[cfg(feature = "sqlite")]
            Self::Sqlite(e) => write!(f, "SQLite error: {e}"),
            Self::Decode(m) => write!(f, "store decode error: {m}"),
        }
    }
}

impl std::error::Error for StoreError {}

#[cfg(feature = "sqlite")]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DiskStats {
    pub ir_rows: usize,
    pub matrix_rows: usize,
    pub support_rows: usize,
    pub summary_rows: usize,
    pub total_payload_bytes: usize,
}

#[cfg(feature = "sqlite")]
pub(crate) fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs() as i64)
}

#[cfg(feature = "sqlite")]
pub(crate) fn read_hash16(bytes: &[u8], label: &str) -> Result<[u8; 16], StoreError> {
    if bytes.len() != 16 {
        return Err(StoreError::Decode(format!("invalid {label} length")));
    }
    let mut out = [0u8; 16];
    out.copy_from_slice(bytes);
    Ok(out)
}

/// Versioned SQLite WAL disk store for canonical mathematical mnemotechnics.
#[cfg(feature = "sqlite")]
pub struct DiskStore {
    pub(crate) conn: Connection,
    pub(crate) path: Option<PathBuf>,
    pub(crate) sync_mode: SyncMode,
    pub(crate) readonly: bool,
    pub(crate) tracker: RefCell<EntryTracker>,
    pub(crate) payload_tracker: RefCell<PayloadTracker>,
    data_version: Cell<i64>,
    last_delta: DeltaSaveStats,
}

#[cfg(feature = "sqlite")]
impl DiskStore {
    pub fn open(path: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_with_sync(path, SyncMode::Normal)
    }

    pub fn open_with_sync(path: impl AsRef<Path>, sync_mode: SyncMode) -> Result<Self, StoreError> {
        let p = path.as_ref();
        if !p.exists() {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(parent);
                }
            }
        }
        let conn = Connection::open(p)?;
        let was_fresh = init_connection_fast(&conn, sync_mode)?;
        configure_wal_close_policy(&conn, p, sync_mode);
        Ok(Self {
            data_version: Cell::new(conn.pragma_query_value(None, "data_version", |r| r.get(0))?),
            conn,
            path: Some(p.to_path_buf()),
            sync_mode,
            readonly: false,
            tracker: RefCell::new(EntryTracker::default()),
            payload_tracker: RefCell::new(PayloadTracker::new(was_fresh)),
            last_delta: DeltaSaveStats::default(),
        })
    }

    /// Open an existing v5 store in zero-checkpoint read-only mode (falls back to `open` if missing).
    pub fn open_readonly(path: impl AsRef<Path>) -> Result<Self, StoreError> {
        let p = path.as_ref();
        if p.exists() {
            if let Ok(conn) = open_readonly_fast(p) {
                return Ok(Self {
                    // No write tracker to initialize. The first stats query reads data_version.
                    data_version: Cell::new(0),
                    conn,
                    path: Some(p.to_path_buf()),
                    sync_mode: SyncMode::Normal,
                    readonly: true,
                    tracker: RefCell::new(EntryTracker::default()),
                    payload_tracker: RefCell::new(PayloadTracker::new(false)),
                    last_delta: DeltaSaveStats::default(),
                });
            }
        }
        Self::open(p)
    }

    /// SQLite only changes this connection's data_version for commits by another connection.
    /// This includes full-sync saves while a normal-mode store is attached to the same pool.
    pub(crate) fn refresh_trackers(&self) -> Result<(), StoreError> {
        let version = self
            .conn
            .pragma_query_value(None, "data_version", |r| r.get(0))?;
        if self.data_version.replace(version) != version {
            self.payload_tracker.borrow_mut().invalidate();
            self.tracker.borrow_mut().clear();
        }
        Ok(())
    }

    /// Exact total logical payload bytes across all 6 payload tables (O(1) cached when tracked).
    pub fn payload_bytes(&self) -> Result<usize, StoreError> {
        self.refresh_trackers()?;
        let mut pt = self.payload_tracker.borrow_mut();
        query_payload_bytes_fast(&self.conn, &mut pt)
    }

    #[must_use]
    pub const fn last_delta_stats(&self) -> DeltaSaveStats {
        self.last_delta
    }

    pub fn sync_mode(&self) -> Result<SyncMode, StoreError> {
        let mode: i64 = self
            .conn
            .pragma_query_value(None, "synchronous", |r| r.get(0))?;
        Ok(match mode {
            2 | 3 => SyncMode::Full,
            _ => SyncMode::Normal,
        })
    }

    pub fn schema_version(&self) -> Result<u32, StoreError> {
        let ver: u32 = self
            .conn
            .pragma_query_value(None, "user_version", |r| r.get(0))?;
        Ok(ver)
    }

    /// Persist all canonical IRs, matrices, support graphs, summaries, D0 entries, and Hier entries from `pool`.
    pub fn save_pool(&mut self, pool: &mut Pool) -> Result<usize, StoreError> {
        self.save_pool_inner(pool, false).map(|s| s.total_rows)
    }

    /// Incrementally upsert only dirty entries in `pool` inside a single transaction.
    pub fn save_pool_delta(&mut self, pool: &mut Pool) -> Result<usize, StoreError> {
        Ok(self.save_pool_delta_stats(pool)?.total_rows)
    }

    /// Incrementally upsert dirty entries and return exact row + logical byte statistics.
    pub fn save_pool_delta_stats(&mut self, pool: &mut Pool) -> Result<DeltaSaveStats, StoreError> {
        if !pool.has_dirty() {
            pool.note_disk_save(0);
            self.last_delta = DeltaSaveStats::default();
            return Ok(DeltaSaveStats::default());
        }
        self.save_pool_inner(pool, true)
    }

    /// One-shot save of dirty pool facts to `path`, returning `(DeltaSaveStats, total_payload_bytes)`.
    /// Allow SQLite to checkpoint the first save on close so the fresh main file is portable.
    pub fn save_pool_delta_to_path(
        path: impl AsRef<Path>,
        sync_mode: SyncMode,
        pool: &mut Pool,
    ) -> Result<(DeltaSaveStats, usize), StoreError> {
        let path = path.as_ref();
        if sync_mode == SyncMode::Normal {
            if let Some(result) = fast_io::try_publish_new(path, pool)? {
                return Ok(result);
            }
        }
        let mut store = Self::open_with_sync(path, sync_mode)?;
        let fresh = store.payload_tracker.get_mut().is_fresh_empty;
        let delta = store.save_pool_delta_stats(pool)?;
        if fresh && sync_mode == SyncMode::Normal {
            store.conn.set_db_config(
                rusqlite::config::DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE,
                false,
            )?;
        }
        // A cold reopen has no cached total. Bytes written can include replacements and
        // exclude unchanged rows, so they cannot stand in for the database payload.
        Ok((delta, store.payload_bytes()?))
    }

    fn save_pool_inner(
        &mut self,
        pool: &mut Pool,
        delta_only: bool,
    ) -> Result<DeltaSaveStats, StoreError> {
        if delta_only && self.sync_mode == SyncMode::Normal && !self.readonly {
            fast_io::prime_empty_wal(&mut self.conn)?;
        }
        self.refresh_trackers()?;
        let tracker = self.tracker.get_mut();
        let pt = self.payload_tracker.get_mut();
        let stats =
            save_pool_fast(&mut self.conn, tracker, pt, pool, delta_only).inspect_err(|_| {
                // In-memory deduplication and totals may have advanced before rollback.
                // Re-read committed rows on retry instead of skipping uncommitted facts.
                tracker.clear();
                pt.invalidate();
            })?;
        if !self.readonly && self.sync_mode == SyncMode::Normal {
            if let Some(ref p) = self.path {
                configure_wal_close_policy(&self.conn, p, self.sync_mode);
            }
        }
        self.last_delta = stats;
        Ok(stats)
    }

    /// Hydrate cached matrices, supports, IRs, and summaries into `pool` respecting its RAM budget.
    pub fn load_into_pool(&self, pool: &mut Pool) -> Result<usize, StoreError> {
        let mut tracker = (!self.readonly).then(|| self.tracker.borrow_mut());
        load_into_pool_fast(&self.conn, tracker.as_deref_mut(), pool)
    }

    pub fn load_ir(&self, pool: &mut Pool, hash: &IrHash) -> Result<bool, StoreError> {
        let mut stmt = self
            .conn
            .prepare("SELECT canonical_blob FROM ir_programs WHERE ir_hash = ?1")?;
        let mut rows = stmt.query([hash.0.as_slice()])?;
        if let Some(row) = rows.next()? {
            let blob: Vec<u8> = row.get(0)?;
            let ir = decode_region(&blob).map_err(StoreError::Decode)?;
            pool.insert_loaded_ir(ir);
            return Ok(true);
        }
        Ok(false)
    }

    pub fn load_matrix(&self, pool: &mut Pool, hash: &MatrixHash) -> Result<bool, StoreError> {
        let mut stmt = self
            .conn
            .prepare("SELECT rows, cols, codec, data FROM matrices WHERE mat_hash = ?1")?;
        let mut rows = stmt.query([hash.0.as_slice()])?;
        if let Some(row) = rows.next()? {
            let r: i64 = row.get(0)?;
            let c: i64 = row.get(1)?;
            let codec: i64 = row.get(2)?;
            let data: Vec<u8> = row.get(3)?;
            let mat = decode_matrix(r as usize, c as usize, codec as u8, &data)
                .map_err(StoreError::Decode)?;
            pool.insert_loaded_matrix(mat);
            return Ok(true);
        }
        Ok(false)
    }

    pub fn stats(&self) -> Result<DiskStats, StoreError> {
        self.refresh_trackers()?;
        let mut pt = self.payload_tracker.borrow_mut();
        query_stats_fast(&self.conn, &mut pt)
    }

    /// Evict oldest cached entries across all payload tables until `total_payload_bytes <= max_payload_bytes`.
    /// Also removes orphaned `d0_links`, `pid_index`, `reverse_pids`, and `d0_entries`.
    pub fn prune_lru(&mut self, max_payload_bytes: usize) -> Result<usize, StoreError> {
        const BATCH_SIZE: usize = 64;
        let mut total_deleted = 0usize;

        loop {
            let current_bytes = self.payload_bytes()?;
            if current_bytes <= max_payload_bytes {
                break;
            }
            let excess = current_bytes - max_payload_bytes;

            struct PruneCandidate {
                tbl: i64,
                k1: Vec<u8>,
                k2: i64,
                k3: Vec<u8>,
                payload_len: usize,
            }
            let candidates: Vec<PruneCandidate> = {
                let mut stmt = self.conn.prepare(
                    "SELECT tbl, k1, k2, k3, payload_len FROM (
                        SELECT 0 AS tbl, ir_hash AS k1, 0 AS k2, X'' AS k3, LENGTH(canonical_blob) AS payload_len, updated_at FROM ir_programs
                        UNION ALL
                        SELECT 1 AS tbl, mat_hash AS k1, 0 AS k2, X'' AS k3, LENGTH(data) AS payload_len, updated_at FROM matrices
                        UNION ALL
                        SELECT 2 AS tbl, sup_hash AS k1, 0 AS k2, X'' AS k3, LENGTH(orbits_blob) AS payload_len, updated_at FROM supports
                        UNION ALL
                        SELECT 3 AS tbl, ir_hash AS k1, 0 AS k2, X'' AS k3, LENGTH(payload) AS payload_len, updated_at FROM summaries
                        UNION ALL
                        SELECT 4 AS tbl, owner AS k1, slot AS k2, entry_key AS k3, (LENGTH(entry_key) + LENGTH(value)) AS payload_len, updated_at FROM d0_entries
                        UNION ALL
                        SELECT 5 AS tbl, ir_hash AS k1, slot AS k2, entry_key AS k3, (LENGTH(entry_key) + LENGTH(value)) AS payload_len, updated_at FROM hier_entries
                    )
                    ORDER BY updated_at ASC
                    LIMIT ?1",
                )?;
                let mut rows = stmt.query([BATCH_SIZE as i64])?;
                let mut out = Vec::new();
                while let Some(row) = rows.next()? {
                    let payload_len: i64 = row.get(4)?;
                    out.push(PruneCandidate {
                        tbl: row.get(0)?,
                        k1: row.get(1)?,
                        k2: row.get(2)?,
                        k3: row.get(3)?,
                        payload_len: payload_len.max(0) as usize,
                    });
                }
                out
            };

            if candidates.is_empty() {
                break;
            }

            let tx = self.conn.transaction()?;
            let mut freed = 0usize;
            let mut round_deleted = 0usize;
            for c in candidates {
                let n = match c.tbl {
                    0 => tx.execute(
                        "DELETE FROM ir_programs WHERE ir_hash = ?1",
                        [c.k1.as_slice()],
                    )?,
                    1 => tx.execute(
                        "DELETE FROM matrices WHERE mat_hash = ?1",
                        [c.k1.as_slice()],
                    )?,
                    2 => tx.execute(
                        "DELETE FROM supports WHERE sup_hash = ?1",
                        [c.k1.as_slice()],
                    )?,
                    3 => tx.execute(
                        "DELETE FROM summaries WHERE ir_hash = ?1",
                        [c.k1.as_slice()],
                    )?,
                    4 => tx.execute(
                        "DELETE FROM d0_entries WHERE owner = ?1 AND slot = ?2 AND entry_key = ?3",
                        params![c.k1.as_slice(), c.k2, c.k3.as_slice()],
                    )?,
                    5 => tx.execute(
                        "DELETE FROM hier_entries WHERE ir_hash = ?1 AND slot = ?2 AND entry_key = ?3",
                        params![c.k1.as_slice(), c.k2, c.k3.as_slice()],
                    )?,
                    _ => continue,
                };
                round_deleted += n;
                freed += c.payload_len;
                if freed >= excess && round_deleted > 0 {
                    break;
                }
            }
            let orphan_d0_deleted = tx.execute(
                "DELETE FROM d0_links WHERE ir_hash NOT IN (SELECT ir_hash FROM ir_programs)",
                [],
            )?;
            let orphan_hier_deleted = tx.execute(
                "DELETE FROM hier_entries WHERE slot < 110 AND ir_hash NOT IN (SELECT ir_hash FROM ir_programs)",
                [],
            )?;
            let orphan_entries_deleted = tx.execute(
                "DELETE FROM d0_entries
                 WHERE (slot IN (5, 6) AND owner NOT IN (SELECT sup_hash FROM supports)
                        AND owner NOT IN (SELECT ir_hash FROM ir_programs))
                    OR (slot IN (1, 2, 3, 4) AND owner NOT IN (SELECT mat_hash FROM matrices)
                        AND NOT EXISTS (SELECT 1 FROM hier_entries WHERE slot = 102))
                    OR (slot = 80 AND entry_key = X'6C6561665F6D6174726978'
                        AND owner NOT IN (SELECT ir_hash FROM ir_programs))
                    OR (slot = 80 AND entry_key = X'6766' AND LENGTH(owner) = 17
                        AND SUBSTR(owner, 1, 1) = X'02'
                        AND SUBSTR(owner, 2, 16) NOT IN (SELECT ir_hash FROM ir_programs))
                    OR (slot = 80 AND entry_key = X'6766' AND LENGTH(owner) = 17
                        AND SUBSTR(owner, 1, 1) = X'01'
                        AND NOT EXISTS (SELECT 1 FROM ir_programs))",
                [],
            )?;
            let orphan_pid_deleted = tx.execute(
                "DELETE FROM pid_index WHERE ir_hash NOT IN (SELECT ir_hash FROM ir_programs)",
                [],
            )?;
            let orphan_rev_deleted = tx.execute(
                "DELETE FROM reverse_pids
                 WHERE (NOT EXISTS (SELECT 1 FROM ir_programs) AND NOT EXISTS (SELECT 1 FROM matrices))
                    OR (kind = 1 AND hash NOT IN (SELECT mat_hash FROM matrices)
                        AND hash NOT IN (SELECT mat_hash FROM d0_links)
                        AND min_pid_dec NOT IN (SELECT pid_dec FROM pid_index))
                    OR (kind = 2 AND min_pid_dec NOT IN (SELECT pid_dec FROM pid_index))",
                [],
            )?;
            tx.commit()?;
            self.payload_tracker.get_mut().invalidate();

            total_deleted += round_deleted
                + orphan_d0_deleted
                + orphan_hier_deleted
                + orphan_entries_deleted
                + orphan_pid_deleted
                + orphan_rev_deleted;
            if round_deleted == 0 {
                break;
            }
        }

        if total_deleted > 0 {
            self.tracker.get_mut().clear();
        }
        Ok(total_deleted)
    }

    /// Checkpoint and truncate the SQLite WAL log so reclaimed disk space is released.
    pub fn checkpoint_truncate(&self) -> Result<(), StoreError> {
        self.conn
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")?;
        Ok(())
    }
}

#[cfg(all(test, feature = "sqlite"))]
mod tests {
    use super::*;
    use blind_bigint::Nat;
    use blind_core::pool::Limits;
    use std::path::PathBuf;

    fn tmp_db(tag: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        std::env::temp_dir().join(format!("blind_{tag}_{stamp}.sqlite"))
    }

    fn rm_db(path: &Path) {
        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
        }
    }

    #[test]
    fn sqlite_wal_save_and_reload_roundtrip() {
        let path = tmp_db("store_test");
        {
            let mut pool = Pool::default();
            let ir = pool
                .analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            let _ = pool
                .evaluate(
                    &ir,
                    &[Nat::from_u64(3), Nat::from_u64(4)],
                    &Nat::from_u64(10),
                    Some(0),
                )
                .unwrap();
            let _ = pool.get_or_build_child_summary(&ir);
            let mut store = DiskStore::open(&path).unwrap();
            let saved = store.save_pool(&mut pool).unwrap();
            assert!(saved >= 3);
            let ds = store.stats().unwrap();
            assert_eq!(ds.ir_rows, 1);
            assert_eq!(ds.matrix_rows, 1);
            assert_eq!(ds.support_rows, 1);
        }
        {
            let store = DiskStore::open(&path).unwrap();
            let mut pool2 = Pool::default();
            assert!(store.load_into_pool(&mut pool2).unwrap() >= 3);
            let ir = pool2
                .analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            let res = pool2
                .evaluate(
                    &ir,
                    &[Nat::from_u64(3), Nat::from_u64(4)],
                    &Nat::from_u64(2),
                    Some(0),
                )
                .unwrap();
            assert_eq!(res.values, vec![Nat::from_u64(0), Nat::from_u64(7)]);
            assert_eq!(res.steps, Nat::from_u64(1));
        }
        rm_db(&path);
    }

    #[test]
    fn sqlite_wal_incremental_delta_save() {
        let path = tmp_db("delta_test");
        {
            let mut pool = Pool::default();
            let ir7 = pool
                .analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            let _ = pool
                .evaluate(
                    &ir7,
                    &[Nat::from_u64(3), Nat::from_u64(4)],
                    &Nat::from_u64(10),
                    Some(0),
                )
                .unwrap();
            let mut store = DiskStore::open(&path).unwrap();
            assert!(store.save_pool_delta(&mut pool).unwrap() >= 4);
            assert!(!pool.has_dirty());
            assert_eq!(store.save_pool_delta(&mut pool).unwrap(), 0);
        }
        {
            let mut store = DiskStore::open(&path).unwrap();
            let mut pool2 = Pool::default();
            assert!(store.load_into_pool(&mut pool2).unwrap() >= 4);
            let ir7 = pool2
                .analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            let misses_before = pool2.stats().matrix_misses;
            let res = pool2
                .evaluate(
                    &ir7,
                    &[Nat::from_u64(3), Nat::from_u64(4)],
                    &Nat::from_u64(2),
                    Some(0),
                )
                .unwrap();
            assert_eq!(res.values, vec![Nat::from_u64(0), Nat::from_u64(7)]);
            assert_eq!(pool2.stats().matrix_misses, misses_before);
            assert_eq!(store.save_pool_delta(&mut pool2).unwrap(), 0);

            let ir1771 = pool2
                .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
                .unwrap();
            let _ = pool2
                .evaluate(
                    &ir1771,
                    &[Nat::from_u64(1), Nat::from_u64(3), Nat::from_u64(10)],
                    &Nat::from_u64(5),
                    Some(2),
                )
                .unwrap();
            assert!(store.save_pool_delta(&mut pool2).unwrap() >= 1);
            assert_eq!(store.save_pool_delta(&mut pool2).unwrap(), 0);
        }
        rm_db(&path);
    }

    #[test]
    fn new_snapshot_is_portable_and_readonly_loading_skips_write_tracking() {
        let path = tmp_db("snapshot");
        let copy = tmp_db("snapshot_copy");
        {
            let mut pool = Pool::default();
            let ir = pool
                .analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            pool.evaluate(&ir, &[Nat::ONE, Nat::ONE], &Nat::from_u64(10), Some(0))
                .unwrap();
            let (_, bytes) =
                DiskStore::save_pool_delta_to_path(&path, SyncMode::Normal, &mut pool).unwrap();
            assert!(!pool.has_dirty());
            std::fs::copy(&path, &copy).unwrap();
            let ro = DiskStore::open_readonly(&copy).unwrap();
            assert_eq!(ro.payload_bytes().unwrap(), bytes);
            let mut loaded = Pool::default();
            ro.load_into_pool(&mut loaded).unwrap();
            assert_eq!(loaded.stats().support_entries, 1);
            assert_eq!(ro.tracker.borrow().tracked_supports(), 0);
            let rw = DiskStore::open(&path).unwrap();
            rw.load_into_pool(&mut Pool::default()).unwrap();
            assert_eq!(rw.tracker.borrow().tracked_supports(), 1);
        }
        rm_db(&copy);
        rm_db(&path);
    }

    #[test]
    fn empty_wal_contention_restores_sync_and_keeps_delta_for_retry() {
        let path = tmp_db("empty_wal");
        {
            let mut pool = Pool::default();
            DiskStore::save_pool_delta_to_path(&path, SyncMode::Normal, &mut pool).unwrap();
            let mut store = DiskStore::open(&path).unwrap();
            store.conn.busy_timeout(std::time::Duration::ZERO).unwrap();
            store.checkpoint_truncate().unwrap();
            let mut other = Connection::open(&path).unwrap();
            let lock = other
                .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
                .unwrap();
            pool.analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            assert!(store.save_pool_delta(&mut pool).is_err());
            assert!(pool.has_dirty());
            let sync = |st: &DiskStore| {
                st.conn
                    .pragma_query_value(None, "synchronous", |r| r.get::<_, u32>(0))
                    .unwrap()
            };
            assert_eq!(sync(&store), 1);
            lock.rollback().unwrap();
            store
                .conn
                .execute_batch(
                    "CREATE TEMP TRIGGER sync_guard BEFORE INSERT ON ir_programs
                 WHEN (SELECT synchronous FROM pragma_synchronous) != 1
                 BEGIN SELECT RAISE(ABORT, 'synchronous changed'); END;",
                )
                .unwrap();
            assert!(store.save_pool_delta(&mut pool).unwrap() > 0);
            assert_eq!(sync(&store), 1);
            let wal = fast_io::wal_path_for(&path);
            let before = std::fs::metadata(&wal).unwrap().len();
            assert!(before > 0);
            fast_io::prime_empty_wal(&mut store.conn).unwrap();
            assert_eq!(std::fs::metadata(&wal).unwrap().len(), before);
            assert_eq!(store.stats().unwrap().ir_rows, 1);
        }
        rm_db(&path);
    }

    #[test]
    fn failed_delta_retries_all_facts_with_normal_sync_during_write() {
        let path = tmp_db("retry");
        {
            let mut store = DiskStore::open(&path).unwrap();
            let mut pool = Pool::default();
            let ir = pool
                .analyze(&Nat::from_u64(7), &Limits::default(), None)
                .unwrap();
            pool.evaluate(&ir, &[Nat::ONE, Nat::ONE], &Nat::from_u64(10), Some(0))
                .unwrap();
            // The support is inserted and tracked before its individual D0 facts.
            store
                .conn
                .execute_batch(
                    "CREATE TEMP TRIGGER fail_delta BEFORE INSERT ON d0_entries
                 BEGIN SELECT RAISE(ABORT, 'injected rollback'); END;",
                )
                .unwrap();
            let err = store.save_pool_delta(&mut pool).unwrap_err();
            assert!(err.to_string().contains("injected rollback"));
            assert!(pool.has_dirty());
            assert_eq!(store.stats().unwrap(), DiskStats::default());

            // A post-save PRAGMA alone cannot detect temporarily disabling sync on a write.
            store
                .conn
                .execute_batch(
                    "DROP TRIGGER fail_delta;
                 CREATE TEMP TRIGGER sync_guard BEFORE INSERT ON d0_entries
                 WHEN (SELECT synchronous FROM pragma_synchronous) != 1
                 BEGIN SELECT RAISE(ABORT, 'synchronous changed'); END;",
                )
                .unwrap();
            let delta = store.save_pool_delta_stats(&mut pool).unwrap();
            assert!(delta.d0_entry_rows > 0);
            assert!(!pool.has_dirty());
            assert_eq!(store.stats().unwrap().support_rows, 1);
            let reopened = DiskStore::open_readonly(&path).unwrap();
            assert_eq!(store.stats().unwrap(), reopened.stats().unwrap());
        }
        rm_db(&path);
    }

    #[test]
    fn reverse_pids_roundtrips_keeping_minimum_pid() {
        use blind_codec::{encode, Node, Row};
        use blind_core::d0::compile_leaf_matrix;
        use smallvec::smallvec;
        let path = tmp_db("rev_pids");
        let r = |s, g: &[u32], t: &[u32]| Node::Ordinary(Row::new(smallvec![s], g, t));
        let (pid_small, _) = encode(
            &[r(1, &[0], &[2]), r(2, &[0], &[1]), r(3, &[], &[])],
            &Limits::default(),
        )
        .unwrap();
        let (pid_big, _) = encode(
            &[
                r(1, &[0], &[2]),
                r(1, &[0, 3], &[2]),
                r(2, &[0], &[1]),
                r(3, &[], &[]),
            ],
            &Limits::default(),
        )
        .unwrap();
        let lm_hash = {
            let mut p1 = Pool::default();
            let ir_big = p1.analyze(&pid_big, &Limits::default(), None).unwrap();
            let lm = compile_leaf_matrix(ir_big.flat_ops().unwrap(), ir_big.width, 8).unwrap();
            DiskStore::open(&path)
                .unwrap()
                .save_pool_delta(&mut p1)
                .unwrap();
            lm.hash
        };
        {
            let mut store = DiskStore::open(&path).unwrap();
            let mut p2 = Pool::default();
            store.load_into_pool(&mut p2).unwrap();
            assert_eq!(p2.lookup_leaf_matrix_pid(&lm_hash), Some(&pid_big));
            p2.analyze(&pid_small, &Limits::default(), None).unwrap();
            assert!(store.save_pool_delta(&mut p2).unwrap() >= 1);
        }
        {
            let store = DiskStore::open(&path).unwrap();
            let mut p3 = Pool::default();
            store.load_into_pool(&mut p3).unwrap();
            assert_eq!(p3.lookup_leaf_matrix_pid(&lm_hash), Some(&pid_small));
        }
        rm_db(&path);
    }
}
