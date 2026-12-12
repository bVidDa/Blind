use blind_bigint::Nat;
use blind_core::d0::{MatrixHash, SupportGraph, SupportHash};
use blind_core::Pool;
use blind_ir::IrHash;
use rusqlite::config::DbConfig;
use rusqlite::{Connection, OpenFlags, OptionalExtension, Transaction};
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};

/// Upper bound on `-wal` size below which `SyncMode::Normal` skips auto-checkpoint on close.
pub(crate) const WAL_NO_CKPT_LIMIT_BYTES: u64 = 4 * 1024 * 1024;

pub(crate) fn wal_path_for(path: &Path) -> PathBuf {
    let mut os = path.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

/// Skip the ~9 ms synchronous close-time WAL auto-checkpoint when `SyncMode::Normal` is active
/// and `<path>-wal` stays below `WAL_NO_CKPT_LIMIT_BYTES`. `SyncMode::Full` is never altered.
pub(crate) fn configure_wal_close_policy(conn: &Connection, path: &Path, sync_mode: SyncMode) {
    if sync_mode != SyncMode::Normal {
        return;
    }
    let wal_len = std::fs::metadata(wal_path_for(path))
        .ok()
        .map_or(0, |m| m.len());
    let _ = conn.set_db_config(
        DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE,
        wal_len < WAL_NO_CKPT_LIMIT_BYTES,
    );
}

use crate::codec_bin::{
    decode_first_zero_key, decode_mask, decode_matrix, decode_orbit_node, decode_region,
    decode_stop_result, decode_summary, decode_support,
};
use crate::entries::{
    load_all_slot80, reconstruct_support_cycles, write_leaf_and_guard_rows,
    write_support_rows_incremental, DeltaSaveStats, EntryTracker, SLOT_FIRST_ZERO,
    SLOT_SUPPORT_ORBIT,
};
use crate::power_hier::{write_hier_rows, write_power_rows};
use crate::schema::{
    create_v5_tables, decode_limits, write_d0_link_rows, write_ir_rows, write_matrix_rows,
    write_pid_index_rows, write_reverse_pid_rows, write_summary_rows, SyncMode, SCHEMA_VERSION,
};
use crate::select::{load_all_hier_entries, load_all_power_entries};
use crate::{read_hash16, unix_now, DiskStats, StoreError};

const PRAGMAS_NORMAL: &str = "PRAGMA synchronous = NORMAL; PRAGMA temp_store = MEMORY; PRAGMA cache_size = -16384; PRAGMA mmap_size = 67108864;";
const PRAGMAS_FULL: &str = "PRAGMA synchronous = FULL; PRAGMA temp_store = MEMORY; PRAGMA cache_size = -16384; PRAGMA mmap_size = 67108864;";

/// Fast SQLite WAL connection initializer:
/// - Queries `PRAGMA user_version` first; if already `SCHEMA_VERSION` (5), skips all DDL.
/// - Applies `synchronous`, `temp_store=MEMORY`, `cache_size`, and `mmap_size` BEFORE switching
///   fresh databases to WAL so `SyncMode::Normal` avoids SQLite's default `FULL` fsync during init.
/// - Returns `Ok(true)` iff a brand-new empty v5 schema was just created.
pub(crate) fn init_connection_fast(
    conn: &Connection,
    sync_mode: SyncMode,
) -> Result<bool, StoreError> {
    conn.pragma_update(None, "busy_timeout", 5000)?;
    let current_ver: u32 = conn.pragma_query_value(None, "user_version", |row| row.get(0))?;
    let pragmas = match sync_mode {
        SyncMode::Normal => PRAGMAS_NORMAL,
        SyncMode::Full => PRAGMAS_FULL,
    };

    if current_ver == SCHEMA_VERSION {
        conn.execute_batch(pragmas)?;
        let jm: String = conn.pragma_query_value(None, "journal_mode", |row| row.get(0))?;
        if !jm.eq_ignore_ascii_case("wal") {
            conn.pragma_update(None, "journal_mode", "WAL")?;
        }
        return Ok(false);
    }

    if current_ver != 0 {
        let msg = format!(
            "unsupported blind-store schema version {current_ver} (expected {SCHEMA_VERSION}); delete or rebuild the stale cache"
        );
        return Err(StoreError::Sqlite(
            rusqlite::Error::FromSqlConversionFailure(
                0,
                rusqlite::types::Type::Integer,
                Box::new(std::io::Error::new(std::io::ErrorKind::InvalidData, msg)),
            ),
        ));
    }

    conn.execute_batch(pragmas)?;
    conn.pragma_update(None, "journal_mode", "WAL")?;
    let tx = conn.unchecked_transaction()?;
    create_v5_tables(&tx)?;
    tx.pragma_update(None, "user_version", SCHEMA_VERSION)?;
    tx.commit()?;
    Ok(true)
}

/// Fast read-only connection open for `Pool.load()` / `load_selected()` — skips DDL, write locks,
/// and WAL auto-checkpointing on close. When an uncheckpointed `<path>-wal` exists on disk, opens
/// RW with `NO_CKPT_ON_CLOSE` + `PRAGMA query_only = ON` (falling back to `READ_ONLY` only if OS
/// permissions reject RW) so SQLite can map `-shm` cleanly without checkpointing on close.
pub(crate) fn open_readonly_fast(path: &Path) -> Result<Connection, StoreError> {
    let ro_flags = OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let conn = if wal_path_for(path).exists() {
        let rw_flags = OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX;
        match Connection::open_with_flags(path, rw_flags) {
            Ok(c) => {
                let _ = c.set_db_config(DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, true);
                c
            }
            Err(_) => Connection::open_with_flags(path, ro_flags)?,
        }
    } else {
        Connection::open_with_flags(path, ro_flags)?
    };
    conn.execute_batch(
        "PRAGMA busy_timeout = 5000; PRAGMA query_only = ON; PRAGMA temp_store = MEMORY; PRAGMA cache_size = -16384; PRAGMA mmap_size = 67108864;",
    )?;
    let ver: u32 = conn.pragma_query_value(None, "user_version", |row| row.get(0))?;
    if ver != SCHEMA_VERSION {
        return Err(StoreError::Decode(format!(
            "readonly open expected schema version {SCHEMA_VERSION}, found {ver}"
        )));
    }
    Ok(conn)
}

/// Incremental exact tracker for `DiskStats` and `total_payload_bytes` (zero full-table scans
/// on fresh saves and attached incremental flushes; 1-query lazy sync on cold reopen).
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct PayloadTracker {
    pub(crate) stats: Option<DiskStats>,
    pub(crate) payload_bytes: Option<usize>,
    pub(crate) is_fresh_empty: bool,
}

impl PayloadTracker {
    pub(crate) fn new(was_fresh_empty: bool) -> Self {
        Self {
            stats: was_fresh_empty.then(DiskStats::default),
            payload_bytes: was_fresh_empty.then_some(0),
            is_fresh_empty: was_fresh_empty,
        }
    }

    #[inline]
    pub(crate) fn invalidate(&mut self) {
        *self = Self::default();
    }
}

const PAYLOAD_BYTES_SQL: &str = "SELECT COALESCE((SELECT SUM(LENGTH(canonical_blob)) FROM ir_programs), 0) + COALESCE((SELECT SUM(LENGTH(data)) FROM matrices), 0) + COALESCE((SELECT SUM(LENGTH(orbits_blob)) FROM supports), 0) + COALESCE((SELECT SUM(LENGTH(payload)) FROM summaries), 0) + COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM d0_entries), 0) + COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM hier_entries), 0)";

const FULL_STATS_SQL: &str = "SELECT (SELECT COUNT(*) FROM ir_programs), (SELECT COUNT(*) FROM matrices), (SELECT COUNT(*) FROM supports), (SELECT COUNT(*) FROM summaries), COALESCE((SELECT SUM(LENGTH(canonical_blob)) FROM ir_programs), 0) + COALESCE((SELECT SUM(LENGTH(data)) FROM matrices), 0) + COALESCE((SELECT SUM(LENGTH(orbits_blob)) FROM supports), 0) + COALESCE((SELECT SUM(LENGTH(payload)) FROM summaries), 0) + COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM d0_entries), 0) + COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM hier_entries), 0)";

const ENTRY_TOTALS_SQL: &str = "SELECT (SELECT COUNT(*) FROM supports), COALESCE((SELECT SUM(LENGTH(orbits_blob)) FROM supports), 0) + COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM d0_entries), 0) + COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM hier_entries), 0)";

pub(crate) fn query_payload_bytes_fast(
    conn: &Connection,
    pt: &mut PayloadTracker,
) -> Result<usize, StoreError> {
    if let Some(b) = pt.payload_bytes {
        return Ok(b);
    }
    let b: i64 = conn
        .prepare_cached(PAYLOAD_BYTES_SQL)?
        .query_row([], |r| r.get(0))?;
    let val = b.max(0) as usize;
    pt.payload_bytes = Some(val);
    Ok(val)
}

pub(crate) fn query_stats_fast(
    conn: &Connection,
    pt: &mut PayloadTracker,
) -> Result<DiskStats, StoreError> {
    if let Some(ds) = pt.stats {
        return Ok(ds);
    }
    let ds = conn.prepare_cached(FULL_STATS_SQL)?.query_row([], |r| {
        Ok(DiskStats {
            ir_rows: r.get::<_, i64>(0)?.max(0) as usize,
            matrix_rows: r.get::<_, i64>(1)?.max(0) as usize,
            support_rows: r.get::<_, i64>(2)?.max(0) as usize,
            summary_rows: r.get::<_, i64>(3)?.max(0) as usize,
            total_payload_bytes: r.get::<_, i64>(4)?.max(0) as usize,
        })
    })?;
    pt.stats = Some(ds);
    pt.payload_bytes = Some(ds.total_payload_bytes);
    Ok(ds)
}

macro_rules! delta_call {
    ($d:expr, $f:ident ( $($pre:expr,)* ), $di:expr, $ai:expr) => {
        if $d { $f($($pre,)* $di)? } else { $f($($pre,)* $ai)? }
    };
}

fn query_entry_totals(tx: &Transaction<'_>) -> Result<(i64, i64), StoreError> {
    tx.prepare_cached(ENTRY_TOTALS_SQL)?
        .query_row([], |r| Ok((r.get(1)?, r.get(0)?)))
        .map_err(Into::into)
}

fn count_existing_bytes<'a>(
    tx: &Transaction<'_>,
    sql: &str,
    keys: impl Iterator<Item = &'a [u8; 16]>,
) -> Result<(usize, i64), StoreError> {
    let mut q = tx.prepare_cached(sql)?;
    let (mut new_rows, mut existing_bytes) = (0usize, 0i64);
    for k in keys {
        match q
            .query_row([k.as_slice()], |r| r.get::<_, i64>(0))
            .optional()?
        {
            Some(old_len) => existing_bytes += old_len,
            None => new_rows += 1,
        }
    }
    Ok((new_rows, existing_bytes))
}

macro_rules! count_old {
    ($tx:expr, $delta:expr, $sql:expr, $d:expr, $a:expr) => {
        if $delta {
            count_existing_bytes($tx, $sql, $d)?
        } else {
            count_existing_bytes($tx, $sql, $a)?
        }
    };
}

fn tracked_upsert_nonempty(
    tx: &Transaction<'_>,
    now: i64,
    pool: &Pool,
    delta_only: bool,
    tracker: &mut EntryTracker,
    pt: &mut PayloadTracker,
) -> Result<DeltaSaveStats, StoreError> {
    let (ir_new, ir_old) = count_old!(
        tx,
        delta_only,
        "SELECT LENGTH(canonical_blob) FROM ir_programs WHERE ir_hash = ?1",
        pool.dirty_ir_hashes()
            .filter(|h| pool.get_ir(h).is_some())
            .map(|h| &h.0),
        pool.ir_entries().map(|(h, _)| &h.0)
    );
    let (mat_new, mat_old) = count_old!(
        tx,
        delta_only,
        "SELECT LENGTH(data) FROM matrices WHERE mat_hash = ?1",
        pool.dirty_matrix_hashes()
            .filter(|h| pool.get_matrix(h).is_some())
            .map(|h| &h.0),
        pool.matrix_entries().map(|(h, _)| &h.0)
    );
    let (sum_new, sum_old) = count_old!(
        tx,
        delta_only,
        "SELECT LENGTH(payload) FROM summaries WHERE ir_hash = ?1",
        pool.dirty_summary_hashes()
            .filter(|h| pool.get_summary(h).is_some())
            .map(|h| &h.0),
        pool.summary_entries().map(|(h, _)| &h.0)
    );

    let has_entry_writes = !delta_only
        || pool.dirty_support_hashes().next().is_some()
        || pool.dirty_power_plan_entries().next().is_some()
        || pool.dirty_power_product_entries().next().is_some()
        || pool.dirty_leaf_matrix_entries().next().is_some()
        || pool.dirty_guard_flow_entries().next().is_some()
        || pool.dirty_hier_entries().next().is_some();

    let (pre_bytes, pre_sups) = if has_entry_writes {
        query_entry_totals(tx)?
    } else {
        (0, 0)
    };
    let (stats, _ds, _r_hier, core_bytes) =
        write_pool_untracked(tx, now, pool, delta_only, tracker)?;
    let (entry_delta, sup_new) = if has_entry_writes {
        let (post_bytes, post_sups) = query_entry_totals(tx)?;
        (
            post_bytes - pre_bytes,
            (post_sups - pre_sups).max(0) as usize,
        )
    } else {
        (0, 0)
    };
    let byte_delta = core_bytes as i64 - (ir_old + mat_old + sum_old) + entry_delta;

    if let Some(cur) = pt.payload_bytes {
        pt.payload_bytes = Some((cur as i64 + byte_delta).max(0) as usize);
    }
    if let Some(mut ds) = pt.stats {
        ds.ir_rows += ir_new;
        ds.matrix_rows += mat_new;
        ds.support_rows += sup_new;
        ds.summary_rows += sum_new;
        ds.total_payload_bytes = (ds.total_payload_bytes as i64 + byte_delta).max(0) as usize;
        pt.stats = Some(ds);
    }
    Ok(stats)
}

fn write_pool_untracked(
    tx: &Transaction<'_>,
    now: i64,
    pool: &Pool,
    delta_only: bool,
    tracker: &mut EntryTracker,
) -> Result<(DeltaSaveStats, DiskStats, usize, usize), StoreError> {
    let (r_ir, b_ir) = delta_call!(
        delta_only,
        write_ir_rows(tx, now,),
        pool.dirty_ir_hashes()
            .filter_map(|h| pool.get_ir(h).map(|v| (h, v))),
        pool.ir_entries()
    );
    let (r_mat, b_mat) = delta_call!(
        delta_only,
        write_matrix_rows(tx, now,),
        pool.dirty_matrix_hashes()
            .filter_map(|h| pool.get_matrix(h).map(|v| (h, v))),
        pool.matrix_entries()
    );
    let (r_sum, b_sum) = delta_call!(
        delta_only,
        write_summary_rows(tx, now,),
        pool.dirty_summary_hashes()
            .filter_map(|h| pool.get_summary(h).map(|v| (h, v))),
        pool.summary_entries()
    );
    let r_link = delta_call!(
        delta_only,
        write_d0_link_rows(tx, now,),
        pool.dirty_d0_link_hashes()
            .filter_map(|h| pool.get_d0_link(h).map(|p| (h, p))),
        pool.d0_links()
    );
    let r_pid = delta_call!(
        delta_only,
        write_pid_index_rows(tx, now,),
        pool.dirty_pid_index_entries(),
        pool.pid_index_entries()
    );
    let r_rev = delta_call!(
        delta_only,
        write_reverse_pid_rows(tx, now,),
        pool.dirty_reverse_pid_entries(),
        pool.reverse_pid_entries()
    );
    let sup_s = delta_call!(
        delta_only,
        write_support_rows_incremental(tx, now, tracker,),
        pool.dirty_support_hashes()
            .filter_map(|h| pool.get_support(h).map(|s| (h, s))),
        pool.support_entries()
    );
    let pwr_s = if delta_only {
        write_power_rows(
            tx,
            now,
            tracker,
            pool.dirty_power_plan_entries(),
            pool.dirty_power_product_entries(),
        )?
    } else {
        write_power_rows(
            tx,
            now,
            tracker,
            pool.power_plan_entries(),
            pool.power_product_entries(),
        )?
    };
    let lg_s = if delta_only {
        write_leaf_and_guard_rows(
            tx,
            now,
            pool.dirty_leaf_matrix_entries(),
            pool.dirty_guard_flow_entries(),
        )?
    } else {
        write_leaf_and_guard_rows(
            tx,
            now,
            pool.leaf_matrix_entries(),
            pool.guard_flow_entries(),
        )?
    };
    let (r_hier, b_hier) = delta_call!(
        delta_only,
        write_hier_rows(tx, now,),
        pool.dirty_hier_entries(),
        pool.hier_entries()
    );
    let core_bytes = b_ir + b_mat + b_sum;
    let stats = DeltaSaveStats {
        total_rows: r_ir
            + r_mat
            + r_sum
            + r_link
            + r_pid
            + r_rev
            + sup_s.total_rows
            + pwr_s.total_rows
            + lg_s.total_rows
            + r_hier,
        d0_entry_rows: sup_s.d0_entry_rows + pwr_s.d0_entry_rows + lg_s.d0_entry_rows,
        written_bytes: core_bytes
            + sup_s.written_bytes
            + pwr_s.written_bytes
            + lg_s.written_bytes
            + b_hier,
    };
    let ds = DiskStats {
        ir_rows: r_ir,
        matrix_rows: r_mat,
        support_rows: sup_s.total_rows - sup_s.d0_entry_rows,
        summary_rows: r_sum,
        total_payload_bytes: stats.written_bytes,
    };
    Ok((stats, ds, r_hier, core_bytes))
}

/// Only an unpublished cache can be built without a disk journal. Publish the
/// completed v5 image with a no-replace link, never by overwriting another writer.
pub(crate) fn try_publish_new(
    path: &Path,
    pool: &mut Pool,
) -> Result<Option<(DeltaSaveStats, usize)>, StoreError> {
    use std::fs;
    use std::hash::{BuildHasher, RandomState};

    if path.as_os_str().is_empty()
        || path == Path::new(":memory:")
        || path.as_os_str().as_encoded_bytes().starts_with(b"file:")
        || path.try_exists().unwrap_or(true)
    {
        return Ok(None);
    }
    for suffix in ["-wal", "-shm", "-journal"] {
        let mut name = path.as_os_str().to_owned();
        name.push(suffix);
        if Path::new(&name).try_exists().unwrap_or(true) {
            return Ok(None);
        }
    }

    struct Staged(PathBuf);
    impl Drop for Staged {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }
    let id = RandomState::new().hash_one(path);
    let tmp = path.with_file_name(format!(".blind-{id:016x}.tmp"));
    let Ok(file) = fs::File::create_new(&tmp) else {
        return Ok(None);
    };
    let stage = Staged(tmp);
    let mut file = file;
    let stats = pool.stats();
    let compact = if stats.max_ram_bytes.saturating_sub(stats.tracked_bytes) >= 512 * 1024
        && stats.tracked_bytes <= 1024 * 1024
    {
        compact_snapshot(&mut file, pool)?
    } else {
        None
    };
    drop(file);
    let (stats, bytes) = if let Some(result) = compact {
        result
    } else {
        let mut conn = Connection::open_with_flags(
            &stage.0,
            OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )?;
        conn.execute_batch("PRAGMA locking_mode=EXCLUSIVE; PRAGMA page_size=2048; PRAGMA synchronous=OFF; PRAGMA journal_mode=MEMORY; PRAGMA temp_store=MEMORY;")?;
        let result = build_snapshot(&mut conn, pool)?;
        conn.pragma_update(None, "journal_mode", "WAL")?;
        conn.close().map_err(|(_, e)| e)?;
        result
    };
    // If links are unavailable or another writer won, retry through SQLite.
    if fs::hard_link(&stage.0, path).is_err() {
        return Ok(None);
    }
    pool.clear_dirty();
    pool.note_disk_save(stats.total_rows as u64);
    Ok(Some((stats, bytes)))
}

fn build_snapshot(
    conn: &mut Connection,
    pool: &Pool,
) -> Result<(DeltaSaveStats, usize), StoreError> {
    let tx = conn.transaction()?;
    create_v5_tables(&tx)?;
    tx.pragma_update(None, "user_version", SCHEMA_VERSION)?;
    let mut snapshot = EntryTracker::for_snapshot();
    let (stats, _, hier, _) = write_pool_untracked(&tx, unix_now(), pool, true, &mut snapshot)?;
    tx.commit()?;
    let bytes = if hier == 0 {
        stats.written_bytes
    } else {
        query_payload_bytes_fast(conn, &mut PayloadTracker::default())?
    };
    Ok((stats, bytes))
}

/// A private memdb exposes its contiguous image to SQLite's serializer. Limit
/// it to 128 KiB and fall back to file-backed construction on larger snapshots.
fn compact_snapshot(
    file: &mut std::fs::File,
    pool: &Pool,
) -> Result<Option<(DeltaSaveStats, usize)>, StoreError> {
    use std::io::Write;
    let Ok(mut conn) = Connection::open_with_flags_and_vfs("blind", OpenFlags::default(), "memdb")
    else {
        return Ok(None);
    };
    conn.execute_batch("PRAGMA page_size=2048; PRAGMA max_page_count=64;")?;
    let result = match build_snapshot(&mut conn, pool) {
        Err(StoreError::Sqlite(e))
            if e.sqlite_error_code() == Some(rusqlite::ErrorCode::DiskFull) =>
        {
            return Ok(None)
        }
        other => other?,
    };
    let image = conn.serialize(rusqlite::DatabaseName::Main)?;
    // SQLite's in-memory VFS cannot enter WAL mode. For a closed snapshot
    // without journal frames, sqlite3BtreeSetVersion sets the two file format
    // bytes at offsets 18 and 19. Never edit an existing database.
    if image.len() < 100 || &image[..16] != b"SQLite format 3\0" || image[18..20] != [1, 1] {
        return Ok(None);
    }
    let mut header = [0; 20];
    header[..18].copy_from_slice(&image[..18]);
    header[18..].fill(2);
    file.write_all(&header)
        .and_then(|_| file.write_all(&image[20..]))
        .map_err(|e| StoreError::Decode(format!("snapshot write failed: {e}")))?;
    Ok(Some(result))
}

#[test]
fn compact_image_is_complete_or_file_remains_empty() {
    use blind_bigint::Nat;
    use blind_core::pool::Limits;
    let path = std::env::temp_dir().join(format!(
        "blind_compact_{}_{}.tmp",
        std::process::id(),
        unix_now()
    ));
    let mut pool = Pool::default();
    let mut file = std::fs::File::create_new(&path).unwrap();
    // Use the compact builder explicitly so a silent fallback cannot pass this test.
    for i in 1..=2000 {
        pool.analyze(&Nat::from_u64(i), &Limits::l0(), None)
            .unwrap();
    }
    assert!(compact_snapshot(&mut file, &pool).unwrap().is_none());
    assert_eq!(file.metadata().unwrap().len(), 0);
    assert!(pool.has_dirty());
    let mut small = Pool::default();
    small
        .analyze(&Nat::from_u64(7), &Limits::l0(), None)
        .unwrap();
    let (_, bytes) = compact_snapshot(&mut file, &small).unwrap().unwrap();
    assert!(small.has_dirty());
    drop(file);
    {
        let conn = Connection::open(&path).unwrap();
        assert_eq!(
            conn.pragma_query_value(None, "journal_mode", |r| r.get::<_, String>(0))
                .unwrap(),
            "wal"
        );
        assert_eq!(
            conn.pragma_query_value(None, "quick_check", |r| r.get::<_, String>(0))
                .unwrap(),
            "ok"
        );
        assert_eq!(
            query_payload_bytes_fast(&conn, &mut PayloadTracker::default()).unwrap(),
            bytes
        );
    }
    std::fs::remove_file(path).unwrap();
}

/// SQLite synchronizes a restarted WAL header to avoid mixing old and new
/// frames. Only a physically empty WAL has no old frames. Seed it with the
/// unchanged schema version, never with pool data. Check again under the write
/// lock. All facts and any checkpoint on a reused WAL keep their normal sync.
pub(crate) fn prime_empty_wal(conn: &mut Connection) -> Result<(), StoreError> {
    let Some(path) = conn.path().filter(|s| !s.is_empty()) else {
        return Ok(());
    };
    let wal = wal_path_for(Path::new(path));
    let empty = || std::fs::metadata(&wal).is_ok_and(|m| m.len() == 0);
    if !empty() {
        return Ok(());
    }
    conn.pragma_update(None, "synchronous", "OFF")?;
    let result = (|| -> rusqlite::Result<()> {
        let tx = conn.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        if empty()
            && tx.pragma_query_value(None, "journal_mode", |r| r.get::<_, String>(0))? == "wal"
            && tx.pragma_query_value(None, "user_version", |r| r.get::<_, u32>(0))?
                == SCHEMA_VERSION
        {
            tx.pragma_update(None, "user_version", SCHEMA_VERSION)?;
            tx.commit()?;
        }
        Ok(())
    })();
    conn.pragma_update(None, "synchronous", "NORMAL")?;
    Ok(result?)
}

/// Batched save inside a single transaction using the connection's configured sync mode.
pub(crate) fn save_pool_fast(
    conn: &mut Connection,
    tracker: &mut EntryTracker,
    pt: &mut PayloadTracker,
    pool: &mut Pool,
    delta_only: bool,
) -> Result<DeltaSaveStats, StoreError> {
    let now = unix_now();
    let tx = conn.transaction()?;

    // Case 1: Non-empty DB with warm PayloadTracker -> exact incremental tracking!
    if !pt.is_fresh_empty && (pt.payload_bytes.is_some() || pt.stats.is_some()) {
        let stats = tracked_upsert_nonempty(&tx, now, pool, delta_only, tracker, pt)?;
        tx.commit()?;
        pool.clear_dirty();
        pool.note_disk_save(stats.total_rows as u64);
        return Ok(stats);
    }

    // Case 2: Brand-new empty DB OR cold-opened existing DB (zero pre-existence queries!).
    let (stats, ds, r_hier, _) = write_pool_untracked(&tx, now, pool, delta_only, tracker)?;
    if pt.is_fresh_empty {
        if r_hier == 0 {
            pt.stats = Some(ds);
            pt.payload_bytes = Some(stats.written_bytes);
        } else {
            pt.invalidate();
        }
        pt.is_fresh_empty = false;
    } else {
        pt.invalidate();
    }

    tx.commit()?;
    pool.clear_dirty();
    pool.note_disk_save(stats.total_rows as u64);
    Ok(stats)
}

fn scan_table(
    tx: &Transaction<'_>,
    ordered: bool,
    plain: &str,
    mut f: impl FnMut(&rusqlite::Row<'_>) -> Result<bool, StoreError>,
) -> Result<usize, StoreError> {
    let owned;
    let sql = if ordered {
        owned = format!("{plain} ORDER BY updated_at DESC");
        owned.as_str()
    } else {
        plain
    };
    let mut stmt = tx.prepare_cached(sql)?;
    let mut rows = stmt.query([])?;
    let mut n = 0usize;
    while let Some(row) = rows.next()? {
        if f(row)? {
            n += 1;
        }
    }
    Ok(n)
}

fn load_indexes(
    tx: &Transaction<'_>,
    pool: &mut Pool,
    need_order: bool,
    resident_only: bool,
) -> Result<usize, StoreError> {
    let mut loaded = 0;
    loaded += scan_table(
        tx,
        need_order,
        "SELECT pid_dec, limits_key, ir_hash FROM pid_index",
        |row| {
            let ih = IrHash(read_hash16(row.get_ref(2)?.as_blob()?, "ir hash")?);
            if resident_only && pool.get_ir(&ih).is_none() {
                return Ok(false);
            }
            let pid =
                Nat::from_decimal_str(row.get_ref(0)?.as_str()?).map_err(StoreError::Decode)?;
            let limits = decode_limits(row.get_ref(1)?.as_blob()?)?;
            pool.insert_loaded_pid_index(pid, limits, ih);
            Ok(true)
        },
    )?;

    loaded += scan_table(
        tx,
        need_order,
        "SELECT kind, hash, min_pid_dec FROM reverse_pids",
        |row| {
            let kind: i64 = row.get(0)?;
            let hash = read_hash16(row.get_ref(1)?.as_blob()?, "reverse_pids hash")?;
            let pid =
                Nat::from_decimal_str(row.get_ref(2)?.as_str()?).map_err(StoreError::Decode)?;
            if let Ok(k) = u8::try_from(kind) {
                pool.insert_loaded_reverse_pid(k, hash, pid);
                return Ok(true);
            }
            Ok(false)
        },
    )?;

    Ok(loaded)
}

/// Under pressure sort only bounded keys, never canonical blobs. One extra key
/// detects overflow even if every resident IR is already in this snapshot.
fn load_irs(
    tx: &Transaction<'_>,
    pool: &mut Pool,
    recent: bool,
) -> Result<(usize, bool), StoreError> {
    let sql = if recent {
        "SELECT i.canonical_blob FROM
           (SELECT ir_hash FROM ir_programs ORDER BY updated_at DESC LIMIT ?1) AS recent
         CROSS JOIN ir_programs AS i USING (ir_hash)"
    } else {
        "SELECT canonical_blob FROM ir_programs"
    };
    let mut stmt = tx.prepare_cached(sql)?;
    let mut free = pool.remaining_cache_bytes();
    let mut rows = if recent {
        let limit = free / size_of::<blind_ir::RegionIr>() + pool.stats().ir_entries + 1;
        stmt.query([limit as i64])?
    } else {
        stmt.query([])?
    };
    let mut pending = Vec::new();
    let mut loaded = 0;
    let mut partial = false;
    while let Some(row) = rows.next()? {
        let ir = decode_region(row.get_ref(0)?.as_blob()?).map_err(StoreError::Decode)?;
        let bytes = ir.approx_bytes();
        if bytes > free && pool.get_ir(&ir.ir_hash).is_none() {
            partial = true;
            // A single oversized root need not block all smaller programs.
            if loaded == 0 && free >= size_of::<blind_ir::RegionIr>() {
                continue;
            }
            break;
        }
        if recent {
            if pool.get_ir(&ir.ir_hash).is_none() {
                free -= bytes;
                pending.push(ir);
            }
        } else {
            pool.insert_loaded_ir(ir);
            free = pool.remaining_cache_bytes();
        }
        loaded += 1;
    }
    // Insert oldest first so the next LRU eviction spares the newest IR.
    for ir in pending.into_iter().rev() {
        pool.insert_loaded_ir(ir);
    }
    Ok((loaded, partial))
}

/// Read one WAL snapshot. A partial warm-up admits resident aliases and all
/// reverse minima, then stops before auxiliary caches could evict those IRs.
pub(crate) fn load_into_pool_fast(
    conn: &Connection,
    mut tracker: Option<&mut EntryTracker>,
    pool: &mut Pool,
) -> Result<usize, StoreError> {
    let tx = conn.unchecked_transaction()?;
    let page_cnt: i64 = tx.pragma_query_value(None, "page_count", |r| r.get(0))?;
    let page_sz: i64 = tx.pragma_query_value(None, "page_size", |r| r.get(0))?;
    let db_bytes = page_cnt.max(0).saturating_mul(page_sz.max(0)) as usize;
    let need_order = db_bytes.saturating_mul(2) >= pool.config().max_ram_bytes;
    // Page size only predicts whether to prioritize recent keys. Admission
    // always checks the decoded size, even for unusually compact snapshots.
    let pressure = db_bytes.saturating_mul(4) >= pool.remaining_cache_bytes();
    let (mut loaded, partial) = load_irs(&tx, pool, pressure)?;
    if partial || pool.remaining_cache_bytes() == 0 {
        loaded += load_indexes(&tx, pool, false, true)?;
        tx.commit()?;
        pool.enforce_budget();
        return Ok(loaded);
    }

    loaded += scan_table(
        &tx,
        need_order,
        "SELECT rows, cols, codec, data FROM matrices",
        |row| {
            let (r, c, codec): (i64, i64, i64) = (row.get(0)?, row.get(1)?, row.get(2)?);
            let mat = decode_matrix(
                r as usize,
                c as usize,
                codec as u8,
                row.get_ref(3)?.as_blob()?,
            )
            .map_err(StoreError::Decode)?;
            if mat.approx_bytes() > pool.remaining_cache_bytes() {
                return Ok(false);
            }
            pool.insert_loaded_matrix(mat);
            Ok(true)
        },
    )?;

    // Batch-load all support orbit (slot 5) and first_zero (slot 6) entries in ONE scan.
    type SupEntries = (
        Vec<(blind_core::d0::MaskKey, blind_core::d0::SupportNode)>,
        Vec<(
            blind_core::d0::MaskKey,
            usize,
            blind_core::StopResult,
            Vec<u8>,
        )>,
    );
    let mut by_owner: FxHashMap<[u8; 16], SupEntries> = FxHashMap::default();
    scan_table(
        &tx,
        false,
        "SELECT owner, slot, entry_key, value FROM d0_entries WHERE slot IN (5, 6)",
        |row| {
            let owner_b = row.get_ref(0)?.as_blob()?;
            if owner_b.len() != 16 {
                return Ok(false);
            }
            let mut oh = [0u8; 16];
            oh.copy_from_slice(owner_b);
            let slot: i64 = row.get(1)?;
            let (kb, vb) = (row.get_ref(2)?.as_blob()?, row.get_ref(3)?.as_blob()?);
            let entry = by_owner.entry(oh).or_default();
            if slot == SLOT_SUPPORT_ORBIT {
                entry.0.push((
                    decode_mask(kb).map_err(StoreError::Decode)?,
                    decode_orbit_node(vb).map_err(StoreError::Decode)?,
                ));
            } else if slot == SLOT_FIRST_ZERO {
                let (mask, sv) = decode_first_zero_key(kb).map_err(StoreError::Decode)?;
                let res = decode_stop_result(vb).map_err(StoreError::Decode)?;
                entry.1.push((
                    mask,
                    sv,
                    res,
                    if tracker.is_some() {
                        vb.to_vec()
                    } else {
                        Vec::new()
                    },
                ));
            }
            Ok(false)
        },
    )?;

    loaded += scan_table(
        &tx,
        need_order,
        "SELECT sup_hash, orbits_blob FROM supports",
        |row| {
            let sh = SupportHash(read_hash16(row.get_ref(0)?.as_blob()?, "support hash")?);
            let mut sg: SupportGraph =
                decode_support(sh, row.get_ref(1)?.as_blob()?).map_err(StoreError::Decode)?;
            let mut first_zeros = Vec::new();
            if let Some((orbits, fzs)) = by_owner.remove(&sh.0) {
                sg.nodes.extend(orbits);
                reconstruct_support_cycles(&mut sg)?;
                for (mask, sv, res, vb) in fzs {
                    if tracker.is_some() {
                        first_zeros.push((mask.clone(), sv, vb));
                    }
                    sg.insert_loaded_first_zero(mask, sv, res);
                }
            }
            if sg.approx_bytes() > pool.remaining_cache_bytes() {
                return Ok(false);
            }
            if let Some(t) = tracker.as_deref_mut() {
                for (mask, sv, vb) in first_zeros {
                    t.record_loaded_first_zero(sh.0, mask, sv, vb);
                }
                t.record_loaded_support(sh, &sg);
            }
            pool.insert_loaded_support(sg);
            Ok(true)
        },
    )?;

    loaded += scan_table(
        &tx,
        need_order,
        "SELECT ir_hash, kind, payload FROM summaries",
        |row| {
            let ih = read_hash16(row.get_ref(0)?.as_blob()?, "ir hash")?;
            let kind: i64 = row.get(1)?;
            let summary = decode_summary(kind as u8, row.get_ref(2)?.as_blob()?)
                .map_err(StoreError::Decode)?;
            if summary.approx_bytes() > pool.remaining_cache_bytes() {
                return Ok(false);
            }
            pool.insert_loaded_summary(IrHash(ih), summary);
            Ok(true)
        },
    )?;

    loaded += scan_table(
        &tx,
        need_order,
        "SELECT ir_hash, mat_hash, sup_hash FROM d0_links",
        |row| {
            let ih = read_hash16(row.get_ref(0)?.as_blob()?, "ir hash")?;
            let mh = read_hash16(row.get_ref(1)?.as_blob()?, "matrix hash")?;
            let sh = read_hash16(row.get_ref(2)?.as_blob()?, "support hash")?;
            pool.insert_loaded_d0_link(IrHash(ih), MatrixHash(mh), SupportHash(sh));
            Ok(true)
        },
    )?;

    loaded += load_indexes(&tx, pool, need_order, false)?;
    loaded += load_all_power_entries(&tx, pool, tracker)?;
    loaded += load_all_slot80(&tx, pool)?;
    loaded += load_all_hier_entries(&tx, pool)?;
    tx.commit()?;
    pool.enforce_budget();
    Ok(loaded)
}
