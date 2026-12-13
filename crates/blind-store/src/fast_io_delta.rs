use blind_core::Pool;
use rusqlite::{Connection, OpenFlags, OptionalExtension, Transaction};
use std::path::{Path, PathBuf};

use super::{query_payload_bytes_fast, wal_path_for, PayloadTracker, ENTRY_TOTALS_SQL};
use crate::entries::{
    write_leaf_and_guard_rows, write_support_rows_incremental, DeltaSaveStats, EntryTracker,
};
use crate::power_hier::{write_hier_rows, write_power_rows};
use crate::schema::{
    create_v5_tables, write_d0_link_rows, write_ir_rows, write_matrix_rows, write_pid_index_rows,
    write_reverse_pid_rows, write_summary_rows, SCHEMA_VERSION,
};
use crate::{unix_now, DiskStats, StoreError};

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
