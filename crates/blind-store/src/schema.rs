use blind_bigint::Nat;
use blind_core::d0::{MatrixHash, NatMatrix, SupportHash};
use blind_core::hierarchy::summary::ChildSummary;
use blind_core::pool::Limits;
use blind_ir::{IrHash, RegionIr};
use rusqlite::{params, Connection, Result, Transaction};
use std::sync::Arc;

use crate::codec_bin::{encode_matrix, encode_region, encode_summary};
use crate::StoreError;

pub const SCHEMA_VERSION: u32 = 5;

/// SQLite WAL durability mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SyncMode {
    /// `PRAGMA synchronous = NORMAL` (fast WAL, safe against process crash).
    #[default]
    Normal,
    /// `PRAGMA synchronous = FULL` (fsync on every WAL transaction commit).
    Full,
}

impl SyncMode {
    #[must_use]
    pub const fn as_pragma(self) -> &'static str {
        match self {
            Self::Normal => "NORMAL",
            Self::Full => "FULL",
        }
    }
}

pub fn initialize_schema(conn: &Connection) -> Result<()> {
    initialize_schema_with_sync(conn, SyncMode::Normal)
}

pub fn initialize_schema_with_sync(conn: &Connection, sync_mode: SyncMode) -> Result<()> {
    conn.pragma_update(None, "busy_timeout", 5000)?;
    let journal_mode: String = conn.pragma_query_value(None, "journal_mode", |row| row.get(0))?;
    if !journal_mode.eq_ignore_ascii_case("wal") {
        conn.pragma_update(None, "journal_mode", "WAL")?;
    }
    conn.pragma_update(None, "synchronous", sync_mode.as_pragma())?;
    conn.pragma_update(None, "temp_store", "MEMORY")?;

    let current_ver: u32 = conn.pragma_query_value(None, "user_version", |row| row.get(0))?;
    if current_ver == SCHEMA_VERSION {
        return Ok(());
    }
    if current_ver != 0 {
        return Err(rusqlite::Error::FromSqlConversionFailure(
            0,
            rusqlite::types::Type::Integer,
            Box::new(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "unsupported blind-store schema version {current_ver} (expected {SCHEMA_VERSION}); delete or rebuild the stale cache"
                ),
            )),
        ));
    }

    let tx = conn.unchecked_transaction()?;
    create_v5_tables(&tx)?;
    tx.pragma_update(None, "user_version", SCHEMA_VERSION)?;
    tx.commit()?;
    Ok(())
}

pub(crate) fn create_v5_tables(tx: &Transaction<'_>) -> Result<()> {
    tx.execute_batch(
        "
        CREATE TABLE IF NOT EXISTS ir_programs (
            ir_hash BLOB PRIMARY KEY,
            width INTEGER NOT NULL,
            depth INTEGER NOT NULL,
            canonical_blob BLOB NOT NULL,
            updated_at INTEGER NOT NULL
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS matrices (
            mat_hash BLOB PRIMARY KEY,
            rows INTEGER NOT NULL,
            cols INTEGER NOT NULL,
            codec INTEGER NOT NULL,
            data BLOB NOT NULL,
            updated_at INTEGER NOT NULL
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS supports (
            sup_hash BLOB PRIMARY KEY,
            width INTEGER NOT NULL,
            orbits_blob BLOB NOT NULL,
            updated_at INTEGER NOT NULL
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS summaries (
            ir_hash BLOB PRIMARY KEY,
            kind INTEGER NOT NULL,
            payload BLOB NOT NULL,
            updated_at INTEGER NOT NULL
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS d0_links (
            ir_hash BLOB PRIMARY KEY,
            mat_hash BLOB NOT NULL,
            sup_hash BLOB NOT NULL,
            updated_at INTEGER NOT NULL
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS pid_index (
            pid_dec TEXT NOT NULL,
            limits_key BLOB NOT NULL,
            ir_hash BLOB NOT NULL,
            updated_at INTEGER NOT NULL,
            PRIMARY KEY (pid_dec, limits_key)
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS reverse_pids (
            kind INTEGER NOT NULL,
            hash BLOB NOT NULL,
            min_pid_dec TEXT NOT NULL,
            updated_at INTEGER NOT NULL,
            PRIMARY KEY (kind, hash)
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS d0_entries (
            owner BLOB NOT NULL,
            slot INTEGER NOT NULL,
            entry_key BLOB NOT NULL,
            value BLOB NOT NULL,
            updated_at INTEGER NOT NULL,
            PRIMARY KEY (owner, slot, entry_key)
        ) WITHOUT ROWID;

        CREATE TABLE IF NOT EXISTS hier_entries (
            ir_hash BLOB NOT NULL,
            slot INTEGER NOT NULL,
            entry_key BLOB NOT NULL,
            value BLOB NOT NULL,
            updated_at INTEGER NOT NULL,
            PRIMARY KEY (ir_hash, slot, entry_key)
        ) WITHOUT ROWID;
        ",
    )
}

fn write_opt_u64(dst: &mut [u8], val: Option<u64>) {
    match val {
        Some(v) => {
            dst[0] = 1;
            dst[1..9].copy_from_slice(&v.to_le_bytes());
        }
        None => {
            dst[0] = 0;
            dst[1..9].fill(0);
        }
    }
}

fn read_opt_u64(src: &[u8]) -> Result<Option<u64>, crate::StoreError> {
    match src[0] {
        0 => Ok(None),
        1 => {
            let mut buf = [0u8; 8];
            buf.copy_from_slice(&src[1..9]);
            Ok(Some(u64::from_le_bytes(buf)))
        }
        _ => Err(crate::StoreError::Decode("invalid limits_key tag".into())),
    }
}

pub(crate) fn encode_limits(limits: &Limits) -> [u8; 36] {
    let mut out = [0u8; 36];
    write_opt_u64(&mut out[0..9], limits.max_depth);
    write_opt_u64(&mut out[9..18], limits.max_deltas);
    write_opt_u64(&mut out[18..27], limits.max_variables);
    write_opt_u64(&mut out[27..36], limits.max_children);
    out
}

pub(crate) fn decode_limits(bytes: &[u8]) -> std::result::Result<Limits, crate::StoreError> {
    if bytes.len() != 36 {
        return Err(crate::StoreError::Decode(
            "invalid limits_key length".into(),
        ));
    }
    let limits = Limits {
        max_depth: read_opt_u64(&bytes[0..9])?,
        max_deltas: read_opt_u64(&bytes[9..18])?,
        max_variables: read_opt_u64(&bytes[18..27])?,
        max_children: read_opt_u64(&bytes[27..36])?,
    };
    limits
        .validate()
        .map_err(|e| crate::StoreError::Decode(e.to_string()))?;
    Ok(limits)
}

pub(crate) fn write_ir_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (&'a IrHash, &'a Arc<RegionIr>)>,
) -> std::result::Result<(usize, usize), StoreError> {
    let mut stmt = tx.prepare_cached(
        "INSERT INTO ir_programs (ir_hash, width, depth, canonical_blob, updated_at)
         VALUES (?1, ?2, ?3, ?4, ?5)
         ON CONFLICT(ir_hash) DO UPDATE SET updated_at = excluded.updated_at",
    )?;
    let (mut written, mut bytes) = (0usize, 0usize);
    for (h, ir) in items {
        let blob = encode_region(ir);
        bytes += blob.len();
        stmt.execute(params![
            h.0.as_slice(),
            ir.width as i64,
            ir.depth as i64,
            blob,
            now
        ])?;
        written += 1;
    }
    Ok((written, bytes))
}

pub(crate) fn write_matrix_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (&'a MatrixHash, &'a Arc<NatMatrix>)>,
) -> std::result::Result<(usize, usize), StoreError> {
    let mut stmt = tx.prepare_cached(
        "INSERT INTO matrices (mat_hash, rows, cols, codec, data, updated_at)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6)
         ON CONFLICT(mat_hash) DO UPDATE SET updated_at = excluded.updated_at",
    )?;
    let (mut written, mut bytes) = (0usize, 0usize);
    for (h, mat) in items {
        let (codec, data) = encode_matrix(mat);
        bytes += data.len();
        stmt.execute(params![
            h.0.as_slice(),
            mat.rows as i64,
            mat.cols as i64,
            i64::from(codec),
            data,
            now
        ])?;
        written += 1;
    }
    Ok((written, bytes))
}

pub(crate) fn write_summary_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (&'a IrHash, &'a ChildSummary)>,
) -> std::result::Result<(usize, usize), StoreError> {
    let mut items = items.peekable();
    if items.peek().is_none() {
        return Ok((0, 0));
    }
    let mut stmt = tx.prepare_cached(
        "INSERT INTO summaries (ir_hash, kind, payload, updated_at)
         VALUES (?1, ?2, ?3, ?4)
         ON CONFLICT(ir_hash) DO UPDATE SET payload = excluded.payload, updated_at = excluded.updated_at",
    )?;
    let (mut written, mut bytes) = (0usize, 0usize);
    for (h, sum) in items {
        let (kind, payload) = encode_summary(sum);
        bytes += payload.len();
        stmt.execute(params![h.0.as_slice(), i64::from(kind), payload, now])?;
        written += 1;
    }
    Ok((written, bytes))
}

pub(crate) fn write_d0_link_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (&'a IrHash, &'a (MatrixHash, SupportHash))>,
) -> std::result::Result<usize, StoreError> {
    let mut stmt = tx.prepare_cached(
        "INSERT INTO d0_links (ir_hash, mat_hash, sup_hash, updated_at)
         VALUES (?1, ?2, ?3, ?4)
         ON CONFLICT(ir_hash) DO UPDATE SET mat_hash = excluded.mat_hash, sup_hash = excluded.sup_hash, updated_at = excluded.updated_at",
    )?;
    let mut written = 0usize;
    for (ih, (mh, sh)) in items {
        stmt.execute(params![
            ih.0.as_slice(),
            mh.0.as_slice(),
            sh.0.as_slice(),
            now
        ])?;
        written += 1;
    }
    Ok(written)
}

pub(crate) fn write_pid_index_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (&'a (Nat, Limits), &'a IrHash)>,
) -> std::result::Result<usize, StoreError> {
    let mut stmt = tx.prepare_cached(
        "INSERT INTO pid_index (pid_dec, limits_key, ir_hash, updated_at)
         VALUES (?1, ?2, ?3, ?4)
         ON CONFLICT(pid_dec, limits_key) DO UPDATE SET ir_hash = excluded.ir_hash, updated_at = excluded.updated_at",
    )?;
    let mut written = 0usize;
    for ((pid, limits), ih) in items {
        let pid_dec = pid.to_decimal_string();
        let limits_key = encode_limits(limits);
        stmt.execute(params![
            pid_dec,
            limits_key.as_slice(),
            ih.0.as_slice(),
            now
        ])?;
        written += 1;
    }
    Ok(written)
}

pub(crate) fn write_reverse_pid_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (u8, [u8; 16], &'a Nat)>,
) -> std::result::Result<usize, StoreError> {
    let mut stmt = tx.prepare_cached(
        "INSERT INTO reverse_pids (kind, hash, min_pid_dec, updated_at) VALUES (?1, ?2, ?3, ?4)
         ON CONFLICT(kind, hash) DO UPDATE SET min_pid_dec = CASE
             WHEN LENGTH(excluded.min_pid_dec) < LENGTH(reverse_pids.min_pid_dec)
               OR (LENGTH(excluded.min_pid_dec) = LENGTH(reverse_pids.min_pid_dec)
                   AND excluded.min_pid_dec < reverse_pids.min_pid_dec)
             THEN excluded.min_pid_dec ELSE reverse_pids.min_pid_dec END,
             updated_at = excluded.updated_at",
    )?;
    let mut written = 0usize;
    for (kind, hash, pid) in items {
        stmt.execute(params![
            i64::from(kind),
            hash.as_slice(),
            pid.to_decimal_string(),
            now
        ])?;
        written += 1;
    }
    Ok(written)
}
