use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::Pool;
use blind_store::{DiskStore, SyncMode, SCHEMA_VERSION};
use rusqlite::Connection;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static W24_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDb {
    path: PathBuf,
}

impl TempDb {
    fn new(tag: &str) -> Self {
        let seq = W24_SEQ.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("blind_w24_{tag}_{seq}_{stamp}.sqlite"));
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn wal_path(&self) -> PathBuf {
        PathBuf::from(format!("{}-wal", self.path.display()))
    }
}

impl Drop for TempDb {
    fn drop(&mut self) {
        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", self.path.display()));
        }
    }
}

fn cook_l0_range(pool: &mut Pool, range: std::ops::RangeInclusive<u64>) {
    let lim = Limits::l0();
    for p in range {
        let ir = pool.analyze(&Nat::from_u64(p), &lim, None).unwrap();
        let state = vec![Nat::from_u64(2); ir.width];
        let _ = pool
            .evaluate(&ir, &state, &Nat::from_u64(20), None)
            .unwrap();
    }
}

#[test]
fn normal_mode_no_ckpt_on_close_and_readonly_active_wal_roundtrip() {
    let db = TempDb::new("no_ckpt_ro");
    let lim = Limits::l0();

    // 1. Seed 50 PIDs via one-shot cold save (creates main .sqlite in WAL mode).
    {
        let mut pool = Pool::default();
        cook_l0_range(&mut pool, 1..=50);
        let (stats, _) =
            DiskStore::save_pool_delta_to_path(db.path(), SyncMode::Normal, &mut pool).unwrap();
        assert!(stats.total_rows >= 50);
    }

    // 2. Incremental delta save of 10 new PIDs under SyncMode::Normal:
    //    NO_CKPT_ON_CLOSE leaves active -wal on disk (< 4 MiB) instead of blocking ~9ms on close.
    let expected_55;
    {
        let mut pool = Pool::default();
        let ro = DiskStore::open_readonly(db.path()).unwrap();
        assert!(ro.load_into_pool(&mut pool).unwrap() >= 50);
        drop(ro);

        cook_l0_range(&mut pool, 51..=60);
        let ir55 = pool.analyze(&Nat::from_u64(55), &lim, None).unwrap();
        expected_55 = pool
            .evaluate(
                &ir55,
                &vec![Nat::from_u64(2); ir55.width],
                &Nat::from_u64(20),
                None,
            )
            .unwrap();

        let (delta, _) =
            DiskStore::save_pool_delta_to_path(db.path(), SyncMode::Normal, &mut pool).unwrap();
        assert!(delta.total_rows >= 10);
    }

    // Active -wal file should still exist and be non-empty because close skipped checkpoint!
    let wal_len_after_save = std::fs::metadata(db.wal_path())
        .expect("expected active -wal after SyncMode::Normal incremental save")
        .len();
    assert!(wal_len_after_save > 0, "expected uncheckpointed WAL frames");

    // 3. Read back via open_readonly while -wal is active on disk:
    //    must read all 60 PIDs cleanly AND must NOT checkpoint/unlink -wal on close!
    {
        let ro = DiskStore::open_readonly(db.path()).unwrap();
        assert_eq!(ro.schema_version().unwrap(), SCHEMA_VERSION);
        let mut pool2 = Pool::default();
        let loaded = ro.load_into_pool(&mut pool2).unwrap();
        assert!(loaded >= 60, "expected >= 60 loaded rows, got {loaded}");
        let ir55 = pool2.analyze(&Nat::from_u64(55), &lim, None).unwrap();
        let got55 = pool2
            .evaluate(
                &ir55,
                &vec![Nat::from_u64(2); ir55.width],
                &Nat::from_u64(20),
                None,
            )
            .unwrap();
        assert_eq!(got55, expected_55);
        assert_eq!(pool2.stats().ir_misses, 0);
    }
    let wal_len_after_ro = std::fs::metadata(db.wal_path())
        .expect("readonly close must not unlink active -wal")
        .len();
    assert_eq!(wal_len_after_ro, wal_len_after_save);

    // 4. Selective read via open_readonly + load_selected also sees uncheckpointed WAL rows.
    {
        let ro = DiskStore::open_readonly(db.path()).unwrap();
        let mut pool3 = Pool::default();
        let ls = ro
            .load_selected(&mut pool3, &[(Nat::from_u64(55), lim)])
            .unwrap();
        assert_eq!(ls.matched_pids, 1);
        let ir55 = pool3.analyze(&Nat::from_u64(55), &lim, None).unwrap();
        assert_eq!(pool3.stats().ir_misses, 0);
        let got55 = pool3
            .evaluate(
                &ir55,
                &vec![Nat::from_u64(2); ir55.width],
                &Nat::from_u64(20),
                None,
            )
            .unwrap();
        assert_eq!(got55, expected_55);
    }
}

#[test]
fn sync_mode_full_preserves_close_checkpoint_durability() {
    let db = TempDb::new("full_sync_durability");
    {
        let mut pool = Pool::default();
        cook_l0_range(&mut pool, 1..=20);
        let mut st = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        assert_eq!(st.sync_mode().unwrap(), SyncMode::Full);
        assert!(st.save_pool_delta(&mut pool).unwrap() >= 20);
        // Drop triggers normal SQLite close checkpoint under SyncMode::Full.
    }
    // Under SyncMode::Full, closing the sole connection checkpoints & removes/truncates -wal.
    let wal_len = std::fs::metadata(db.wal_path()).map_or(0, |m| m.len());
    assert_eq!(
        wal_len, 0,
        "SyncMode::Full close must checkpoint WAL cleanly"
    );

    let conn = Connection::open(db.path()).unwrap();
    let check: String = conn
        .query_row("PRAGMA quick_check", [], |r| r.get(0))
        .unwrap();
    assert!(check.eq_ignore_ascii_case("ok"));

    let ro = DiskStore::open_readonly(db.path()).unwrap();
    let mut pool2 = Pool::default();
    assert!(ro.load_into_pool(&mut pool2).unwrap() >= 20);
}

#[test]
fn microbench_50_plus_10_incremental_wal_and_attached_flush() {
    let base = TempDb::new("bench_base50");
    {
        let mut pool = Pool::default();
        cook_l0_range(&mut pool, 1..=50);
        let _ =
            DiskStore::save_pool_delta_to_path(base.path(), SyncMode::Normal, &mut pool).unwrap();
    }

    let rounds = 5usize;
    let inc_dbs: Vec<TempDb> = (0..=rounds)
        .map(|i| {
            let db = TempDb::new(&format!("inc_{i}"));
            std::fs::copy(base.path(), db.path()).unwrap();
            db
        })
        .collect();
    let att_dbs: Vec<TempDb> = (0..=rounds)
        .map(|i| {
            let db = TempDb::new(&format!("att_{i}"));
            std::fs::copy(base.path(), db.path()).unwrap();
            db
        })
        .collect();

    let mut inc_times_us = Vec::with_capacity(rounds);
    let mut att_times_us = Vec::with_capacity(rounds);

    for i in 0..=rounds {
        let t0 = Instant::now();
        {
            let mut pool = Pool::default();
            let ro = DiskStore::open_readonly(inc_dbs[i].path()).unwrap();
            assert!(ro.load_into_pool(&mut pool).unwrap() >= 50);
            drop(ro);
            cook_l0_range(&mut pool, 51..=60);
            let (delta, _) =
                DiskStore::save_pool_delta_to_path(inc_dbs[i].path(), SyncMode::Normal, &mut pool)
                    .unwrap();
            assert!(delta.total_rows >= 10);
        }
        let elapsed_us = t0.elapsed().as_micros();
        if i > 0 {
            inc_times_us.push(elapsed_us);
        }

        let t1 = Instant::now();
        {
            let mut pool = Pool::default();
            let mut st = DiskStore::open(att_dbs[i].path()).unwrap();
            assert!(st.load_into_pool(&mut pool).unwrap() >= 50);
            cook_l0_range(&mut pool, 51..=60);
            assert!(st.save_pool_delta(&mut pool).unwrap() >= 10);
        }
        let att_us = t1.elapsed().as_micros();
        if i > 0 {
            att_times_us.push(att_us);
        }
    }

    inc_times_us.sort_unstable();
    att_times_us.sort_unstable();
    let inc_p50 = inc_times_us[rounds / 2];
    let att_p50 = att_times_us[rounds / 2];
    eprintln!(
        "[wave24_incremental_wal] 50+10_delta_save_p50={inc_p50}us attached_flush_10_p50={att_p50}us"
    );
}
