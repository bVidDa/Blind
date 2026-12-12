use blind_bigint::{BitBudget, Nat};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::literal::eval_region_literal;
use blind_core::Pool;
use blind_ir::IrHash;
use blind_store::{DiskStats, DiskStore, MmapIndex, StratifiedMmapIndex, SyncMode, SCHEMA_VERSION};
use rusqlite::Connection;
use smallvec::{smallvec, SmallVec};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static W20_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempArtifact {
    path: PathBuf,
}

impl TempArtifact {
    fn new(tag: &str, ext: &str) -> Self {
        let seq = W20_SEQ.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("blind_w20_{tag}_{seq}_{stamp}.{ext}"));
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempArtifact {
    fn drop(&mut self) {
        for suffix in ["", "-wal", "-shm", ".tmp"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", self.path.display()));
        }
    }
}

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn call(t: u32, g: &[u32], c: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            smallvec![t],
            SmallVec::from_slice(g),
            SmallVec::from_slice(c),
        ),
        body,
    }
}

fn enc_pid(nodes: &[Node]) -> Nat {
    encode(nodes, &Limits::default()).unwrap().0
}

fn ground_truth_stats(path: &Path) -> DiskStats {
    let conn = Connection::open(path).unwrap();
    conn.query_row(
        "SELECT
            (SELECT COUNT(*) FROM ir_programs),
            (SELECT COUNT(*) FROM matrices),
            (SELECT COUNT(*) FROM supports),
            (SELECT COUNT(*) FROM summaries),
            COALESCE((SELECT SUM(LENGTH(canonical_blob)) FROM ir_programs), 0) +
            COALESCE((SELECT SUM(LENGTH(data)) FROM matrices), 0) +
            COALESCE((SELECT SUM(LENGTH(orbits_blob)) FROM supports), 0) +
            COALESCE((SELECT SUM(LENGTH(payload)) FROM summaries), 0) +
            COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM d0_entries), 0) +
            COALESCE((SELECT SUM(LENGTH(entry_key) + LENGTH(value)) FROM hier_entries), 0)",
        [],
        |r| {
            Ok(DiskStats {
                ir_rows: r.get::<_, i64>(0)?.max(0) as usize,
                matrix_rows: r.get::<_, i64>(1)?.max(0) as usize,
                support_rows: r.get::<_, i64>(2)?.max(0) as usize,
                summary_rows: r.get::<_, i64>(3)?.max(0) as usize,
                total_payload_bytes: r.get::<_, i64>(4)?.max(0) as usize,
            })
        },
    )
    .unwrap()
}

#[test]
fn v5_fast_open_skip_ddl_and_readonly_load_parity() {
    let db = TempArtifact::new("v5_ro_parity", "sqlite");
    let fib_pid = enc_pid(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0]),
        ord(&[2], &[], &[1]),
    ]);
    let hier_pid = enc_pid(&[
        call(
            0,
            &[1],
            &[2],
            vec![ord(&[3], &[], &[4]), ord(&[4], &[], &[3])],
        ),
        ord(&[0], &[], &[5]),
    ]);
    let l0_pid = Nat::from_u64(1771);

    let (fib_ref, hier_ref, l0_ref) = {
        let mut pool = Pool::default();
        let fib_ir = pool.analyze(&fib_pid, &Limits::default(), None).unwrap();
        let fib_res = pool
            .evaluate(
                &fib_ir,
                &[Nat::from_u64(5), Nat::from_u64(3), Nat::from_u64(2)],
                &Nat::from_u64(25),
                Some(0),
            )
            .unwrap();
        let hier_ir = pool.analyze(&hier_pid, &Limits::default(), None).unwrap();
        let hier_res = pool
            .evaluate(
                &hier_ir,
                &[
                    Nat::from_u64(4),
                    Nat::from_u64(2),
                    Nat::from_u64(1),
                    Nat::from_u64(3),
                    Nat::from_u64(5),
                    Nat::from_u64(0),
                ],
                &Nat::from_u64(10),
                Some(0),
            )
            .unwrap();
        let l0_ir = pool.analyze(&l0_pid, &Limits::l0(), None).unwrap();
        let l0_res = pool
            .evaluate(
                &l0_ir,
                &[Nat::from_u64(1), Nat::from_u64(3), Nat::from_u64(10)],
                &Nat::from_u64(8),
                None,
            )
            .unwrap();

        assert_eq!(
            fib_res.values,
            eval_region_literal(
                &fib_ir,
                &[Nat::from_u64(5), Nat::from_u64(3), Nat::from_u64(2)],
                &Nat::from_u64(25),
                Some(0),
                &BitBudget::default(),
            )
            .unwrap()
            .values
        );

        let mut store = DiskStore::open(db.path()).unwrap();
        store.save_pool(&mut pool).unwrap();
        (fib_res, hier_res, l0_res)
    };

    // Verify v5 schema metadata is preserved.
    {
        let conn = Connection::open(db.path()).unwrap();
        let ver: u32 = conn
            .pragma_query_value(None, "user_version", |r| r.get(0))
            .unwrap();
        let jm: String = conn
            .pragma_query_value(None, "journal_mode", |r| r.get(0))
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);
        assert!(jm.eq_ignore_ascii_case("wal"));
    }

    // Reopen via read-only fast path AND standard read-write skip-DDL path.
    for use_ro in [true, false] {
        let store = if use_ro {
            DiskStore::open_readonly(db.path()).unwrap()
        } else {
            DiskStore::open(db.path()).unwrap()
        };
        let mut pool = Pool::default();
        let loaded = store.load_into_pool(&mut pool).unwrap();
        assert!(loaded >= 3);

        let fib_ir = pool.analyze(&fib_pid, &Limits::default(), None).unwrap();
        let fib_got = pool
            .evaluate(
                &fib_ir,
                &[Nat::from_u64(5), Nat::from_u64(3), Nat::from_u64(2)],
                &Nat::from_u64(25),
                Some(0),
            )
            .unwrap();
        assert_eq!(fib_got, fib_ref);

        let hier_ir = pool.analyze(&hier_pid, &Limits::default(), None).unwrap();
        let hier_got = pool
            .evaluate(
                &hier_ir,
                &[
                    Nat::from_u64(4),
                    Nat::from_u64(2),
                    Nat::from_u64(1),
                    Nat::from_u64(3),
                    Nat::from_u64(5),
                    Nat::from_u64(0),
                ],
                &Nat::from_u64(10),
                Some(0),
            )
            .unwrap();
        assert_eq!(hier_got, hier_ref);

        let l0_ir = pool.analyze(&l0_pid, &Limits::l0(), None).unwrap();
        let l0_got = pool
            .evaluate(
                &l0_ir,
                &[Nat::from_u64(1), Nat::from_u64(3), Nat::from_u64(10)],
                &Nat::from_u64(8),
                None,
            )
            .unwrap();
        assert_eq!(l0_got, l0_ref);
    }
}

#[test]
fn one_shot_incremental_totals_include_unchanged_rows() {
    for mode in [SyncMode::Normal, SyncMode::Full] {
        let db = TempArtifact::new("one_shot_totals", "sqlite");
        let mut pool = Pool::default();
        for pid in [7, 19] {
            let ir = pool
                .analyze(&Nat::from_u64(pid), &Limits::default(), None)
                .unwrap();
            pool.evaluate(&ir, &[Nat::ONE, Nat::ONE], &Nat::from_u64(2), None)
                .unwrap();
            let (delta, total) =
                DiskStore::save_pool_delta_to_path(db.path(), mode, &mut pool).unwrap();
            assert!(delta.total_rows > 0);
            assert_eq!(total, ground_truth_stats(db.path()).total_payload_bytes);
            if pid == 19 {
                assert!(total > delta.written_bytes);
            }
            let (empty, repeated) =
                DiskStore::save_pool_delta_to_path(db.path(), mode, &mut pool).unwrap();
            assert_eq!(empty.total_rows, 0);
            assert_eq!(repeated, total);
        }
    }
}

#[test]
fn direct_facts_and_external_commits_refresh_cached_totals() {
    use blind_core::{d0::MaskKey, StopResult};
    let db = TempArtifact::new("direct_and_external", "sqlite");
    let mut store = DiskStore::open(db.path()).unwrap();
    let mut pool = Pool::default();
    let ir = pool
        .analyze(&Nat::from_u64(7), &Limits::default(), None)
        .unwrap();
    store.save_pool_delta(&mut pool).unwrap();
    let before = store.stats().unwrap();
    let mask = MaskKey::from_u64(3);
    store
        .put_first_zero_fact(&ir.ir_hash.0, &mask, 0, &StopResult::Found(Nat::ONE))
        .unwrap();
    let after = ground_truth_stats(db.path());
    assert!(after.total_payload_bytes > before.total_payload_bytes);
    assert_eq!(store.payload_bytes().unwrap(), after.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), after);

    pool.analyze(&Nat::from_u64(19), &Limits::default(), None)
        .unwrap();
    DiskStore::save_pool_delta_to_path(db.path(), SyncMode::Full, &mut pool).unwrap();
    let external = ground_truth_stats(db.path());
    assert!(external.total_payload_bytes > after.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), external);
    assert_eq!(store.payload_bytes().unwrap(), external.total_payload_bytes);
}

#[test]
fn incremental_payload_bytes_and_stats_exact_equality() {
    let db = TempArtifact::new("payload_exact", "sqlite");
    let mut store = DiskStore::open(db.path()).unwrap();
    let mut pool = Pool::default();

    // 1. Fresh DB empty stats.
    assert_eq!(store.payload_bytes().unwrap(), 0);
    assert_eq!(store.stats().unwrap(), ground_truth_stats(db.path()));

    // 2. Cold save of 20 L0 PIDs + Fibonacci D0 PID.
    for p in 1u64..=20 {
        let ir = pool
            .analyze(&Nat::from_u64(p), &Limits::l0(), None)
            .unwrap();
        let state = vec![Nat::from_u64(5); ir.width];
        let _ = pool
            .evaluate(&ir, &state, &Nat::from_u64(12), None)
            .unwrap();
    }
    let fib_pid = enc_pid(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0]),
        ord(&[2], &[], &[1]),
    ]);
    let fib_ir = pool.analyze(&fib_pid, &Limits::default(), None).unwrap();
    let _ = pool
        .evaluate(
            &fib_ir,
            &[Nat::from_u64(5), Nat::from_u64(3), Nat::from_u64(2)],
            &Nat::from_u64(100),
            Some(0),
        )
        .unwrap();

    store.save_pool(&mut pool).unwrap();
    let truth_1 = ground_truth_stats(db.path());
    assert!(truth_1.total_payload_bytes > 0);
    assert_eq!(store.payload_bytes().unwrap(), truth_1.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), truth_1);

    // 3. Incremental delta save: new PIDs + new stop_variable on existing D0 PID (grows d0_entries).
    for p in 21u64..=35 {
        let ir = pool
            .analyze(&Nat::from_u64(p), &Limits::l0(), None)
            .unwrap();
        let state = vec![Nat::from_u64(7); ir.width];
        let _ = pool
            .evaluate(&ir, &state, &Nat::from_u64(15), Some(0))
            .unwrap();
    }
    let _ = pool
        .evaluate(
            &fib_ir,
            &[Nat::from_u64(2), Nat::from_u64(5), Nat::from_u64(1)],
            &Nat::from_u64(120),
            Some(1),
        )
        .unwrap();
    store.save_pool_delta(&mut pool).unwrap();
    let truth_2 = ground_truth_stats(db.path());
    assert!(truth_2.total_payload_bytes > truth_1.total_payload_bytes);
    assert_eq!(store.payload_bytes().unwrap(), truth_2.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), truth_2);

    // 4. Full re-save (conflicts on existing rows) must NOT double-count bytes or rows!
    store.save_pool(&mut pool).unwrap();
    let truth_3 = ground_truth_stats(db.path());
    assert_eq!(truth_3, truth_2);
    assert_eq!(store.payload_bytes().unwrap(), truth_3.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), truth_3);

    // 5. Hierarchical PID (writes hier_entries) + delta save.
    let hier_pid = enc_pid(&[
        call(
            0,
            &[1],
            &[2],
            vec![ord(&[3], &[], &[4]), ord(&[4], &[], &[3])],
        ),
        ord(&[0], &[], &[5]),
    ]);
    let hier_ir = pool.analyze(&hier_pid, &Limits::default(), None).unwrap();
    let _ = pool
        .evaluate(
            &hier_ir,
            &[
                Nat::from_u64(4),
                Nat::from_u64(2),
                Nat::from_u64(1),
                Nat::from_u64(3),
                Nat::from_u64(5),
                Nat::from_u64(0),
            ],
            &Nat::from_u64(12),
            Some(0),
        )
        .unwrap();
    store.save_pool_delta(&mut pool).unwrap();
    let truth_4 = ground_truth_stats(db.path());
    assert_eq!(store.payload_bytes().unwrap(), truth_4.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), truth_4);

    // 6. Eviction via prune_lru invalidates tracker and re-syncs exact equality.
    let target = truth_4.total_payload_bytes / 2;
    let deleted = store.prune_lru(target).unwrap();
    assert!(deleted > 0);
    let truth_5 = ground_truth_stats(db.path());
    assert_eq!(store.payload_bytes().unwrap(), truth_5.total_payload_bytes);
    assert_eq!(store.stats().unwrap(), truth_5);

    // 7. Reopen with SyncMode::Full and add one more PID -> exact equality preserved.
    drop(store);
    let mut store_full = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
    let _ = pool
        .analyze(&Nat::from_u64(99), &Limits::l0(), None)
        .unwrap();
    store_full.save_pool_delta(&mut pool).unwrap();
    let truth_6 = ground_truth_stats(db.path());
    assert_eq!(
        store_full.payload_bytes().unwrap(),
        truth_6.total_payload_bytes
    );
    assert_eq!(store_full.stats().unwrap(), truth_6);
}

#[test]
fn stratified_mmap_index_overlay_compaction_checksum_and_windows_unlink() {
    let db = TempArtifact::new("mmap_src", "sqlite");
    let mmap_file = TempArtifact::new("mmap_idx", "mmap");
    let corrupt_file = TempArtifact::new("mmap_corrupt", "mmap");

    // Populate DiskStore with 30 L0 PIDs.
    let mut orig_pool = Pool::default();
    let mut expected_hashes = Vec::new();
    for p in 1u64..=30 {
        let pid = Nat::from_u64(p);
        let ir = orig_pool.analyze(&pid, &Limits::l0(), None).unwrap();
        expected_hashes.push((pid, ir.ir_hash));
    }
    let mut store = DiskStore::open(db.path()).unwrap();
    store.save_pool(&mut orig_pool).unwrap();

    // Export deterministic read-only mmap snapshot from DiskStore.
    let exported = StratifiedMmapIndex::export_from_disk_store(&store, mmap_file.path()).unwrap();
    assert_eq!(exported, 30);

    // Corruption test: flip a payload byte in a copy and confirm checksum rejects it.
    let mut bytes = std::fs::read(mmap_file.path()).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0x5A;
    std::fs::write(corrupt_file.path(), &bytes).unwrap();
    let err = MmapIndex::open(corrupt_file.path());
    assert!(
        err.is_err(),
        "corrupted mmap file must fail checksum verification"
    );
    std::fs::remove_file(corrupt_file.path()).unwrap();

    // Open stratified index, verify O(log N) lookup + zero-copy hydrate_pid.
    let mut idx = StratifiedMmapIndex::open(mmap_file.path()).unwrap();
    assert_eq!(idx.base_len(), 30);
    assert_eq!(idx.delta_len(), 0);
    assert!(idx.get(&Nat::from_u64(999), &Limits::l0()).is_none());
    assert!(idx.get(&Nat::from_u64(1), &Limits::default()).is_none());

    let mut hydrated = Pool::default();
    for (pid, expected_hash) in &expected_hashes {
        let entry = idx.get(pid, &Limits::l0()).expect("PID must exist in mmap");
        assert_eq!(entry.ir_hash, *expected_hash);
        assert!(idx.hydrate_pid(&mut hydrated, pid, &Limits::l0()).unwrap());
        assert!(hydrated.get_ir(expected_hash).is_some());
        assert_eq!(
            hydrated.analyze(pid, &Limits::l0(), None).unwrap().ir_hash,
            *expected_hash
        );
    }

    // Mutable delta overlay: insert 192-bit BigInt PID, override PID 5, tombstone PID 7.
    let big_pid =
        Nat::from_decimal_str("12345678901234567890123456789012345678901234567890123456789")
            .unwrap();
    let big_hash = IrHash([0xAB; 16]);
    let big_payload = b"synthetic-192bit-ir-payload".to_vec();
    let ov_hash = IrHash([0xCD; 16]);
    let ov_payload = b"overridden-pid-5-payload".to_vec();

    idx.put(&big_pid, &Limits::l0(), big_hash, big_payload.clone());
    idx.put(
        &Nat::from_u64(5),
        &Limits::l0(),
        ov_hash,
        ov_payload.clone(),
    );
    idx.delete(&Nat::from_u64(7), &Limits::l0());
    assert_eq!(idx.delta_len(), 3);

    let got_big = idx.get(&big_pid, &Limits::l0()).unwrap();
    assert_eq!(got_big.ir_hash, big_hash);
    assert_eq!(got_big.payload, big_payload.as_slice());

    let got_ov = idx.get(&Nat::from_u64(5), &Limits::l0()).unwrap();
    assert_eq!(got_ov.ir_hash, ov_hash);
    assert_eq!(got_ov.payload, ov_payload.as_slice());

    assert!(idx.get(&Nat::from_u64(7), &Limits::l0()).is_none());

    // Compact in place: must atomically unmap old base (Windows-safe), merge delta, clear delta.
    let compacted_count = idx.compact_in_place().unwrap();
    assert_eq!(compacted_count, 30); // 30 base + 1 new - 1 tombstone = 30
    assert_eq!(idx.base_len(), 30);
    assert_eq!(idx.delta_len(), 0);
    assert!(!mmap_file.path().with_extension("mmap.tmp").exists());

    assert_eq!(idx.get(&big_pid, &Limits::l0()).unwrap().ir_hash, big_hash);
    assert_eq!(
        idx.get(&Nat::from_u64(5), &Limits::l0()).unwrap().ir_hash,
        ov_hash
    );
    assert!(idx.get(&Nat::from_u64(7), &Limits::l0()).is_none());
    assert_eq!(
        idx.get(&Nat::from_u64(10), &Limits::l0()).unwrap().ir_hash,
        expected_hashes[9].1
    );

    // Drop index and verify Windows releases mapping cleanly with zero EBUSY!
    let raw_path = mmap_file.path().to_path_buf();
    drop(idx);
    std::fs::remove_file(&raw_path).expect("unmapped mmap file must unlink cleanly on Windows");
    assert!(!raw_path.exists());
}

#[test]
fn microbench_50_pids_cold_save_readonly_load_and_mmap() {
    let db = TempArtifact::new("bench50", "sqlite");
    let mmap_file = TempArtifact::new("bench50_idx", "mmap");

    // Pre-cook 50 L0 PIDs (matches mnemotechnics 50-PID cohort).
    let mut pool = Pool::default();
    let t_cook = Instant::now();
    for p in 1u64..=50 {
        let ir = pool
            .analyze(&Nat::from_u64(p), &Limits::l0(), None)
            .unwrap();
        let state = vec![Nat::from_u64(5); ir.width];
        let _ = pool
            .evaluate(&ir, &state, &Nat::from_u64(20), None)
            .unwrap();
    }
    let cook_us = t_cook.elapsed().as_micros();

    // 1. One-shot cold save via save_pool_delta_to_path (exact path used by Pool.save / FFI).
    let t_save = Instant::now();
    let (save_stats, payload_b) =
        DiskStore::save_pool_delta_to_path(db.path(), SyncMode::Normal, &mut pool).unwrap();
    let cold_save_us = t_save.elapsed().as_micros();
    assert!(save_stats.total_rows >= 50);
    assert_eq!(payload_b, ground_truth_stats(db.path()).total_payload_bytes);
    {
        let conn = Connection::open(db.path()).unwrap();
        let ver: u32 = conn
            .pragma_query_value(None, "user_version", |r| r.get(0))
            .unwrap();
        let jm: String = conn
            .pragma_query_value(None, "journal_mode", |r| r.get(0))
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);
        assert!(jm.eq_ignore_ascii_case("wal"));
    }

    // 2. Cold load via open_readonly.
    let t_load = Instant::now();
    let ro = DiskStore::open_readonly(db.path()).unwrap();
    let mut loaded_pool = Pool::default();
    let loaded_rows = ro.load_into_pool(&mut loaded_pool).unwrap();
    drop(ro);
    let cold_load_us = t_load.elapsed().as_micros();
    assert!(loaded_rows >= 50);

    // 3. Single-PID warm reload via open_readonly + load_selected.
    let t_one = Instant::now();
    let ro_one = DiskStore::open_readonly(db.path()).unwrap();
    let mut one_pool = Pool::default();
    let sel = ro_one
        .load_selected(&mut one_pool, &[(Nat::from_u64(25), Limits::l0())])
        .unwrap();
    drop(ro_one);
    let single_reload_us = t_one.elapsed().as_micros();
    assert_eq!(sel.matched_pids, 1);

    // 4. StratifiedMmapIndex export + 50 O(log N) lookups.
    let ro_exp = DiskStore::open_readonly(db.path()).unwrap();
    let t_exp = Instant::now();
    let n_exp = StratifiedMmapIndex::export_from_disk_store(&ro_exp, mmap_file.path()).unwrap();
    let exp_us = t_exp.elapsed().as_micros();
    assert_eq!(n_exp, 50);

    let t_mm = Instant::now();
    let mm = StratifiedMmapIndex::open(mmap_file.path()).unwrap();
    let mut mm_pool = Pool::default();
    for p in 1u64..=50 {
        assert!(mm
            .hydrate_pid(&mut mm_pool, &Nat::from_u64(p), &Limits::l0())
            .unwrap());
    }
    let mm_us = t_mm.elapsed().as_micros();

    eprintln!(
        "[wave20_bench_50_pids] cook={cook_us}us cold_save_oneshot={cold_save_us}us cold_load_ro={cold_load_us}us single_reload_ro={single_reload_us}us mmap_export={exp_us}us mmap_open_50_hydrate={mm_us}us payload_bytes={payload_b}"
    );
}

#[test]
fn pressure_admits_recent_ir_with_aliases_and_preserves_pending_writes() {
    use blind_core::PoolConfig;
    use blind_store::codec_bin::{decode_region, encode_region};

    let db = TempArtifact::new("pressure", "sqlite");
    let nodes = [ord(&[0], &[], &[1])];
    let newest = enc_pid(&nodes);
    let alias = encode(&nodes, &Limits::l0()).unwrap().0;
    let older = enc_pid(&[ord(&[0], &[], &[1, 2])]);
    let mut source = Pool::default();
    let hot = source.analyze(&newest, &Limits::default(), None).unwrap();
    let cold = source.analyze(&older, &Limits::default(), None).unwrap();
    let large_pid = enc_pid(&[
        ord(&[0], &[], &[1]),
        ord(&[1], &[], &[2]),
        ord(&[2], &[], &[3]),
    ]);
    let large = source
        .analyze(&large_pid, &Limits::default(), None)
        .unwrap();
    assert_ne!(hot.ir_hash, cold.ir_hash);
    assert_eq!(
        source.analyze(&alias, &Limits::l0(), None).unwrap().ir_hash,
        hot.ir_hash
    );
    let capacity = decode_region(&encode_region(&hot)).unwrap().approx_bytes();
    assert!(
        decode_region(&encode_region(&large))
            .unwrap()
            .approx_bytes()
            > capacity
    );
    let minima = source.reverse_pid_entries().count();
    assert!(minima > 0);
    {
        let mut store = DiskStore::open(db.path()).unwrap();
        store.save_pool_delta(&mut source).unwrap();
    }
    Connection::open(db.path())
        .unwrap()
        .execute(
            "UPDATE ir_programs SET updated_at = (ir_hash = ?1) + 2 * (ir_hash = ?2)",
            [hot.ir_hash.0.as_slice(), large.ir_hash.0.as_slice()],
        )
        .unwrap();

    let limited = |max_ram_bytes| {
        Pool::new(PoolConfig {
            max_ram_bytes,
            ..PoolConfig::default()
        })
    };
    for readonly in [true, false] {
        let mut store = if readonly {
            DiskStore::open_readonly(db.path()).unwrap()
        } else {
            DiskStore::open(db.path()).unwrap()
        };
        let mut pool = limited(capacity);
        let loaded = store.load_into_pool(&mut pool).unwrap();
        assert_eq!(loaded, 3 + minima);
        assert_eq!(pool.stats().disk_loads, loaded as u64);
        assert_eq!(pool.stats().evictions, 0);
        assert_eq!(pool.reverse_pid_entries().count(), minima);
        assert_eq!(pool.pid_index().len(), 2);
        assert!(pool.get_ir(&cold.ir_hash).is_none());
        for (pid, limits) in [(&newest, Limits::default()), (&alias, Limits::l0())] {
            assert_eq!(
                pool.analyze(pid, &limits, None).unwrap().ir_hash,
                hot.ir_hash
            );
        }
        assert_eq!(pool.stats().ir_hits, 2);
        if !readonly {
            assert_eq!(store.save_pool_delta(&mut pool).unwrap(), 0);
        }

        let mut tiny = limited(1);
        assert_eq!(store.load_into_pool(&mut tiny).unwrap(), minima);
        assert_eq!(tiny.stats().ir_entries, 0);
        assert!(tiny.pid_index().is_empty());

        let mut dirty = limited(cold.approx_bytes());
        dirty.analyze(&older, &Limits::default(), None).unwrap();
        store.load_into_pool(&mut dirty).unwrap();
        assert_eq!(dirty.stats().evictions, 0);
        assert_eq!(dirty.dirty_ir_hashes().next(), Some(&cold.ir_hash));
        assert_eq!(dirty.dirty_pid_index_entries().count(), 1);
        let mut other = Pool::default();
        let stats = store
            .load_selected(&mut other, &[(older.clone(), Limits::default())])
            .unwrap();
        assert_eq!(stats.matched_pids, 1);
        assert!(other.get_ir(&cold.ir_hash).is_some());
    }

    // Explicit IR reads can leave a pool over budget. A bulk load must settle it
    // even if the snapshot has no PID aliases and cannot admit another program.
    Connection::open(db.path())
        .unwrap()
        .execute("DELETE FROM pid_index", [])
        .unwrap();
    let store = DiskStore::open_readonly(db.path()).unwrap();
    let mut pool = limited(1);
    assert!(store.load_ir(&mut pool, &hot.ir_hash).unwrap());
    assert!(pool.stats().tracked_bytes > 1);
    store.load_into_pool(&mut pool).unwrap();
    assert_eq!(pool.stats().ir_entries, 0);
    assert_eq!(pool.stats().evictions, 1);
    assert_eq!(pool.stats().tracked_bytes, 0);
}

#[test]
fn auxiliary_rows_do_not_displace_resident_programs() {
    use blind_core::PoolConfig;
    use blind_store::codec_bin::{decode_region, encode_region};
    let db = TempArtifact::new("exact_fit", "sqlite");
    let mut store = DiskStore::open(db.path()).unwrap();
    let mut source = Pool::default();
    let limits = Limits::l0();
    for pid in 1..=200 {
        let ir = source.analyze(&Nat::from_u64(pid), &limits, None).unwrap();
        source
            .evaluate(
                &ir,
                &vec![Nat::from_u64(2); ir.width],
                &Nat::from_u64(20),
                None,
            )
            .unwrap();
    }
    let bytes = source
        .ir_entries()
        .map(|(_, ir)| decode_region(&encode_region(ir)).unwrap().approx_bytes())
        .sum();
    store.save_pool_delta(&mut source).unwrap();
    let mut pool = Pool::new(PoolConfig {
        max_ram_bytes: bytes,
        ..PoolConfig::default()
    });
    store.load_into_pool(&mut pool).unwrap();
    assert_eq!(pool.stats().tracked_bytes, bytes);
    assert_eq!(pool.stats().evictions, 0);
    assert_eq!(pool.pid_index().len(), 200);
    for pid in 1..=200 {
        pool.analyze(&Nat::from_u64(pid), &limits, None).unwrap();
    }
    assert_eq!(pool.stats().ir_hits, 200);
    assert_eq!(store.save_pool_delta(&mut pool).unwrap(), 0);
}
