use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::d0::MaskKey;
use blind_core::literal::eval_region_literal;
use blind_core::{EvalResult, Pool, StopResult};
use blind_ir::IrHash;
use blind_store::{DiskStore, SyncMode, SLOT_FIRST_ZERO, SLOT_SUPPORT_ORBIT};
use rusqlite::{params, Connection};
use smallvec::smallvec;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static AUDIT_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempAuditDb {
    path: PathBuf,
}

impl TempAuditDb {
    fn new(tag: &str) -> Self {
        let mut path = std::env::temp_dir();
        let proc_id = std::process::id();
        let seq = AUDIT_SEQ.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        path.push(format!(
            "blind_wal_crash_audit_{tag}_{proc_id}_{seq}_{stamp}.sqlite"
        ));
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempAuditDb {
    fn drop(&mut self) {
        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", self.path.display()));
        }
    }
}

fn quick_check_ok(path: &Path) -> bool {
    let conn = Connection::open(path).unwrap();
    let res: String = conn
        .query_row("PRAGMA quick_check", [], |r| r.get(0))
        .unwrap();
    res.eq_ignore_ascii_case("ok")
}

struct ExpectedEval {
    pid: Nat,
    limits: Limits,
    ir_hash: IrHash,
    init: Vec<Nat>,
    steps: Nat,
    sv: Option<usize>,
    expected: EvalResult,
}

#[test]
fn sync_mode_full_durability_and_uncommitted_rollback_preserves_committed_facts() {
    let db = TempAuditDb::new("full_sync_rollback");
    let l1 = Limits {
        max_depth: Some(1),
        ..Limits::default()
    };
    let corpus = [
        (
            Nat::from_u64(7),
            Limits::default(),
            vec![Nat::from_u64(3), Nat::from_u64(4)],
            Nat::from_u64(10),
            Some(0),
        ),
        (
            Nat::from_u64(1771),
            Limits::l0(),
            vec![Nat::from_u64(1), Nat::from_u64(3), Nat::from_u64(100)],
            Nat::from_u64(50),
            Some(2),
        ),
        (
            Nat::from_u64(415),
            l1,
            vec![Nat::from_u64(5), Nat::from_u64(7), Nat::from_u64(11)],
            Nat::from_u64(12),
            Some(0),
        ),
    ];
    let mut expected: Vec<ExpectedEval> = Vec::new();
    let baseline_counts: (i64, i64, i64, i64);

    {
        let mut pool = Pool::default();
        for (pid, lim, init, steps, sv) in &corpus {
            let ir = pool.analyze(pid, lim, None).unwrap();
            let res = pool.evaluate(&ir, init, steps, *sv).unwrap();
            let lit =
                eval_region_literal(&ir, init, steps, *sv, &pool.config().bit_budget).unwrap();
            assert_eq!(res, lit);
            let _ = pool.get_or_build_child_summary(&ir);
            expected.push(ExpectedEval {
                pid: pid.clone(),
                limits: *lim,
                ir_hash: ir.ir_hash,
                init: init.clone(),
                steps: steps.clone(),
                sv: *sv,
                expected: res,
            });
        }

        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        assert_eq!(store.sync_mode().unwrap(), SyncMode::Full);
        assert_eq!(store.schema_version().unwrap(), 5);
        let delta = store.save_pool_delta_stats(&mut pool).unwrap();
        assert!(delta.total_rows >= 6);
        assert_eq!(
            store.save_pool_delta_stats(&mut pool).unwrap().total_rows,
            0
        );

        // Verify raw SQLite pragmas reflect WAL + FULL sync.
        let conn = Connection::open(db.path()).unwrap();
        let jm: String = conn
            .pragma_query_value(None, "journal_mode", |r| r.get(0))
            .unwrap();
        assert!(jm.eq_ignore_ascii_case("wal"));
        baseline_counts = (
            conn.query_row("SELECT COUNT(*) FROM ir_programs", [], |r| r.get(0))
                .unwrap(),
            conn.query_row("SELECT COUNT(*) FROM matrices", [], |r| r.get(0))
                .unwrap(),
            conn.query_row("SELECT COUNT(*) FROM pid_index", [], |r| r.get(0))
                .unwrap(),
            conn.query_row("SELECT COUNT(*) FROM d0_entries", [], |r| r.get(0))
                .unwrap(),
        );
    }

    // Simulate an interrupted/aborted write transaction (drop without commit -> automatic ROLLBACK).
    {
        let mut raw = Connection::open(db.path()).unwrap();
        raw.pragma_update(None, "journal_mode", "WAL").unwrap();
        raw.pragma_update(None, "synchronous", "FULL").unwrap();
        {
            let tx = raw.transaction().unwrap();
            tx.execute(
                "INSERT INTO ir_programs (ir_hash, width, depth, canonical_blob, updated_at)
                 VALUES (?1, 99, 9, X'DEADBEEF', 999999)",
                params![[0xEEu8; 16].as_slice()],
            )
            .unwrap();
            tx.execute(
                "INSERT INTO pid_index (pid_dec, limits_key, ir_hash, updated_at)
                 VALUES ('999999999', ?1, ?2, 999999)",
                params![[0u8; 36].as_slice(), [0xEEu8; 16].as_slice()],
            )
            .unwrap();
            tx.execute(
                "INSERT INTO d0_entries (owner, slot, entry_key, value, updated_at)
                 VALUES (?1, ?2, X'FF', X'00', 999999)",
                params![[0xEEu8; 16].as_slice(), SLOT_FIRST_ZERO],
            )
            .unwrap();
            // Intentionally drop `tx` without calling `tx.commit()`!
        }
    }

    assert!(
        quick_check_ok(db.path()),
        "PRAGMA quick_check must pass after rollback"
    );

    // Verify zero uncommitted rows leaked and all committed facts survive with zero-miss reload.
    {
        let conn = Connection::open(db.path()).unwrap();
        let after_counts: (i64, i64, i64, i64) = (
            conn.query_row("SELECT COUNT(*) FROM ir_programs", [], |r| r.get(0))
                .unwrap(),
            conn.query_row("SELECT COUNT(*) FROM matrices", [], |r| r.get(0))
                .unwrap(),
            conn.query_row("SELECT COUNT(*) FROM pid_index", [], |r| r.get(0))
                .unwrap(),
            conn.query_row("SELECT COUNT(*) FROM d0_entries", [], |r| r.get(0))
                .unwrap(),
        );
        assert_eq!(after_counts, baseline_counts);
    }

    {
        let store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let mut pool2 = Pool::default();
        let loaded = store.load_into_pool(&mut pool2).unwrap();
        assert!(loaded >= corpus.len());

        let m0 = pool2.stats().matrix_misses;
        let s0 = pool2.stats().support_misses;
        let sum0 = pool2.stats().summary_misses;
        for item in &expected {
            let ir = pool2.analyze(&item.pid, &item.limits, None).unwrap();
            assert_eq!(ir.ir_hash, item.ir_hash);
            let got = pool2
                .evaluate(&ir, &item.init, &item.steps, item.sv)
                .unwrap();
            assert_eq!(&got, &item.expected);
            let _ = pool2.get_or_build_child_summary(&ir);
        }
        let st = pool2.stats();
        assert_eq!(st.ir_misses, 0);
        assert_eq!(st.matrix_misses, m0);
        assert_eq!(st.support_misses, s0);
        assert_eq!(st.summary_misses, sum0);
        store.checkpoint_truncate().unwrap();
        assert!(quick_check_ok(db.path()));
    }
}

#[test]
fn load_selected_zero_recomputation_misses_on_unrelated_db_subsets() {
    let db = TempAuditDb::new("selected_zero_miss");
    let l1 = Limits {
        max_depth: Some(1),
        ..Limits::default()
    };
    let r = |s, g: &[u32], t: &[u32]| Node::Ordinary(Row::new(smallvec![s], g, t));
    let (hier_d0_child, _) = encode(
        &[
            Node::Call {
                header: Row::new(smallvec![3], &[] as &[u32], &[4u32] as &[u32]),
                body: vec![r(1, &[], &[2]), r(2, &[], &[1])],
            },
            r(1, &[], &[3]),
        ],
        &Limits::default(),
    )
    .unwrap();
    let (decomposed_d0, _) = encode(
        &[
            r(1, &[], &[2]),
            r(2, &[], &[1]),
            r(3, &[], &[4]),
            r(4, &[], &[3]),
        ],
        &Limits::d0(),
    )
    .unwrap();

    let targets = vec![
        (Nat::from_u64(7), Limits::d0()),
        (Nat::from_u64(1771), Limits::l0()),
        (decomposed_d0, Limits::d0()),
        (hier_d0_child, Limits::default()),
    ];

    let mut unrelated = Vec::new();
    for p in 1u64..=8 {
        unrelated.push((Nat::from_u64(p * 104_729 + 50_000), Limits::d0()));
        unrelated.push((Nat::from_u64(p * 1_000_003 + 200), Limits::l0()));
        unrelated.push((Nat::from_u64(p * 1_000_033 + 17), l1));
    }

    let mut target_cases = Vec::new();
    let db_stats;
    {
        let mut pool = Pool::default();
        for (pid, lim) in targets.iter().chain(unrelated.iter()) {
            let ir = pool.analyze(pid, lim, None).unwrap();
            let init = vec![Nat::from_u64(3); ir.width];
            let res = pool
                .evaluate(&ir, &init, &Nat::from_u64(15), Some(0))
                .unwrap();
            let _ = pool.get_or_build_child_summary(&ir);
            if targets.iter().any(|(tp, tl)| tp == pid && tl == lim) {
                target_cases.push((pid.clone(), *lim, ir.ir_hash, init, res));
            }
        }
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let _ = store.save_pool_delta_stats(&mut pool).unwrap();
        db_stats = store.stats().unwrap();
        assert!(db_stats.ir_rows >= 20);
        store.checkpoint_truncate().unwrap();
    }

    {
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let mut sel_pool = Pool::default();
        let load_stats = store.load_selected(&mut sel_pool, &targets).unwrap();
        assert_eq!(load_stats.requested_pids, targets.len());
        assert_eq!(load_stats.matched_pids, targets.len());
        assert!(!sel_pool.has_dirty());
        assert!(sel_pool.ir_entries().count() < db_stats.ir_rows);
        assert!(sel_pool.matrix_entries().count() < db_stats.matrix_rows);
        for (up, ul) in &unrelated {
            assert!(!sel_pool.pid_index().contains_key(&(up.clone(), *ul)));
        }

        for (pid, lim, ih, init, exp) in &target_cases {
            let ir = sel_pool.analyze(pid, lim, None).unwrap();
            assert_eq!(ir.ir_hash, *ih);
            let got = sel_pool
                .evaluate(&ir, init, &Nat::from_u64(15), Some(0))
                .unwrap();
            assert_eq!(&got, exp);
            let _ = sel_pool.get_or_build_child_summary(&ir);
        }

        let st = sel_pool.stats();
        assert_eq!(st.ir_misses, 0);
        assert_eq!(st.matrix_misses, 0);
        assert_eq!(st.support_misses, 0);
        assert_eq!(st.summary_misses, 0);

        let delta = store.save_pool_delta_stats(&mut sel_pool).unwrap();
        assert_eq!(delta.total_rows, 0);
        assert_eq!(delta.d0_entry_rows, 0);
        assert_eq!(delta.written_bytes, 0);
    }
}

#[test]
fn byte_accounting_orbit_growth_and_never_vs_upto_negative_control() {
    let db = TempAuditDb::new("byte_accounting");
    let owner = [0x42u8; 16];
    let mask_never = MaskKey::from_u64(0b1010);
    let mask_upto = MaskKey::from_u64(0b1110);

    {
        let mut pool = Pool::default();
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();

        let ir7 = pool
            .analyze(&Nat::from_u64(7), &Limits::default(), None)
            .unwrap();
        let r1 = pool
            .evaluate(
                &ir7,
                &[Nat::from_u64(3), Nat::from_u64(4)],
                &Nat::from_u64(10),
                Some(0),
            )
            .unwrap();
        assert_eq!(r1.first_zero, StopResult::Found(Nat::ONE));

        let s_init = store.save_pool_delta_stats(&mut pool).unwrap();
        assert_eq!(s_init.d0_entry_rows, 3, "2 orbit nodes + 1 first_zero fact");
        assert!(s_init.written_bytes > 0);

        // Hot repeat writes 0 rows / 0 bytes.
        let _ = pool
            .evaluate(
                &ir7,
                &[Nat::from_u64(3), Nat::from_u64(4)],
                &Nat::from_u64(10),
                Some(0),
            )
            .unwrap();
        let s_hot = store.save_pool_delta_stats(&mut pool).unwrap();
        assert_eq!(s_hot.total_rows, 0);
        assert_eq!(s_hot.d0_entry_rows, 0);
        assert_eq!(s_hot.written_bytes, 0);

        // Adding 1 new orbit mask appends <= 32 logical bytes.
        let r2 = pool
            .evaluate(
                &ir7,
                &[Nat::from_u64(3), Nat::from_u64(0)],
                &Nat::from_u64(10),
                Some(0),
            )
            .unwrap();
        assert_eq!(r2.first_zero, StopResult::Found(Nat::ONE));
        let s_one = store.save_pool_delta_stats(&mut pool).unwrap();
        assert_eq!(s_one.total_rows, 2);
        assert_eq!(s_one.d0_entry_rows, 2);
        assert!(s_one.written_bytes > 0 && s_one.written_bytes <= 40);
        assert_eq!(store.d0_entry_count(Some(SLOT_SUPPORT_ORBIT)).unwrap(), 3);
        assert_eq!(store.d0_entry_count(Some(SLOT_FIRST_ZERO)).unwrap(), 2);

        // Negative control: NEVER vs UP_TO byte-level storage & hot-repeat idempotency.
        let fn_never = store
            .put_first_zero_fact(&owner, &mask_never, 0, &StopResult::Never)
            .unwrap();
        assert_eq!(fn_never.d0_entry_rows, 1);
        assert!(fn_never.written_bytes <= 16);
        let fn_upto = store
            .put_first_zero_fact(&owner, &mask_upto, 0, &StopResult::UpTo(Nat::from_u64(7)))
            .unwrap();
        assert_eq!(fn_upto.d0_entry_rows, 1);
        let fn_rep = store
            .put_first_zero_fact(&owner, &mask_never, 0, &StopResult::Never)
            .unwrap();
        assert_eq!(fn_rep.total_rows, 0);
        assert_eq!(fn_rep.written_bytes, 0);
    }

    {
        let store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let got_never = store.get_first_zero_fact(&owner, &mask_never, 0).unwrap();
        let got_upto = store.get_first_zero_fact(&owner, &mask_upto, 0).unwrap();
        assert_eq!(got_never, Some(StopResult::Never));
        assert_ne!(got_never, Some(StopResult::UpTo(Nat::ZERO)));
        assert_ne!(got_never, Some(StopResult::UpTo(Nat::from_u64(7))));
        assert_eq!(got_upto, Some(StopResult::UpTo(Nat::from_u64(7))));
        assert_ne!(got_upto, Some(StopResult::Never));

        // Real D0 program NEVER vs UP_TO negative control across load_selected.
        let mut p_src = Pool::default();
        let (sink_pid, sink_ord) = encode(
            &[Node::Ordinary(Row::new(
                smallvec![0],
                &[] as &[u32],
                &[1u32] as &[u32],
            ))],
            &Limits::d0(),
        )
        .unwrap();
        let sink_sv = sink_ord.iter().position(|&v| v == 1).unwrap();
        let mut sink_init = vec![Nat::ZERO, Nat::ZERO];
        sink_init[sink_sv] = Nat::from_u64(5);
        let ir_sink = p_src.analyze(&sink_pid, &Limits::d0(), None).unwrap();
        let r_never = p_src
            .evaluate(&ir_sink, &sink_init, &Nat::from_u64(100), Some(sink_sv))
            .unwrap();
        assert_eq!(r_never.first_zero, StopResult::Never);

        let ir_1771 = p_src
            .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
            .unwrap();
        let r_upto = p_src
            .evaluate(
                &ir_1771,
                &[Nat::from_u64(1), Nat::from_u64(3), Nat::from_u64(1000)],
                &Nat::from_u64(100),
                Some(2),
            )
            .unwrap();
        assert_eq!(r_upto.first_zero, StopResult::UpTo(Nat::from_u64(100)));

        let mut store2 = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let _ = store2.save_pool_delta_stats(&mut p_src).unwrap();

        let mut p_dst = Pool::default();
        let sel = store2
            .load_selected(
                &mut p_dst,
                &[
                    (sink_pid.clone(), Limits::d0()),
                    (Nat::from_u64(1771), Limits::l0()),
                ],
            )
            .unwrap();
        assert_eq!(sel.matched_pids, 2);
        let ir_sink2 = p_dst.analyze(&sink_pid, &Limits::d0(), None).unwrap();
        let ir_1771_2 = p_dst
            .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
            .unwrap();
        assert_eq!(
            p_dst
                .evaluate(&ir_sink2, &sink_init, &Nat::from_u64(100), Some(sink_sv))
                .unwrap()
                .first_zero,
            StopResult::Never
        );
        assert_eq!(
            p_dst
                .evaluate(
                    &ir_1771_2,
                    &[Nat::from_u64(1), Nat::from_u64(3), Nat::from_u64(1000)],
                    &Nat::from_u64(100),
                    Some(2)
                )
                .unwrap()
                .first_zero,
            StopResult::UpTo(Nat::from_u64(100))
        );
        assert_eq!(p_dst.stats().ir_misses, 0);
        assert_eq!(p_dst.stats().matrix_misses, 0);
        assert_eq!(p_dst.stats().support_misses, 0);
        assert!(quick_check_ok(db.path()));
    }
}
