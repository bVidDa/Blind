use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalResult, Pool, StopResult};
use blind_store::{
    DiskStore, DiskWindow, SyncMode, SCHEMA_VERSION, SLOT_FIRST_ZERO, SLOT_HIER_DAG,
    SLOT_HIER_ORBIT, SLOT_HIER_PAYMENT, SLOT_HIER_STOP, SLOT_LEAF_OR_GUARD, SLOT_POWER_BASIS,
    SLOT_POWER_DOUBLING, SLOT_POWER_PLAN, SLOT_POWER_PRODUCT, SLOT_SUPPORT_ORBIT,
};
use rusqlite::{params, Connection};
use smallvec::{smallvec, SmallVec};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static SCALE_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempScaleDb(PathBuf);

impl TempScaleDb {
    fn new(tag: &str) -> Self {
        let pid = std::process::id();
        let seq = SCALE_SEQ.fetch_add(1, Ordering::Relaxed);
        let ns = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        Self(std::env::temp_dir().join(format!("blind_scale_{tag}_{pid}_{seq}_{ns}.sqlite")))
    }
    fn path(&self) -> &Path {
        &self.0
    }
    fn wal_path(&self) -> PathBuf {
        PathBuf::from(format!("{}-wal", self.0.display()))
    }
}

impl Drop for TempScaleDb {
    fn drop(&mut self) {
        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", self.0.display()));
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

fn enc(nodes: &[Node]) -> (Nat, Vec<u32>) {
    encode(nodes, &Limits::default()).unwrap()
}

fn pct(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        0.0
    } else {
        sorted[((sorted.len() as f64 * p) as usize).min(sorted.len() - 1)]
    }
}

struct WitnessCase {
    pid: Nat,
    init: Vec<Nat>,
    steps: Nat,
    sv: Option<usize>,
    expected: EvalResult,
    summarize: bool,
}

struct WitnessSuite {
    cases: Vec<WitnessCase>,
    targets: Vec<(Nat, Limits)>,
    dag_pid: Nat,
    dag_in: Vec<Nat>,
    dag_sv1: usize,
    dag_sv5: usize,
    huge: Nat,
}

fn run_witness_evals(pool: &mut Pool, w: &WitnessSuite) {
    let ir_dag = pool.analyze(&w.dag_pid, &Limits::default(), None).unwrap();
    assert_eq!(
        pool.first_zero_until(&ir_dag, &w.dag_in, &w.huge, w.dag_sv1)
            .unwrap(),
        StopResult::Found(Nat::ONE)
    );
    assert_eq!(
        pool.first_zero_until(&ir_dag, &w.dag_in, &w.huge, w.dag_sv5)
            .unwrap(),
        StopResult::Never
    );

    // Evaluate D0 product/doubling/first-zero cases before uni_pid (TransientPeelPlan).
    for (idx, c) in w.cases.iter().enumerate() {
        let ir = pool.analyze(&c.pid, &Limits::default(), None).unwrap();
        let got = pool.evaluate(&ir, &c.init, &c.steps, c.sv).unwrap();
        assert_eq!(got, c.expected, "witness idx={idx} mismatch");
        if c.summarize {
            let _ = pool.get_or_build_child_summary(&ir);
        }
        if idx == 2 {
            assert_eq!(pool.power_cache().product_misses, 0, "cold product_misses");
            assert!(pool.power_cache().product_hits >= 2, "cold product_hits");
        }
    }
}

fn seed_witness_suite(pool: &mut Pool) -> WitnessSuite {
    let fib_pid = enc(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0]),
        ord(&[2], &[], &[1]),
    ])
    .0;
    let wide_pid = enc(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0, 3]),
        ord(&[2], &[], &[4]),
        ord(&[3], &[], &[0]),
        ord(&[4], &[], &[1]),
    ])
    .0;
    let sink_pid = enc(&[ord(&[0], &[], &[1])]).0;

    let mut uni_nodes = Vec::new();
    for i in (0..12u32).rev() {
        uni_nodes.push(ord(&[i], &[], &[12]));
        uni_nodes.push(if i + 1 < 12 {
            ord(&[12], &[], &[i, i + 1])
        } else {
            ord(&[12], &[], &[i])
        });
    }
    let uni_pid = enc(&uni_nodes).0;

    let pid_a = enc(&[
        ord(&[1], &[0], &[2]),
        ord(&[2], &[0], &[1]),
        ord(&[3], &[], &[]),
    ])
    .0;
    let pid_b = enc(&[
        ord(&[1], &[0], &[2]),
        ord(&[1], &[0, 3], &[2]),
        ord(&[2], &[0], &[1]),
        ord(&[3], &[], &[]),
    ])
    .0;
    let wide_gf_ops: Vec<Node> = (0..9u32)
        .map(|i| ord(&[i], &[(i + 1) % 9], &[(i + 2) % 9]))
        .collect();
    let wide_gf_pid = enc(&wide_gf_ops).0;

    let (dag_pid, dag_ord) = enc(&[
        call(1, &[], &[2], vec![ord(&[3], &[], &[4])]),
        ord(&[0], &[], &[1]),
        ord(&[4], &[], &[5]),
    ]);
    let dag_map = |orig: u32| dag_ord.iter().position(|&v| v == orig).unwrap();
    let (dag_sv1, dag_sv2, dag_sv5) = (dag_map(1), dag_map(2), dag_map(5));

    let p10279 = Nat::from_decimal_str("10279734969952476039292748565").unwrap();
    let pid404 = Nat::from_u64(404_869_981_285_672_165);
    let (orbit_pid, orb_ord) = enc(&[
        ord(&[0, 1], &[], &[2, 3]),
        call(
            2,
            &[],
            &[4],
            vec![
                ord(&[5], &[], &[6]),
                ord(&[7], &[], &[5]),
                ord(&[6], &[], &[7]),
            ],
        ),
        ord(&[3], &[], &[1]),
    ]);
    let orb_sv = orb_ord.iter().position(|&v| v == 5).unwrap();

    let t25 = Nat::from_u64(25);
    let t40 = Nat::from_u64(40);
    let t200 = Nat::from_u64(200);
    let t512 = Nat::from_u64(2)
        .pow_u64_budget(120, &Default::default())
        .unwrap()
        .add_u64(7);
    let huge = Nat::from_decimal_str("79228162514264337593543950336").unwrap();
    let h19 = Nat::from_u128((1u128 << 96) + 19);

    let init4 = vec![
        Nat::from_u64(5),
        Nat::from_u64(7),
        Nat::ZERO,
        Nat::from_u64(9),
    ];
    let init9 = vec![Nat::from_u64(4); 9];
    let raw_dag_in = [0u64, 1, 1, 0, 5, 1];
    let dag_in: Vec<Nat> = dag_ord
        .iter()
        .map(|&o| Nat::from_u64(raw_dag_in[o as usize]))
        .collect();
    let mut in10279: Vec<Nat> = [1u64, 0, 64, 0, 1, 0, 0, 0, 1, 0, 0, 0]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let in404: Vec<Nat> = [16385u64, 0, 2, 0, 1, 1, 0]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let raw_orb_in = [5u64, 2, 0, 0, 9, 13, 0, 0];
    let orb_in: Vec<Nat> = orb_ord
        .iter()
        .map(|&o| Nat::from_u64(raw_orb_in[o as usize]))
        .collect();

    // Seed pid_b first so pid_a reuses the shared LeafMatrix/GuardFlowPlan (slot=80).
    let ir_b = pool.analyze(&pid_b, &Limits::default(), None).unwrap();
    let _ = pool.evaluate(&ir_b, &init4, &t25, None).unwrap();

    let ir_dag = pool.analyze(&dag_pid, &Limits::default(), None).unwrap();
    assert_eq!(
        pool.first_zero_until(&ir_dag, &dag_in, &huge, dag_sv1)
            .unwrap(),
        StopResult::Found(Nat::ONE)
    );
    assert_eq!(
        pool.first_zero_until(&ir_dag, &dag_in, &huge, dag_sv5)
            .unwrap(),
        StopResult::Never
    );

    // Warm the STOP slice on the full tower, then use a bounded input for state parity.
    let ir_10279 = pool.analyze(&p10279, &Limits::default(), None).unwrap();
    assert_eq!(
        pool.first_zero_until(&ir_10279, &in10279, &huge, 4)
            .unwrap(),
        StopResult::Found(Nat::ONE)
    );
    in10279[2] = Nat::from_u64(4);
    type WitnessSpec = (Nat, Vec<Nat>, Nat, Option<usize>, bool);
    let specs: Vec<WitnessSpec> = vec![
        (
            fib_pid,
            vec![Nat::ONE, Nat::ONE, Nat::ZERO],
            t200.clone(),
            Some(0),
            true,
        ),
        (wide_pid, vec![Nat::ONE; 5], t40, None, true),
        (
            sink_pid,
            vec![Nat::ZERO, Nat::from_u64(5)],
            t200,
            Some(1),
            true,
        ),
        (
            uni_pid,
            (1..=13).map(Nat::from_u64).collect(),
            t512,
            Some(0),
            false,
        ),
        (pid_a, init4, t25.clone(), None, false),
        (wide_gf_pid, init9, t25, Some(0), false),
        (
            dag_pid.clone(),
            dag_in.clone(),
            huge.clone(),
            Some(dag_sv2),
            false,
        ),
        (p10279, in10279, huge.clone(), Some(4), false),
        (pid404, in404, h19.clone(), None, false),
        (orbit_pid, orb_in, h19, Some(orb_sv), false),
    ];

    let mut cases = Vec::with_capacity(specs.len());
    let mut targets = Vec::with_capacity(specs.len());
    for (pid, init, steps, sv, summarize) in specs {
        let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
        let expected = pool.evaluate(&ir, &init, &steps, sv).unwrap();
        if summarize {
            let _ = pool.get_or_build_child_summary(&ir);
        }
        targets.push((pid.clone(), Limits::default()));
        cases.push(WitnessCase {
            pid,
            init,
            steps,
            sv,
            expected,
            summarize,
        });
    }
    WitnessSuite {
        cases,
        targets,
        dag_pid,
        dag_in,
        dag_sv1,
        dag_sv5,
        huge,
    }
}

fn verify_witness_cold(store: &mut DiskStore, w: &WitnessSuite) {
    let mut cold = Pool::default();
    let ls = store.load_selected(&mut cold, &w.targets).unwrap();
    assert_eq!(ls.matched_pids, w.targets.len());
    assert!(!cold.has_dirty());

    run_witness_evals(&mut cold, w);

    let st = cold.stats();
    assert_eq!(st.ir_misses, 0, "cold ir_misses");
    assert_eq!(st.matrix_misses, 0, "cold matrix_misses");
    assert_eq!(st.support_misses, 0, "cold support_misses");
    assert_eq!(st.guard_face_misses, 0, "cold guard_face_misses");
    assert_eq!(st.summary_misses, 0, "cold summary_misses");
    assert_eq!(cold.power_cache().plan_misses, 0, "cold plan_misses");
    assert!(cold.power_cache().plan_hits >= 1, "cold plan_hits");
    assert_eq!(cold.first_zero_misses(), 0, "cold first_zero_misses");
    assert!(cold.hier_entries().count() >= 4, "cold hier_entries");

    let hot = store.save_pool_delta_stats(&mut cold).unwrap();
    assert_eq!(hot.total_rows, 0, "hot repeat wrote rows: {hot:?}");
    assert_eq!(hot.written_bytes, 0, "hot repeat wrote bytes: {hot:?}");
}

fn table_counts(conn: &Connection) -> (i64, i64, i64, i64, i64) {
    (
        conn.query_row("SELECT COUNT(*) FROM ir_programs", [], |r| r.get(0))
            .unwrap(),
        conn.query_row("SELECT COUNT(*) FROM matrices", [], |r| r.get(0))
            .unwrap(),
        conn.query_row("SELECT COUNT(*) FROM pid_index", [], |r| r.get(0))
            .unwrap(),
        conn.query_row("SELECT COUNT(*) FROM d0_entries", [], |r| r.get(0))
            .unwrap(),
        conn.query_row("SELECT COUNT(*) FROM hier_entries", [], |r| r.get(0))
            .unwrap(),
    )
}

fn run_scale_audit(bulk_pids: usize, tag: &str) -> (f64, f64, usize) {
    let db = TempScaleDb::new(tag);
    let (lim_l0, lim_d0) = (Limits::l0(), Limits::d0());
    let steps = Nat::from_u64(4);
    let mut probes: Vec<(Nat, Limits, Vec<Nat>, EvalResult)> = Vec::with_capacity(64);
    let probe_step = (bulk_pids / 64).max(1);

    let witness = {
        let mut win = DiskWindow::open_with_sync(db.path(), SyncMode::Normal).unwrap();
        let mut pool = Pool::default();
        let witness = seed_witness_suite(&mut pool);
        let _ = win.flush(&mut pool).unwrap();

        for idx in 1..=bulk_pids {
            let lim = if idx % 2 == 0 { lim_l0 } else { lim_d0 };
            let pid = Nat::from_u64(idx as u64);
            let ir = pool.analyze(&pid, &lim, None).unwrap();
            let init = vec![Nat::from_u64(2); ir.width];
            let is_probe = (idx - 1) % probe_step == 0 && probes.len() < 64;
            if idx <= 128 || is_probe {
                let res = pool.evaluate(&ir, &init, &steps, Some(0)).unwrap();
                if idx <= 16 {
                    let lit =
                        eval_region_literal(&ir, &init, &steps, Some(0), &pool.config().bit_budget)
                            .unwrap();
                    assert_eq!(res, lit, "literal parity pid={idx}");
                }
                if is_probe {
                    probes.push((pid, lim, init, res));
                }
            }
            if idx <= 128 {
                let _ = win.record_pid(&mut pool).unwrap();
            } else if idx % 2048 == 0 {
                let _ = win.flush(&mut pool).unwrap();
            }
        }
        let _ = win.finish(&mut pool).unwrap();
        assert!(!pool.has_dirty());
        assert_eq!(win.store().schema_version().unwrap(), SCHEMA_VERSION);
        witness
    };

    let baseline_counts = {
        let store = DiskStore::open(db.path()).unwrap();
        for slot in [
            SLOT_POWER_PRODUCT,
            SLOT_POWER_DOUBLING,
            SLOT_POWER_PLAN,
            SLOT_POWER_BASIS,
            SLOT_SUPPORT_ORBIT,
            SLOT_FIRST_ZERO,
            SLOT_LEAF_OR_GUARD,
        ] {
            assert!(
                store.d0_entry_count(Some(slot)).unwrap() >= 1,
                "missing slot={slot}"
            );
        }
        let conn = Connection::open(db.path()).unwrap();
        for slot in [
            SLOT_HIER_DAG,
            SLOT_HIER_STOP,
            SLOT_HIER_PAYMENT,
            SLOT_HIER_ORBIT,
        ] {
            let cnt: i64 = conn
                .query_row(
                    "SELECT COUNT(*) FROM hier_entries WHERE slot = ?1",
                    [slot],
                    |r| r.get(0),
                )
                .unwrap();
            assert!(cnt >= 1, "missing hier slot={slot}");
        }
        let counts = table_counts(&conn);
        assert!(
            counts.2 >= bulk_pids as i64,
            "pid_index {} < {bulk_pids}",
            counts.2
        );
        counts
    };

    // Cold-restart load_selected latency audit across 64 uniformly spaced probes.
    let mut lat_ms = Vec::with_capacity(probes.len());
    {
        let mut store = DiskStore::open(db.path()).unwrap();
        let mut probe_pool = Pool::default();
        for (pid, lim, init, exp) in &probes {
            let t0 = Instant::now();
            let ls = store
                .load_selected(&mut probe_pool, &[(pid.clone(), *lim)])
                .unwrap();
            lat_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
            assert_eq!(ls.matched_pids, 1);
            let ir = probe_pool.analyze(pid, lim, None).unwrap();
            assert_eq!(
                &probe_pool.evaluate(&ir, init, &steps, Some(0)).unwrap(),
                exp
            );
        }
        assert_eq!(probe_pool.stats().ir_misses, 0);
        let _ = store.save_pool_delta_stats(&mut probe_pool).unwrap();
        for (pid, lim, init, exp) in &probes {
            let ir = probe_pool.analyze(pid, lim, None).unwrap();
            assert_eq!(
                &probe_pool.evaluate(&ir, init, &steps, Some(0)).unwrap(),
                exp
            );
        }
        let hot = store.save_pool_delta_stats(&mut probe_pool).unwrap();
        assert_eq!((hot.total_rows, hot.written_bytes), (0, 0));
    }
    lat_ms.sort_by(f64::total_cmp);
    let (p50_ms, p95_ms) = (pct(&lat_ms, 0.50), pct(&lat_ms, 0.95));
    assert!(p95_ms < 2.0, "load_selected p95={p95_ms:.4} ms >= 2.0 ms");

    // Cold-restart 0-miss check across all v5 caches + 0-byte hot repeat.
    {
        let mut store = DiskStore::open(db.path()).unwrap();
        verify_witness_cold(&mut store, &witness);
    }

    // SyncMode::Full uncommitted rollback audit + PRAGMA quick_check = ok.
    {
        let store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        assert_eq!(store.sync_mode().unwrap(), SyncMode::Full);
    }
    {
        let mut raw = Connection::open(db.path()).unwrap();
        raw.pragma_update(None, "journal_mode", "WAL").unwrap();
        raw.pragma_update(None, "synchronous", "FULL").unwrap();
        let tx = raw.transaction().unwrap();
        tx.execute(
            "INSERT INTO ir_programs (ir_hash, width, depth, canonical_blob, updated_at)
             VALUES (?1, 99, 9, X'DEADBEEF', 999999999)",
            params![[0xEEu8; 16].as_slice()],
        )
        .unwrap();
        tx.execute(
            "INSERT INTO pid_index (pid_dec, limits_key, ir_hash, updated_at)
             VALUES ('999999999999', ?1, ?2, 999999999)",
            params![[0u8; 36].as_slice(), [0xEEu8; 16].as_slice()],
        )
        .unwrap();
        tx.execute(
            "INSERT INTO hier_entries (ir_hash, slot, entry_key, value, updated_at)
             VALUES (?1, 100, X'646167', X'00', 999999999)",
            params![[0xEEu8; 16].as_slice()],
        )
        .unwrap();
    }
    assert!(quick_check_ok(db.path()), "quick_check after rollback");
    assert_eq!(
        table_counts(&Connection::open(db.path()).unwrap()),
        baseline_counts
    );
    {
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        verify_witness_cold(&mut store, &witness);
    }

    // prune_lru + checkpoint_truncate bounds audit.
    {
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let before = store.stats().unwrap();
        let cap = before.total_payload_bytes.saturating_sub(4096);
        assert!(store.prune_lru(cap).unwrap() > 0);
        let after = store.stats().unwrap();
        assert!(
            after.total_payload_bytes <= cap
                && after.total_payload_bytes < before.total_payload_bytes
        );
        store.checkpoint_truncate().unwrap();
        assert_eq!(std::fs::metadata(db.wal_path()).map_or(0, |m| m.len()), 0);
        assert!(quick_check_ok(db.path()), "quick_check after prune+ckpt");
    }

    (p50_ms, p95_ms, baseline_counts.2 as usize)
}

#[test]
fn scale_10k_wal_v5_fast_smoke() {
    let (p50, p95, pids) = run_scale_audit(10_000, "10k_smoke");
    assert!(pids >= 10_000);
    assert!(p95 < 2.0, "10k p95={p95:.4} ms (p50={p50:.4} ms)");
}

#[test]
#[ignore = "100k PID SQLite v5 WAL scale audit; run in --release"]
fn scale_100k_pids_sqlite_v5_wal_audit() {
    let t0 = Instant::now();
    let (p50, p95, pids) = run_scale_audit(100_000, "100k_audit");
    let elapsed_s = t0.elapsed().as_secs_f64();
    eprintln!(
        "scale_100k_audit: pids={pids} load_selected_p50_ms={p50:.4} load_selected_p95_ms={p95:.4} quick_check=ok elapsed_s={elapsed_s:.2}"
    );
    assert!(pids >= 100_000);
    assert!(p95 < 2.0);
}
