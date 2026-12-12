use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::d0::{compile_leaf_matrix, NatMatrix, UnipotentPlan};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_store::power_hier::{decode_power_plan_header, encode_power_plan_header};
use blind_store::{
    DiskStore, DiskWindow, SyncMode, SCHEMA_VERSION, SLOT_FIRST_ZERO, SLOT_HIER_DAG,
    SLOT_HIER_ORBIT, SLOT_HIER_PAYMENT, SLOT_HIER_STOP, SLOT_LEAF_OR_GUARD, SLOT_POWER_BASIS,
    SLOT_POWER_DOUBLING, SLOT_POWER_PLAN, SLOT_POWER_PRODUCT,
};
use rusqlite::Connection;
use smallvec::{smallvec, SmallVec};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static V5_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempV5Db {
    path: PathBuf,
}

impl TempV5Db {
    fn new(tag: &str) -> Self {
        let mut path = std::env::temp_dir();
        let seq = V5_SEQ.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        path.push(format!("blind_wal_v5_{tag}_{seq}_{stamp}.sqlite"));
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempV5Db {
    fn drop(&mut self) {
        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", self.path.display()));
        }
    }
}

fn enc_pid_ord(nodes: &[Node]) -> (Nat, Vec<u32>) {
    encode(nodes, &Limits::default()).unwrap()
}

fn enc_pid(nodes: &[Node]) -> Nat {
    enc_pid_ord(nodes).0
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

#[test]
fn v5_power_slots_1_to_4_and_first_zero_slot6_zero_miss_reload() {
    let db = TempV5Db::new("power_and_fz");

    // 1. Fibonacci 3-var (CayleyHamilton + product slot=1 + poly_ladder slot=4)
    let fib_pid = enc_pid(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0]),
        ord(&[2], &[], &[1]),
    ]);
    // 2. Unipotent 13-var (PreparedMatrix + UnipotentPlan slot=3 + powers slot=4)
    let mut uni_nodes = Vec::new();
    for i in (0..12u32).rev() {
        uni_nodes.push(ord(&[i], &[], &[12]));
        if i + 1 < 12 {
            uni_nodes.push(ord(&[12], &[], &[i, i + 1]));
        } else {
            uni_nodes.push(ord(&[12], &[], &[i]));
        }
    }
    let uni_pid = enc_pid(&uni_nodes);
    // 3. 5-var cyclic D0 at T=40 (n=5, steps=40 < CH thresh 64 -> doubling_ladder slot=2)
    let wide_pid = enc_pid(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0, 3]),
        ord(&[2], &[], &[4]),
        ord(&[3], &[], &[0]),
        ord(&[4], &[], &[1]),
    ]);
    // 4. Pure D0 sink (first_zero Never + Found slot=6)
    let sink_pid = enc_pid(&[ord(&[0], &[], &[1])]);

    let t40 = Nat::from_u64(40);
    let t200 = Nat::from_u64(200);
    let t512 = Nat::from_u64(2)
        .pow_u64_budget(120, &Default::default())
        .unwrap()
        .add_u64(7);

    let (fib_res, uni_res, wide_res, sink_never);
    {
        let mut pool = Pool::default();
        let ir_fib = pool.analyze(&fib_pid, &Limits::default(), None).unwrap();
        let ir_uni = pool.analyze(&uni_pid, &Limits::default(), None).unwrap();
        let ir_wide = pool.analyze(&wide_pid, &Limits::default(), None).unwrap();
        let ir_sink = pool.analyze(&sink_pid, &Limits::default(), None).unwrap();

        fib_res = pool
            .evaluate(&ir_fib, &[Nat::ONE, Nat::ONE, Nat::ZERO], &t200, Some(0))
            .unwrap();
        let uni_in: Vec<Nat> = (1..=13).map(Nat::from_u64).collect();
        uni_res = pool.evaluate(&ir_uni, &uni_in, &t512, Some(0)).unwrap();
        let wide_in = vec![Nat::ONE; 5];
        wide_res = pool.evaluate(&ir_wide, &wide_in, &t40, None).unwrap();
        sink_never = pool
            .evaluate(&ir_sink, &[Nat::ZERO, Nat::from_u64(5)], &t200, Some(1))
            .unwrap();
        assert_eq!(fib_res.first_zero, StopResult::Never);
        assert_eq!(sink_never.first_zero, StopResult::Never);

        // Add one unrelated program so load_selected selectivity is exercised too.
        let ir_unrel = pool
            .analyze(&Nat::from_u64(7), &Limits::default(), None)
            .unwrap();
        let _ = pool
            .evaluate(
                &ir_unrel,
                &[Nat::from_u64(2), Nat::from_u64(3)],
                &t200,
                Some(0),
            )
            .unwrap();

        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        assert_eq!(store.schema_version().unwrap(), SCHEMA_VERSION);
        let delta = store.save_pool_delta_stats(&mut pool).unwrap();
        assert!(delta.d0_entry_rows > 0);
        assert_eq!(
            store.save_pool_delta_stats(&mut pool).unwrap().total_rows,
            0
        );

        assert!(store.d0_entry_count(Some(SLOT_POWER_PRODUCT)).unwrap() >= 1);
        assert!(store.d0_entry_count(Some(SLOT_POWER_DOUBLING)).unwrap() >= 1);
        assert!(store.d0_entry_count(Some(SLOT_POWER_PLAN)).unwrap() >= 2);
        assert!(store.d0_entry_count(Some(SLOT_POWER_BASIS)).unwrap() >= 2);
        assert!(store.d0_entry_count(Some(SLOT_FIRST_ZERO)).unwrap() >= 2);
        store.checkpoint_truncate().unwrap();
    }

    // Cold reload via load_selected: 0 misses on MatrixPowerCache, SupportGraph, and first_zero!
    {
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let mut cold = Pool::default();
        let targets = vec![
            (fib_pid.clone(), Limits::default()),
            (uni_pid.clone(), Limits::default()),
            (wide_pid.clone(), Limits::default()),
            (sink_pid.clone(), Limits::default()),
        ];
        let ls = store.load_selected(&mut cold, &targets).unwrap();
        assert_eq!(ls.matched_pids, 4);
        assert!(ls.entries_loaded >= 6);
        assert!(!cold.has_dirty());

        let ir_fib = cold.analyze(&fib_pid, &Limits::default(), None).unwrap();
        let ir_uni = cold.analyze(&uni_pid, &Limits::default(), None).unwrap();
        let ir_wide = cold.analyze(&wide_pid, &Limits::default(), None).unwrap();
        let ir_sink = cold.analyze(&sink_pid, &Limits::default(), None).unwrap();

        let got_fib = cold
            .evaluate(&ir_fib, &[Nat::ONE, Nat::ONE, Nat::ZERO], &t200, Some(0))
            .unwrap();
        let got_wide = cold
            .evaluate(&ir_wide, &vec![Nat::ONE; 5], &t40, None)
            .unwrap();
        let got_sink = cold
            .evaluate(&ir_sink, &[Nat::ZERO, Nat::from_u64(5)], &t200, Some(1))
            .unwrap();

        assert_eq!(got_fib, fib_res);
        assert_eq!(got_wide, wide_res);
        assert_eq!(got_sink, sink_never);

        assert_eq!(cold.stats().ir_misses, 0);
        assert_eq!(cold.stats().matrix_misses, 0);
        assert_eq!(cold.stats().support_misses, 0);
        assert_eq!(cold.power_cache().plan_misses, 0);
        assert_eq!(cold.power_cache().product_misses, 0);
        assert!(cold.power_cache().product_hits >= 2);
        assert_eq!(cold.first_zero_misses(), 0);
        assert!(cold.first_zero_hits() >= 2);

        // `uni_pid` (TransientPeelPlan with unipotent core) reloads with 0 plan_misses and hits plans.
        let uni_in: Vec<Nat> = (1..=13).map(Nat::from_u64).collect();
        let got_uni = cold.evaluate(&ir_uni, &uni_in, &t512, Some(0)).unwrap();
        assert_eq!(got_uni, uni_res);
        assert_eq!(cold.power_cache().plan_misses, 0);
        assert!(cold.power_cache().plan_hits >= 1);

        // Evaluating fib at a new horizon T=201 reuses hydrated CayleyHamiltonPlan (0 plan_misses).
        let t201 = Nat::from_u64(201);
        let hits_before = cold.power_cache().plan_hits;
        let fib201 = cold
            .evaluate(&ir_fib, &[Nat::ONE, Nat::ONE, Nat::ZERO], &t201, Some(0))
            .unwrap();
        assert_eq!(fib201.first_zero, StopResult::Never);
        assert_eq!(cold.power_cache().plan_misses, 0);
        assert_eq!(cold.power_cache().plan_hits, hits_before + 1);

        // Incremental delta save after extending fib's poly_ladder / products writes only the delta.
        assert!(store.save_pool_delta_stats(&mut cold).unwrap().total_rows > 0);
        assert_eq!(
            store.save_pool_delta_stats(&mut cold).unwrap().total_rows,
            0
        );
    }

    // Also verify `UnipotentPlan` header codec + `PreparedMatrix` + `TransientPeelPlan` roundtrip.
    {
        let mut d = vec![Nat::ZERO; 25];
        for i in 0..5 {
            d[i * 5 + i] = Nat::ONE;
            if i + 1 < 5 {
                d[(i + 1) * 5 + i] = Nat::ONE;
            }
        }
        let uni_mat = NatMatrix::from_dense(5, 5, d);
        let mut uplan = UnipotentPlan::detect(&uni_mat).unwrap();
        uplan.build_powers(&Default::default(), 1 << 20);
        let plan = blind_core::d0::MatrixPowerPlan {
            prepared: None,
            transient: None,
            unipotent: Some(uplan.clone()),
            ch: None,
            doubling_ladder: Vec::new(),
        };
        let hdr = encode_power_plan_header(&plan);
        let dec = decode_power_plan_header(&hdr).unwrap();
        let dec_u = dec.unipotent.unwrap();
        assert_eq!(dec_u.width, uplan.width);
        assert_eq!(dec_u.degree, uplan.degree);
        assert_eq!(dec_u.nilpotent, uplan.nilpotent);
    }
}

#[test]
fn v5_slot80_leaf_sharing_and_wide_guard_flow_zero_miss_reload() {
    let db = TempV5Db::new("slot80_leaf_gf");

    // Two distinct PIDs sharing the exact same LeafMatrixHash (<= 8 relevant vars).
    let pid_a = enc_pid(&[
        ord(&[1], &[0], &[2]),
        ord(&[2], &[0], &[1]),
        ord(&[3], &[], &[]),
    ]);
    let pid_b = enc_pid(&[
        ord(&[1], &[0], &[2]),
        ord(&[1], &[0, 3], &[2]),
        ord(&[2], &[0], &[1]),
        ord(&[3], &[], &[]),
    ]);
    // Wide guarded D0 (> 8 relevant guard vars -> GuardKey::Ir fallback).
    let mut wide_ops = Vec::new();
    for i in 0..9u32 {
        wide_ops.push(ord(&[i], &[(i + 1) % 9], &[(i + 2) % 9]));
    }
    let wide_gf_pid = enc_pid(&wide_ops);

    let init4 = vec![
        Nat::from_u64(5),
        Nat::from_u64(7),
        Nat::from_u64(0),
        Nat::from_u64(9),
    ];
    let init9 = vec![Nat::from_u64(4); 9];
    let t25 = Nat::from_u64(25);
    let (exp_a, exp_wide, lm_hash);
    {
        let mut pool = Pool::default();
        let ir_b = pool.analyze(&pid_b, &Limits::default(), None).unwrap();
        let ir_a = pool.analyze(&pid_a, &Limits::default(), None).unwrap();
        let ir_w = pool
            .analyze(&wide_gf_pid, &Limits::default(), None)
            .unwrap();
        lm_hash = compile_leaf_matrix(ir_a.flat_ops().unwrap(), ir_a.width, 8)
            .unwrap()
            .hash;

        let _ = pool.evaluate(&ir_b, &init4, &t25, None).unwrap();
        exp_a = pool.evaluate(&ir_a, &init4, &t25, None).unwrap();
        exp_wide = pool.evaluate(&ir_w, &init9, &t25, Some(0)).unwrap();

        let mut store = DiskStore::open(db.path()).unwrap();
        let delta = store.save_pool_delta_stats(&mut pool).unwrap();
        assert!(delta.d0_entry_rows >= 4);
        assert!(store.d0_entry_count(Some(SLOT_LEAF_OR_GUARD)).unwrap() >= 4);
        assert_eq!(
            store.save_pool_delta_stats(&mut pool).unwrap().total_rows,
            0
        );
    }

    // Selective reload of pid_a + wide_gf_pid yields 0 guard_face_misses!
    {
        let mut store = DiskStore::open(db.path()).unwrap();
        let mut cold = Pool::default();
        let ls = store
            .load_selected(
                &mut cold,
                &[
                    (pid_a.clone(), Limits::default()),
                    (wide_gf_pid.clone(), Limits::default()),
                ],
            )
            .unwrap();
        assert_eq!(ls.matched_pids, 2);

        let ir_a = cold.analyze(&pid_a, &Limits::default(), None).unwrap();
        let ir_w = cold
            .analyze(&wide_gf_pid, &Limits::default(), None)
            .unwrap();
        let got_a = cold.evaluate(&ir_a, &init4, &t25, None).unwrap();
        let got_w = cold.evaluate(&ir_w, &init9, &t25, Some(0)).unwrap();

        assert_eq!(got_a, exp_a);
        assert_eq!(got_w, exp_wide);
        assert_eq!(cold.stats().guard_face_misses, 0);
        assert_eq!(cold.stats().guard_face_hits, 2);
        assert_eq!(
            cold.lookup_leaf_matrix_pid(&lm_hash),
            Some(&pid_b.min(pid_a))
        );
        assert_eq!(
            store.save_pool_delta_stats(&mut cold).unwrap().total_rows,
            0
        );
    }
}

#[test]
fn v5_hier_entries_slots_100_to_103_and_decomp_ram_only() {
    let db = TempV5Db::new("hier_slots_100_103");
    let huge = Nat::from_decimal_str("79228162514264337593543950336").unwrap();

    // slot=100 (dag_bound) + slot=101 (support_edges)
    let (dag_pid, dag_ord) = enc_pid_ord(&[
        call(1, &[], &[2], vec![ord(&[3], &[], &[4])]),
        ord(&[0], &[], &[1]),
        ord(&[4], &[], &[5]),
    ]);
    let dag_map = |orig: u32| dag_ord.iter().position(|&v| v == orig).unwrap();
    let dag_sv1 = dag_map(1);
    let dag_sv2 = dag_map(2);
    let dag_sv5 = dag_map(5);
    // slot=101 (date_slices)
    let p10279 = Nat::from_decimal_str("10279734969952476039292748565").unwrap();
    // slot=102 (PaymentShape + CachedCalendar + CompiledCalendar)
    let pid404 = Nat::from_u64(404_869_981_285_672_165);
    // slot=103 (ChildOrbit): parent delta + autonomous child
    let (orbit_pid, orb_ord) = enc_pid_ord(&[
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
    // Multi-component D0 for verifying decomp_cache stays RAM-only.
    let multi_pid = enc_pid(&[
        ord(&[0], &[], &[1]),
        ord(&[1], &[], &[0]),
        ord(&[2], &[], &[3]),
        ord(&[3], &[], &[2]),
    ]);

    let raw_dag_in = [0u64, 1, 1, 0, 5, 1];
    let dag_in: Vec<Nat> = dag_ord
        .iter()
        .map(|&orig| Nat::from_u64(raw_dag_in[orig as usize]))
        .collect();
    let in10279 = [1u64, 0, 64, 0, 1, 0, 0, 0, 1, 0, 0, 0].map(Nat::from_u64);
    let in404 = [16385u64, 0, 2, 0, 1, 1, 0].map(Nat::from_u64);
    let raw_orb_in = [5u64, 2, 0, 0, 9, 13, 0, 0];
    let orb_in: Vec<Nat> = orb_ord
        .iter()
        .map(|&orig| Nat::from_u64(raw_orb_in[orig as usize]))
        .collect();
    let h19 = Nat::from_u128((1u128 << 96) + 19);

    let (r_dag, r_10279, r_404, r_orb);
    {
        let mut pool = Pool::default();
        let ir_dag = pool.analyze(&dag_pid, &Limits::default(), None).unwrap();
        let ir_10279 = pool.analyze(&p10279, &Limits::default(), None).unwrap();
        let ir_404 = pool.analyze(&pid404, &Limits::default(), None).unwrap();
        let ir_orb = pool.analyze(&orbit_pid, &Limits::default(), None).unwrap();
        let ir_multi = pool.analyze(&multi_pid, &Limits::default(), None).unwrap();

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
        r_dag = pool
            .evaluate(&ir_dag, &dag_in, &huge, Some(dag_sv2))
            .unwrap();
        r_10279 = pool
            .first_zero_until(&ir_10279, &in10279, &huge, 4)
            .unwrap();
        assert_eq!(r_10279, StopResult::Found(Nat::ONE));
        r_404 = pool.evaluate(&ir_404, &in404, &h19, None).unwrap();
        r_orb = pool.evaluate(&ir_orb, &orb_in, &h19, Some(orb_sv)).unwrap();
        let _ = pool
            .evaluate(&ir_multi, &[Nat::ONE; 4], &Nat::from_u64(10), None)
            .unwrap();

        let mut store = DiskStore::open(db.path()).unwrap();
        let delta = store.save_pool_delta_stats(&mut pool).unwrap();
        assert!(delta.total_rows > 0);
        assert_eq!(
            store.save_pool_delta_stats(&mut pool).unwrap().total_rows,
            0
        );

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
            assert!(cnt >= 1, "expected hier_entries rows for slot={slot}");
        }
        // decomp_cache must NEVER be persisted as a table or slot.
        let decomp_tbl: i64 = conn
            .query_row(
                "SELECT COUNT(*) FROM sqlite_master WHERE name LIKE '%decomp%'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(decomp_tbl, 0);
    }

    // Cold reload via load_selected AND load_into_pool preserves exact HierEntry caches + 0 delta on repeat.
    for use_selected in [true, false] {
        let mut store = DiskStore::open(db.path()).unwrap();
        let mut cold = Pool::default();
        if use_selected {
            let ls = store
                .load_selected(
                    &mut cold,
                    &[
                        (dag_pid.clone(), Limits::default()),
                        (p10279.clone(), Limits::default()),
                        (pid404.clone(), Limits::default()),
                        (orbit_pid.clone(), Limits::default()),
                    ],
                )
                .unwrap();
            assert_eq!(ls.matched_pids, 4);
            assert!(ls.entries_loaded >= 4);
        } else {
            assert!(store.load_into_pool(&mut cold).unwrap() >= 4);
        }
        assert!(!cold.has_dirty());

        let ir_dag = cold.analyze(&dag_pid, &Limits::default(), None).unwrap();
        let ir_10279 = cold.analyze(&p10279, &Limits::default(), None).unwrap();
        let ir_404 = cold.analyze(&pid404, &Limits::default(), None).unwrap();
        let ir_orb = cold.analyze(&orbit_pid, &Limits::default(), None).unwrap();

        assert_eq!(
            cold.first_zero_until(&ir_dag, &dag_in, &huge, dag_sv1)
                .unwrap(),
            StopResult::Found(Nat::ONE)
        );
        assert_eq!(
            cold.first_zero_until(&ir_dag, &dag_in, &huge, dag_sv5)
                .unwrap(),
            StopResult::Never
        );
        assert_eq!(
            cold.evaluate(&ir_dag, &dag_in, &huge, Some(dag_sv2))
                .unwrap(),
            r_dag
        );
        assert_eq!(
            cold.first_zero_until(&ir_10279, &in10279, &huge, 4)
                .unwrap(),
            r_10279
        );
        assert_eq!(cold.evaluate(&ir_404, &in404, &h19, None).unwrap(), r_404);
        assert_eq!(
            cold.evaluate(&ir_orb, &orb_in, &h19, Some(orb_sv)).unwrap(),
            r_orb
        );
        assert!(cold.hier_entries().count() >= 4);
        assert_eq!(
            store.save_pool_delta_stats(&mut cold).unwrap().total_rows,
            0
        );
    }

    // Verify prune_lru cleans up hier_entries and d0_entries down to 0 bytes.
    let mut store = DiskStore::open(db.path()).unwrap();
    let before = store.stats().unwrap();
    assert!(before.total_payload_bytes > 0);
    assert!(store.prune_lru(0).unwrap() > 0);
    assert_eq!(store.stats().unwrap().total_payload_bytes, 0);
    assert_eq!(store.d0_entry_count(None).unwrap(), 0);
}

#[test]
fn v5_disk_window_end_to_end_with_literal_parity() {
    let db = TempV5Db::new("window_e2e");
    let pids: Vec<Nat> = (1u64..=70).map(|i| Nat::from_u64(i * 11 + 3)).collect();
    let mut expected = Vec::new();
    {
        let mut win = DiskWindow::open_with_sync(db.path(), SyncMode::Full).unwrap();
        let mut pool = Pool::new(PoolConfig::default());
        for pid in &pids {
            let ir = pool.analyze(pid, &Limits::default(), None).unwrap();
            let init = vec![Nat::from_u64(3); ir.width];
            let res = pool
                .evaluate(&ir, &init, &Nat::from_u64(12), Some(0))
                .unwrap();
            let lit = eval_region_literal(
                &ir,
                &init,
                &Nat::from_u64(12),
                Some(0),
                &pool.config().bit_budget,
            )
            .unwrap();
            assert_eq!(res, lit);
            expected.push((pid.clone(), init, res));
            let _ = win.record_pid(&mut pool).unwrap();
        }
        let _ = win.finish(&mut pool).unwrap();
        assert!(!pool.has_dirty());
        assert!(win.stats().total_flushes >= 1);
    }

    let win = DiskWindow::open_with_sync(db.path(), SyncMode::Full).unwrap();
    let mut pool2 = Pool::default();
    let reqs: Vec<_> = pids
        .iter()
        .map(|p| (p.clone(), Limits::default()))
        .collect();
    let ls = win.load_selected(&mut pool2, &reqs).unwrap();
    assert_eq!(ls.matched_pids, 70);
    for (pid, init, exp) in &expected {
        let ir = pool2.analyze(pid, &Limits::default(), None).unwrap();
        let got = pool2
            .evaluate(&ir, init, &Nat::from_u64(12), Some(0))
            .unwrap();
        assert_eq!(&got, exp);
    }
    assert_eq!(pool2.stats().ir_misses, 0);
}

#[test]
fn v5_region_ports_preserve_rc12_bytes() {
    use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, PortSignature};
    use blind_store::codec_bin::{decode_region, encode_region};
    // Golden payloads from d455ffe. Check the original hash, port order and
    // ULEB lengths independently of the current writer and reader.
    let nested = lower_tree(&[call(0, &[1], &[2], vec![ord(&[3], &[4], &[5])])]).unwrap();
    let wide = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[63], &[64]),
            CompactOp::from_slices(&[64], &[], &[171]),
        ],
        172,
    );
    let nested_bytes: &[u8] = &[
        122, 224, 223, 66, 26, 233, 250, 202, 242, 169, 153, 130, 100, 238, 220, 10, 6, 1, 6, 4, 0,
        1, 3, 4, 2, 0, 3, 4, 0, 2, 3, 5, 2, 2, 5, 1, 1, 0, 1, 1, 1, 2, 3, 3, 4, 5, 142, 251, 129,
        177, 41, 155, 104, 207, 179, 67, 206, 64, 208, 148, 58, 76, 3, 0, 2, 2, 0, 1, 1, 0, 2, 0,
        2, 1, 2, 1, 0, 1, 1, 1, 1, 0, 1, 2,
    ];
    let wide_bytes: &[u8] = &[
        18, 118, 161, 65, 213, 3, 70, 75, 218, 150, 138, 137, 11, 179, 23, 206, 172, 1, 0, 2, 3, 0,
        63, 64, 2, 0, 64, 3, 0, 64, 171, 1, 1, 171, 1, 1, 0, 2, 1, 1, 1, 0, 63, 64, 1, 0, 1, 64,
        171, 1,
    ];
    for (ir, bytes) in [(&nested, nested_bytes), (&wide, wide_bytes)] {
        assert_eq!(encode_region(ir), bytes);
        let decoded = decode_region(bytes).unwrap();
        assert_eq!(&decoded, ir);
        assert_eq!(decoded.approx_bytes(), ir.approx_bytes());
    }

    // Public from_vecs historically also accepted repeated or unsorted IDs.
    let mut legacy = (*nested).clone();
    legacy.ports = PortSignature::from_vecs(
        6,
        vec![0, 1, 3, 4],
        vec![3, 0],
        vec![0, 2, 3, 5],
        vec![2, 5, 5],
    );
    assert!(legacy.ports.consumes().eq([3, 0]));
    assert!(legacy.ports.write_only().eq([2, 5, 5]));
    assert_eq!(legacy.ports.consumes_mask, 0b1001);
    let encoded = encode_region(&legacy);
    let decoded = decode_region(&encoded).unwrap();
    assert_eq!(*decoded, legacy);
    assert_eq!(encode_region(&decoded), encoded);
}

#[test]
fn v5_periodic_d0_rebuilds_certificate_without_losing_links_or_stop() {
    let seq: Vec<_> = (0..24u64)
        .map(|k| Nat::from_u64((k / 4 + 1).pow(3)))
        .collect();
    let desc = blind_core::l0::try_synthesize_quasi_polynomial_pascal(&seq, None).unwrap();
    let pid = Nat::from_decimal_str(&desc.pid).unwrap();
    let db = TempV5Db::new("period");
    let lim = Limits::d0();
    let steps = Nat::from_u64(1_000_000_001);
    let mut pool = Pool::default();
    let ir = pool.analyze(&pid, &lim, None).unwrap();
    let mat = NatMatrix::from_d0_ops(ir.flat_ops().unwrap(), ir.width);
    let x = vec![Nat::ONE; ir.width];
    let zero = mat
        .data
        .chunks_exact(ir.width)
        .position(|row| row.iter().all(Nat::is_zero))
        .unwrap();
    let live = desc.output_var;
    let full = pool.evaluate(&ir, &x, &steps, None).unwrap();
    assert_eq!(
        full.values,
        mat.apply_power(&x, &steps, &Default::default()).unwrap()
    );
    assert_eq!(pool.evaluate(&ir, &x, &steps, Some(live)).unwrap(), full);
    let stopped = pool.evaluate(&ir, &x, &steps, Some(zero)).unwrap();
    assert_eq!(stopped.first_zero, StopResult::Found(Nat::ONE));
    assert!(stopped.terminated);
    assert_eq!(pool.power_cache().plan_hits, 1);
    assert_eq!(pool.power_plan_entries().count(), 0);
    assert_eq!(pool.dirty_power_plan_entries().count(), 0);
    {
        let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
        store.save_pool_delta_stats(&mut pool).unwrap();
        assert_eq!(store.d0_entry_count(Some(SLOT_POWER_PLAN)).unwrap(), 0);
        store.checkpoint_truncate().unwrap();
    }
    let mut store = DiskStore::open_with_sync(db.path(), SyncMode::Full).unwrap();
    let mut cold = Pool::default();
    store
        .load_selected(&mut cold, &[(pid.clone(), lim)])
        .unwrap();
    let ir = cold.analyze(&pid, &lim, None).unwrap();
    assert_eq!(cold.get_d0_link(&ir.ir_hash).unwrap().0, mat.hash);
    let canonical = enc_pid(&blind_codec::decode(&pid, &lim, None).unwrap());
    assert_eq!(cold.lookup_matrix_pid(&mat.hash), Some(&canonical));
    assert_eq!(cold.evaluate(&ir, &x, &steps, Some(zero)).unwrap(), stopped);
    assert_eq!(cold.evaluate(&ir, &x, &steps, Some(live)).unwrap(), full);
    assert_eq!(cold.evaluate(&ir, &x, &steps, None).unwrap(), full);
    assert_eq!(cold.stats().matrix_misses, 0);
    assert_eq!(cold.first_zero_misses(), 0);
    assert_eq!(
        (cold.power_cache().plan_misses, cold.power_cache().plan_hits),
        (1, 1)
    );
    assert_eq!(
        store.save_pool_delta_stats(&mut cold).unwrap().total_rows,
        0
    );
}
