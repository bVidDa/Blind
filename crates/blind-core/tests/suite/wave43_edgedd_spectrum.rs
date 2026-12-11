use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::d0::edge_dd::{
    compile_edge_dd, count_relevant_guard_vars, format_edge_dd, parse_edge_dd, resynthesize_edge_dd,
};
use blind_core::d0::{synthesize_matrix, NatMatrix};
use blind_core::inspect::GrowthLaw;
use blind_core::l0::rational_spectrum::{
    analyze_rational_spectrum, berkowitz_charpoly, berkowitz_charpoly_nat,
    try_eval_cyclotomic_power,
};
use blind_core::Pool;
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn mat_from_u64(n: usize, data: &[u64]) -> NatMatrix {
    NatMatrix::from_dense(n, n, data.iter().copied().map(Nat::from_u64).collect())
}

fn jordan_mat(w: usize, diag: u64) -> NatMatrix {
    let mut data = vec![0u64; w * w];
    for r in 0..w {
        data[r * w + r] = diag;
        if r + 1 < w {
            data[r * w + r + 1] = 1;
        }
    }
    mat_from_u64(w, &data)
}

fn mat_pow_vec_ref(mat: &NatMatrix, x: &[Nat], exp: &Nat, bgt: &BitBudget) -> Vec<Nat> {
    let n = mat.rows;
    let mut acc = NatMatrix::identity(n);
    let mut base = mat.clone();
    let bits = exp.bit_len();
    for b in 0..bits {
        let is_set = match exp {
            Nat::Small(v) => b < 64 && ((v >> b) & 1) != 0,
            Nat::Big(bg) => bg.bit(b),
        };
        if is_set {
            acc = acc.mul_mat(&base, bgt).unwrap();
        }
        if b + 1 < bits {
            base = base.mul_mat(&base, bgt).unwrap();
        }
    }
    acc.mul_vec(x, bgt).unwrap()
}

#[test]
fn wave43_edge_dd_format_parse_and_resynthesis_k12_to_k32() {
    let bgt = BitBudget::default();
    let d0 = Limits::d0();

    for &k in &[12usize, 16, 24, 32] {
        let sink = (2 * k) as u32;
        let aux = (2 * k + 1) as u32;
        let width = 2 * k + 2;
        let mut ops = vec![op(&[aux], &[], &[])];
        for i in 0..k {
            ops.push(op(&[i as u32], &[(k + i) as u32], &[sink]));
        }
        assert_eq!(count_relevant_guard_vars(&ops, width), k);
        let ed = compile_edge_dd(&ops, width, None).expect("EdgeDd must compile");
        assert_eq!(ed.node_count(), k + 1);
        assert_eq!(ed.edge_count(), 2 * k + 1);

        // Format <-> parse roundtrip preserves exact EdgeDdHash.
        let txt = format_edge_dd(&ed);
        let parsed = parse_edge_dd(&txt).expect("parse_edge_dd must succeed");
        assert_eq!(parsed, ed);
        assert_eq!(parsed.hash, ed.hash);

        // O(k) resynthesis preserves exact EdgeDdHash & I/O without 2^k explosion.
        let syn = resynthesize_edge_dd(&ed, None).expect("resynthesize_edge_dd must succeed");
        assert_eq!(syn.auxiliaries, 0);
        assert_eq!(syn.ops.len(), k + 1);
        let ed_re = compile_edge_dd(&syn.ops, syn.width, None).expect("recompiled EdgeDd");
        assert_eq!(ed_re.hash, ed.hash);

        let dec_nodes = decode(&syn.pid, &d0, None).unwrap();
        let ir = lower_tree(&dec_nodes).unwrap();
        let mut pool = Pool::default();
        for mask_pat in [0u64, 1, 0x5555_5555, 0xAAAA_AAAA, u64::MAX] {
            let mut x0 = vec![Nat::ZERO; width];
            for i in 0..k {
                x0[i] = Nat::from_u64((i + 1) as u64);
                if ((mask_pat >> (i % 64)) & 1) != 0 {
                    x0[k + i] = Nat::ONE;
                }
            }
            x0[2 * k + 1] = Nat::from_u64(17);
            let want = ed.apply_state(&x0, &bgt).unwrap();
            let mut syn_x0 = vec![Nat::ZERO; syn.width];
            for (orig_i, val) in x0.iter().enumerate() {
                syn_x0[syn.indexmap[orig_i] as usize] = val.clone();
            }
            let got = pool.evaluate(&ir, &syn_x0, &Nat::ONE, None).unwrap();
            let got_prin: Vec<Nat> = syn
                .indexmap
                .iter()
                .map(|&idx| got.values[idx as usize].clone())
                .collect();
            assert_eq!(got_prin, want, "fanin mismatch for k={k}");
        }
    }
}

#[test]
fn wave43_edge_dd_dynamic_dag_general_resynthesis_exact_io() {
    let bgt = BitBudget::default();
    let d0 = Limits::d0();
    // Dynamic-guard program where op 0 clears guard v1 tested by op 1, plus 2-guard op.
    // Width = 5: v0..v4.
    let ops = vec![
        op(&[1], &[0], &[2]),
        op(&[3], &[1], &[4]),
        op(&[2], &[0, 3], &[4]),
    ];
    let ed = compile_edge_dd(&ops, 5, None).expect("dynamic EdgeDd must compile");
    let txt = format_edge_dd(&ed);
    let parsed = parse_edge_dd(&txt).expect("parse_edge_dd dynamic");
    assert_eq!(parsed.hash, ed.hash);

    let syn = resynthesize_edge_dd(&ed, None).expect("general DAG resynthesis must succeed");
    let dec = decode(&syn.pid, &d0, None).unwrap();
    let ir = lower_tree(&dec).unwrap();
    let mut pool = Pool::default();

    // Verify ALL 32 Boolean support patterns + multi-step (T = 1, 2, 3)!
    for mask in 0u32..32 {
        let x0: Vec<Nat> = (0..5)
            .map(|i| {
                if ((mask >> i) & 1) != 0 {
                    Nat::from_u64((i + 2) as u64)
                } else {
                    Nat::ZERO
                }
            })
            .collect();
        let mut syn_x0 = vec![Nat::ZERO; syn.width];
        for (i, v) in x0.iter().enumerate() {
            syn_x0[syn.indexmap[i] as usize] = v.clone();
        }
        let mut ref_st = x0.clone();
        for t in 1u64..=3 {
            ref_st = ed.apply_state(&ref_st, &bgt).unwrap();
            let got = pool
                .evaluate(&ir, &syn_x0, &Nat::from_u64(t), None)
                .unwrap();
            let got_prin: Vec<Nat> = syn
                .indexmap
                .iter()
                .map(|&idx| got.values[idx as usize].clone())
                .collect();
            assert_eq!(got_prin, ref_st, "dynamic DAG mismatch mask={mask} t={t}");
            // All auxiliary variables must be cleanly zeroed at cut!
            for (vi, val) in got.values.iter().enumerate() {
                if !syn.indexmap.contains(&(vi as u32)) {
                    assert!(
                        val.is_zero(),
                        "aux var {vi} not zeroed at mask={mask} t={t}"
                    );
                }
            }
        }
    }
}

#[test]
fn wave43_inspect_jordan_chain_polynomial_degree_propagation() {
    let mut pool = Pool::default();
    let d0 = Limits::d0();

    let expected_top = [
        (2usize, GrowthLaw::Affine),
        (3, GrowthLaw::Polynomial(2)),
        (4, GrowthLaw::Polynomial(3)),
        (5, GrowthLaw::Polynomial(4)),
        (6, GrowthLaw::Polynomial(5)),
    ];
    for (w, want_law) in expected_top {
        let j = jordan_mat(w, 1);
        let syn = synthesize_matrix(&j, None).unwrap();
        let cert = pool.inspect(&syn.pid, &d0, None).unwrap();
        let laws: Vec<GrowthLaw> = cert
            .components
            .iter()
            .map(|c| c.growth_law.clone())
            .collect();
        assert!(
            laws.contains(&want_law),
            "Jordan J_{w}(1) expected {want_law:?}, got {laws:?}"
        );
        // Verify full ladder Constant, Affine, Polynomial(2)..Polynomial(w-1) appears.
        assert!(laws.contains(&GrowthLaw::Constant));
        assert!(laws.contains(&GrowthLaw::Affine));
        for d in 2..w {
            assert!(
                laws.contains(&GrowthLaw::Polynomial(d)),
                "J_{w}(1) missing Polynomial({d}) in {laws:?}"
            );
        }
    }

    // Nilpotent Jordan chain J_4(0) must remain strictly Zero!
    let j0 = jordan_mat(4, 0);
    let syn0 = synthesize_matrix(&j0, None).unwrap();
    let cert0 = pool.inspect(&syn0.pid, &d0, None).unwrap();
    assert!(cert0
        .components
        .iter()
        .all(|c| c.growth_law == GrowthLaw::Zero));

    // Zero SCC fed by Polynomial(2) upstream inherits Polynomial(2) without incrementing!
    // x2' = x2 (Const), x1' = x1 + x2 (Affine), x0' = x0 + x1 (Poly(2)), x3' = x0 (Zero SCC -> Poly(2)).
    let m_zero_sink = mat_from_u64(
        4,
        &[
            1, 1, 0, 0, // x0' = x0 + x1
            0, 1, 1, 0, // x1' = x1 + x2
            0, 0, 1, 0, // x2' = x2
            1, 0, 0, 0, // x3' = x0 (M_{3,3} = 0!)
        ],
    );
    let syn_zs = synthesize_matrix(&m_zero_sink, None).unwrap();
    let cert_zs = pool.inspect(&syn_zs.pid, &d0, None).unwrap();
    let x3_pos = syn_zs.indexmap[3] as usize;
    let x3_comp = cert_zs
        .components
        .iter()
        .find(|c| c.vars.contains(&x3_pos))
        .unwrap();
    assert_eq!(x3_comp.growth_law, GrowthLaw::Polynomial(2));

    // Permutation SCC fed by Exponential upstream propagates Exponential!
    // x0' = 2*x0 (Exp), x1' = x2 + x0, x2' = x1 (2-cycle fed by Exp).
    let ir_exp_perm = region_from_flat_ops(
        vec![
            op(&[0], &[], &[3, 4]),
            op(&[3], &[], &[0]),
            op(&[4], &[], &[0, 1]),
            op(&[1], &[], &[3]),
            op(&[2], &[], &[1]),
            op(&[3], &[], &[2]),
        ],
        5,
    );
    let cert_ep = pool.inspect_ir(&ir_exp_perm, None, None).unwrap();
    for v in [0usize, 1, 2] {
        let comp = cert_ep
            .components
            .iter()
            .find(|c| c.vars.contains(&v))
            .unwrap();
        assert_eq!(comp.growth_law, GrowthLaw::Exponential);
    }
}

#[test]
fn wave43_scc_berkowitz_and_cyclotomic_power_rows_14_16_20_24() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();

    // 1. Exact charpoly parity between SCC-factorized berkowitz_charpoly_nat and dense berkowitz_charpoly
    //    on a coupled 14x14 block-triangular matrix with cross-SCC edges.
    let n14 = 14usize;
    let mut d14 = vec![0u64; n14 * n14];
    let set = |arr: &mut [u64], n: usize, r: usize, c: usize, v: u64| arr[r * n + c] = v;
    // 2-cycle {0,1}
    set(&mut d14, n14, 1, 0, 1);
    set(&mut d14, n14, 0, 1, 1);
    // 3-cycle {2,3,4}
    set(&mut d14, n14, 3, 2, 1);
    set(&mut d14, n14, 4, 3, 1);
    set(&mut d14, n14, 2, 4, 1);
    // 4-cycle {5,6,7,8}
    set(&mut d14, n14, 6, 5, 1);
    set(&mut d14, n14, 7, 6, 1);
    set(&mut d14, n14, 8, 7, 1);
    set(&mut d14, n14, 5, 8, 1);
    // 5-dim Jordan chain {9,10,11,12,13} fed by cycles 0, 2, 5!
    for i in 9..14 {
        set(&mut d14, n14, i, i, 1);
        if i + 1 < 14 {
            set(&mut d14, n14, i, i + 1, 1);
        }
    }
    set(&mut d14, n14, 13, 0, 1);
    set(&mut d14, n14, 12, 2, 1);
    set(&mut d14, n14, 11, 5, 1);

    let m14 = mat_from_u64(n14, &d14);
    let dense14: Vec<Vec<SignedInt>> = (0..n14)
        .map(|r| {
            (0..n14)
                .map(|c| SignedInt::from_nat(m14.get(r, c)))
                .collect()
        })
        .collect();
    assert_eq!(berkowitz_charpoly_nat(&m14), berkowitz_charpoly(&dense14));
    let spec14 = analyze_rational_spectrum(&m14).expect("14x14 must analyze");
    assert_eq!(spec14.period, 12); // lcm(2, 3, 4) = 12
    assert!(spec14.all_unit_roots);

    let x14: Vec<Nat> = (1..=14u64).map(Nat::from_u64).collect();
    let t128 = Nat::from_u64(2)
        .pow_u64_budget(128, &ub)
        .unwrap()
        .add_ref(&Nat::from_u64(19));
    let fast14 = try_eval_cyclotomic_power(&m14, &x14, &t128, &bgt)
        .unwrap()
        .expect("14x14 cyclotomic power must fire");
    let ref14 = mat_pow_vec_ref(&m14, &x14, &t128, &bgt);
    assert_eq!(fast14, ref14, "14x14 mismatch at T=2^128+19");

    // 2. 16x16 and 20x20 coupled rotation + Jordan blocks (period = lcm(2,3,4,5) = 60) at T = 2^128 + 37!
    for &n in &[16usize, 20] {
        let mut d = vec![0u64; n * n];
        // 2-cycle {0,1}
        set(&mut d, n, 1, 0, 1);
        set(&mut d, n, 0, 1, 1);
        // 3-cycle {2,3,4}
        set(&mut d, n, 3, 2, 1);
        set(&mut d, n, 4, 3, 1);
        set(&mut d, n, 2, 4, 1);
        // 4-cycle {5,6,7,8}
        set(&mut d, n, 6, 5, 1);
        set(&mut d, n, 7, 6, 1);
        set(&mut d, n, 8, 7, 1);
        set(&mut d, n, 5, 8, 1);
        // 5-cycle {9,10,11,12,13}
        for i in 0..5 {
            set(&mut d, n, 9 + (i + 1) % 5, 9 + i, 1);
        }
        // Coupled Jordan chain on 14..n fed by 0, 2, 5, 9
        for i in 14..n {
            set(&mut d, n, i, i, 1);
            if i + 1 < n {
                set(&mut d, n, i, i + 1, 1);
            }
        }
        set(&mut d, n, n - 1, 0, 1);
        set(&mut d, n, n - 1, 2, 1);
        set(&mut d, n, n - 2, 5, 1);
        set(&mut d, n, n - 2, 9, 1);

        let m = mat_from_u64(n, &d);
        let spec = analyze_rational_spectrum(&m).expect("rows <= 24 must analyze");
        assert_eq!(spec.period, 60);
        assert!(spec.all_unit_roots);
        assert!(spec.fully_rational_periodic);

        let x: Vec<Nat> = (0..n).map(|i| Nat::from_u64((i * 3 + 1) as u64)).collect();
        let t_big = Nat::from_u64(2)
            .pow_u64_budget(128, &ub)
            .unwrap()
            .add_ref(&Nat::from_u64(37));
        let fast = try_eval_cyclotomic_power(&m, &x, &t_big, &bgt)
            .unwrap()
            .expect("cyclotomic power must fire at rows=16,20");
        let expected = mat_pow_vec_ref(&m, &x, &t_big, &bgt);
        assert_eq!(fast, expected, "mismatch at rows={n} T=2^128+37");
    }

    // 3. Cap enforcement: 24x24 with small SCCs succeeds; 25x25 returns None; single 17-cycle returns None!
    let mut d24 = vec![0u64; 24 * 24];
    for blk in 0..8 {
        let base = blk * 3;
        set(&mut d24, 24, base + 1, base, 1);
        set(&mut d24, 24, base + 2, base + 1, 1);
        set(&mut d24, 24, base, base + 2, 1);
    }
    let m24 = mat_from_u64(24, &d24);
    let spec24 = analyze_rational_spectrum(&m24).expect("24x24 with 3-cycles must analyze");
    assert_eq!(spec24.period, 3);
    assert!(spec24.all_unit_roots);

    let m25 = NatMatrix::identity(25);
    assert!(analyze_rational_spectrum(&m25).is_none());

    let mut d17 = vec![0u64; 17 * 17];
    for i in 0..17 {
        set(&mut d17, 17, (i + 1) % 17, i, 1);
    }
    let m17 = mat_from_u64(17, &d17);
    assert!(analyze_rational_spectrum(&m17).is_none());
}

#[test]
fn edge_dd_resynth_guard_role_disjointness_regression() {
    for expr in [
        "edgedd(width=2, root=([]@1)) { 1:v0?([1->(0)]@0):([]@0) }",
        "edgedd(width=3, root=([]@1)) { 1:v0?([2->(1),0->(1)]@0):([]@0) }",
    ] {
        let ed = blind_core::d0::edge_dd::parse_edge_dd(expr).expect("valid edgedd");
        let syn = blind_core::d0::edge_dd::resynthesize_edge_dd(&ed, None)
            .expect("must fall back cleanly to DAG without overlapping guard/role op");
        let lim = Limits::d0();
        let nodes = decode(&syn.pid, &lim, None).expect("synthesized PID must decode validly");
        let ir = lower_tree(&nodes).unwrap();
        let ops = ir.flat_ops().unwrap();
        for mask in 0u64..(1u64 << ed.width) {
            let st_ed: Vec<Nat> = (0..ed.width)
                .map(|v| {
                    if (mask >> v) & 1 != 0 {
                        Nat::from_u64((v + 2) as u64)
                    } else {
                        Nat::ZERO
                    }
                })
                .collect();
            let st_ed_out = ed.apply_state(&st_ed, &BitBudget::default()).unwrap();
            let mut st_syn = vec![Nat::ZERO; ir.width.max(syn.width)];
            for (orig_i, val) in st_ed.iter().enumerate() {
                st_syn[syn.indexmap[orig_i] as usize] = val.clone();
            }
            blind_core::literal::step_ops_nat(ops, &mut st_syn);
            let got_prin: Vec<Nat> = syn
                .indexmap
                .iter()
                .map(|&idx| st_syn[idx as usize].clone())
                .collect();
            assert_eq!(
                got_prin, st_ed_out,
                "I/O mismatch for {expr} on mask {mask}"
            );
        }
    }
}
