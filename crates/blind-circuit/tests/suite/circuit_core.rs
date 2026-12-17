use std::time::Instant;

use blind_circuit::{
    synthesize_gf2_xor, synthesize_mcm_shl, verify_gf2_circuit, verify_mcm_circuit, Gf2XorOp, McmOp,
};

/// Builds the exact 32x32 FIPS 197 AES MixColumns binary matrix over
/// `GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)`.
///
/// Column state is 4 bytes `[s0, s1, s2, s3]` (bits `0..8`, `8..16`, `16..24`, `24..32`),
/// with byte-level circulant matrix:
/// ```text
/// [ 02  03  01  01 ]
/// [ 01  02  03  01 ]
/// [ 01  01  02  03 ]
/// [ 03  01  01  02 ]
/// ```
fn aes_mixcolumns_32x32() -> Vec<Vec<u8>> {
    // 8x8 matrix for multiplication by x (0x02) in GF(2)[x]/(x^8 + x^4 + x^3 + x + 1).
    let mut m02 = [[0u8; 8]; 8];
    for r in 1..8 {
        m02[r][r - 1] = 1;
    }
    // Feedback from bit 7 into bits 0, 1, 3, 4 (x^4 + x^3 + x + 1).
    for &r in &[0usize, 1, 3, 4] {
        m02[r][7] = 1;
    }

    // 8x8 matrix for 0x01 (identity) and 0x03 = 0x02 ^ 0x01.
    let mut m01 = [[0u8; 8]; 8];
    let mut m03 = [[0u8; 8]; 8];
    for r in 0..8 {
        m01[r][r] = 1;
        for c in 0..8 {
            m03[r][c] = m02[r][c] ^ m01[r][c];
        }
    }

    let blocks = [
        [m02, m03, m01, m01],
        [m01, m02, m03, m01],
        [m01, m01, m02, m03],
        [m03, m01, m01, m02],
    ];

    let mut mat = vec![vec![0u8; 32]; 32];
    for br in 0..4 {
        for bc in 0..4 {
            let blk = &blocks[br][bc];
            for r in 0..8 {
                for c in 0..8 {
                    mat[br * 8 + r][bc * 8 + c] = blk[r][c];
                }
            }
        }
    }
    mat
}

#[test]
fn mcm_benchmark_713_1245_2039_exact_optimal() {
    let t0 = Instant::now();
    let circuit = synthesize_mcm_shl(&[713, 1245, 2039], 12, None);
    let elapsed_ms = t0.elapsed().as_millis();
    verify_mcm_circuit(&circuit).expect("synthesized MCM circuit must verify bit-exact");
    println!(
        "[mcm] [713, 1245, 2039]: ops={}, proved_optimal={}, time={}ms",
        circuit.op_count, circuit.proved_optimal, elapsed_ms
    );

    // Exhaustive search proves 6 ops is the exact mathematical optimum (0 solutions at <= 5 ops).
    assert_eq!(
        circuit.op_count, 6,
        "exact optimum for [713, 1245, 2039] is 6 ops"
    );
    assert!(
        circuit.proved_optimal,
        "expected proved_optimal=true for [713, 1245, 2039]"
    );
    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            200
        } else {
            2_000
        };
        assert!(
            elapsed_ms < ceiling,
            "expected fast synthesis (< {ceiling} ms), took {elapsed_ms} ms"
        );
    }
}

#[test]
fn mcm_benchmark_three_constants_5_ops_exact_optimal() {
    // 12-bit 3-constant MCM benchmark: naive CSD takes 9 ops, joint MCM synthesizes in exact 5 ops!
    let t0 = Instant::now();
    let circuit = synthesize_mcm_shl(&[713, 1435, 2039], 12, None);
    let elapsed_ms = t0.elapsed().as_millis();
    verify_mcm_circuit(&circuit).expect("synthesized 5-op MCM circuit must verify");
    println!(
        "[mcm] [713, 1435, 2039]: ops={}, proved_optimal={}, time={}ms",
        circuit.op_count, circuit.proved_optimal, elapsed_ms
    );

    assert!(
        circuit.op_count <= 5,
        "expected <= 5 ops for [713, 1435, 2039], got {}",
        circuit.op_count
    );
    assert!(circuit.proved_optimal, "expected proved_optimal=true");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            200
        } else {
            2_000
        };
        assert!(
            elapsed_ms < ceiling,
            "expected fast synthesis (< {ceiling} ms), took {elapsed_ms} ms"
        );
    }
}

#[test]
fn mcm_a003313_and_shift_add_optima() {
    // 15 -> 1 op: (1 << 4) - 1
    let c15 = synthesize_mcm_shl(&[15], 12, None);
    verify_mcm_circuit(&c15).unwrap();
    assert_eq!(c15.op_count, 1);
    assert!(c15.proved_optimal);

    // 23 -> 2 ops (proved optimal)
    let c23 = synthesize_mcm_shl(&[23], 12, None);
    verify_mcm_circuit(&c23).unwrap();
    assert_eq!(c23.op_count, 2);
    assert!(c23.proved_optimal);

    // 47 -> 2 ops (proved optimal)
    let c47 = synthesize_mcm_shl(&[47], 12, None);
    verify_mcm_circuit(&c47).unwrap();
    assert_eq!(c47.op_count, 2);
    assert!(c47.proved_optimal);

    // 77 -> exact mathematical optimum is 3 ops (0 solutions at <= 2 ops)
    let c77 = synthesize_mcm_shl(&[77], 12, None);
    verify_mcm_circuit(&c77).unwrap();
    assert_eq!(c77.op_count, 3);
    assert!(c77.proved_optimal);

    // [3, 5, 7] -> 3 ops (proved optimal: 3 distinct non-unit odd fundamentals)
    let c357 = synthesize_mcm_shl(&[3, 5, 7], 12, None);
    verify_mcm_circuit(&c357).unwrap();
    assert_eq!(c357.op_count, 3);
    assert!(c357.proved_optimal);
}

#[test]
fn mcm_signs_zeros_powers_of_two_and_extremes() {
    // Negative targets share identical odd fundamentals at zero extra cost.
    let c_neg = synthesize_mcm_shl(&[-713, 1245, -2039], 12, None);
    verify_mcm_circuit(&c_neg).unwrap();
    assert_eq!(c_neg.op_count, 6);
    assert!(c_neg.proved_optimal);
    assert_eq!(c_neg.output_map[0].sign, -1);
    assert_eq!(c_neg.output_map[1].sign, 1);
    assert_eq!(c_neg.output_map[2].sign, -1);

    // Zero target -> 0 ops.
    let c_zero = synthesize_mcm_shl(&[0], 12, None);
    verify_mcm_circuit(&c_zero).unwrap();
    assert_eq!(c_zero.op_count, 0);
    assert!(c_zero.proved_optimal);
    assert_eq!(c_zero.output_map[0].reg, None);
    assert_eq!(c_zero.output_map[0].sign, 0);

    // Pure powers of two (positive & negative) -> 0 ops!
    let c_pow2 = synthesize_mcm_shl(&[1, 2, 4, 8, -16, 0, i64::MIN], 12, None);
    verify_mcm_circuit(&c_pow2).unwrap();
    assert_eq!(c_pow2.op_count, 0);
    assert!(c_pow2.proved_optimal);

    // Duplicate & even-shifted targets share fundamentals: [15, -30, 60, -120] -> 1 op!
    let c_dup = synthesize_mcm_shl(&[15, -30, 60, -120], 12, None);
    verify_mcm_circuit(&c_dup).unwrap();
    assert_eq!(c_dup.op_count, 1);
    assert!(c_dup.proved_optimal);

    // Large targets with CSD fallback (including i64::MAX and tight max_shift).
    let c_big = synthesize_mcm_shl(&[123_456_789, -987_654_321, i64::MAX], 8, None);
    verify_mcm_circuit(&c_big).unwrap();
}

#[test]
fn gf2_skinny_4x4_exact_optimal() {
    let skinny = vec![
        vec![1, 0, 1, 1],
        vec![1, 0, 0, 0],
        vec![0, 1, 1, 0],
        vec![1, 0, 1, 0],
    ];
    let circuit = synthesize_gf2_xor(&skinny, None);
    verify_gf2_circuit(&skinny, &circuit).expect("SKINNY 4x4 circuit must verify");
    assert_eq!(circuit.xor_count, 3, "SKINNY 4x4 optimal is 3 XORs");
    assert!(circuit.proved_optimal, "SKINNY 4x4 must be proved_optimal");
}

#[test]
fn gf2_midori_4x4_exact_optimal() {
    let midori = vec![
        vec![0, 1, 1, 1],
        vec![1, 0, 1, 1],
        vec![1, 1, 0, 1],
        vec![1, 1, 1, 0],
    ];
    let circuit = synthesize_gf2_xor(&midori, None);
    verify_gf2_circuit(&midori, &circuit).expect("Midori 4x4 circuit must verify");
    assert_eq!(circuit.xor_count, 6, "Midori 4x4 optimal is 6 XORs");
    assert!(circuit.proved_optimal, "Midori 4x4 must be proved_optimal");
}

#[test]
fn gf2_challenge15_8x8_circulant() {
    let base = [1u8, 0, 0, 1, 1, 0, 1, 0];
    let mut mat = Vec::with_capacity(8);
    for shift in 0..8 {
        let mut row = Vec::with_capacity(8);
        for col in 0..8 {
            row.push(base[(col + 8 - shift) % 8]);
        }
        mat.push(row);
    }
    let t0 = Instant::now();
    let circuit = synthesize_gf2_xor(&mat, None);
    let elapsed_ms = t0.elapsed().as_millis();
    verify_gf2_circuit(&mat, &circuit).expect("8x8 circulant circuit must verify");
    println!(
        "[gf2] 8x8 circulant: xors={}, proved_optimal={}, time={}ms",
        circuit.xor_count, circuit.proved_optimal, elapsed_ms
    );
    assert!(
        circuit.xor_count <= 16,
        "8x8 Challenge-15 circulant must use <= 16 XORs, got {}",
        circuit.xor_count
    );
}

#[test]
fn gf2_aes_mixcolumns_32x32_fips197() {
    let mat = aes_mixcolumns_32x32();
    // Sanity check: FIPS 197 MixColumns has 184 ones -> naive 184 - 32 = 152 XORs.
    let ones: usize = mat
        .iter()
        .flat_map(|r| r.iter())
        .map(|&b| usize::from(b))
        .sum();
    assert_eq!(
        ones, 184,
        "FIPS 197 MixColumns must have 184 ones (152 naive XORs)"
    );

    let t0 = Instant::now();
    let circuit = synthesize_gf2_xor(&mat, None);
    let elapsed_ms = t0.elapsed().as_millis();

    verify_gf2_circuit(&mat, &circuit).expect("AES MixColumns 32x32 circuit must verify bit-exact");
    println!(
        "[gf2] AES MixColumns 32x32: xors={} (naive=152), time={}ms",
        circuit.xor_count, elapsed_ms
    );
    assert!(
        circuit.xor_count <= 97,
        "AES MixColumns 32x32 must use <= 97 XORs (vs 152 naive), got {} in {elapsed_ms} ms",
        circuit.xor_count
    );
    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            200
        } else {
            2_000
        };
        assert!(
            elapsed_ms < ceiling,
            "AES MixColumns 32x32 synthesis must finish in < {ceiling} ms, took {elapsed_ms} ms (xors={})",
            circuit.xor_count
        );
    }
}

#[test]
fn gf2_zero_and_identity_edge_cases() {
    let edge = vec![
        vec![0, 0, 0, 0],
        vec![1, 0, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 0, 0, 0],
    ];
    let circuit = synthesize_gf2_xor(&edge, None);
    verify_gf2_circuit(&edge, &circuit).unwrap();
    assert_eq!(circuit.xor_count, 0);
    assert!(circuit.proved_optimal);
    assert_eq!(circuit.output_map[0].reg, None);
    assert_eq!(circuit.output_map[1].reg, Some(0));
    assert_eq!(circuit.output_map[2].reg, Some(2));
}

#[test]
fn verifiers_reject_tampered_circuits() {
    // 1. Tampered MCM circuits
    let valid_mcm = synthesize_mcm_shl(&[713, 1245, 2039], 12, None);
    verify_mcm_circuit(&valid_mcm).unwrap();

    // 1a. Wrong recorded op value
    let mut bad_val = valid_mcm.clone();
    bad_val.ops[0].value += 2;
    assert!(verify_mcm_circuit(&bad_val).is_err());

    // 1b. Wrong sign
    let mut bad_sign = valid_mcm.clone();
    bad_sign.ops[0].sign = -bad_sign.ops[0].sign;
    assert!(verify_mcm_circuit(&bad_sign).is_err());

    // 1c. Invalid sign value (not +-1)
    let mut bad_sign2 = valid_mcm.clone();
    bad_sign2.ops[0].sign = 0;
    assert!(verify_mcm_circuit(&bad_sign2).is_err());

    // 1d. Shift exceeding max_shift
    let mut bad_shift = valid_mcm.clone();
    bad_shift.ops[0].lhs_shift = bad_shift.max_shift + 1;
    assert!(verify_mcm_circuit(&bad_shift).is_err());

    // 1e. Cycle / out-of-DAG-order operand
    let mut bad_dag = valid_mcm.clone();
    bad_dag.ops[0].lhs = bad_dag.ops[0].dst;
    assert!(verify_mcm_circuit(&bad_dag).is_err());

    // 1f. op_count mismatch
    let mut bad_count = valid_mcm.clone();
    bad_count.op_count -= 1;
    assert!(verify_mcm_circuit(&bad_count).is_err());

    // 1g. Output shift/sign tampering
    let mut bad_out = valid_mcm.clone();
    bad_out.output_map[0].sign = -1;
    assert!(verify_mcm_circuit(&bad_out).is_err());

    // 1h. Extra forged op breaking dst numbering
    let mut bad_dst = valid_mcm.clone();
    bad_dst.ops.push(McmOp {
        dst: 99,
        lhs: 0,
        lhs_shift: 1,
        rhs: 0,
        rhs_shift: 0,
        sign: 1,
        value: 3,
    });
    bad_dst.op_count += 1;
    assert!(verify_mcm_circuit(&bad_dst).is_err());

    // 2. Tampered GF(2) circuits
    let midori = vec![
        vec![0, 1, 1, 1],
        vec![1, 0, 1, 1],
        vec![1, 1, 0, 1],
        vec![1, 1, 1, 0],
    ];
    let valid_gf2 = synthesize_gf2_xor(&midori, None);
    verify_gf2_circuit(&midori, &valid_gf2).unwrap();

    // 2a. Wrong recorded mask
    let mut bad_mask = valid_gf2.clone();
    bad_mask.ops[0].mask ^= 1;
    assert!(verify_gf2_circuit(&midori, &bad_mask).is_err());

    // 2b. Self-XOR (lhs == rhs)
    let mut bad_self = valid_gf2.clone();
    bad_self.ops[0].rhs = bad_self.ops[0].lhs;
    assert!(verify_gf2_circuit(&midori, &bad_self).is_err());

    // 2c. Out-of-DAG operand
    let mut bad_order = valid_gf2.clone();
    bad_order.ops[0].rhs = bad_order.ops[0].dst;
    assert!(verify_gf2_circuit(&midori, &bad_order).is_err());

    // 2d. Wrong output register
    let mut bad_reg = valid_gf2.clone();
    bad_reg.output_map[0].reg = Some(0);
    assert!(verify_gf2_circuit(&midori, &bad_reg).is_err());

    // 2e. xor_count mismatch
    let mut bad_xc = valid_gf2.clone();
    bad_xc.xor_count -= 1;
    assert!(verify_gf2_circuit(&midori, &bad_xc).is_err());

    // 2f. Non-binary matrix rejected
    let bad_mat = vec![
        vec![2, 1, 1, 1],
        vec![1, 0, 1, 1],
        vec![1, 1, 0, 1],
        vec![1, 1, 1, 0],
    ];
    assert!(verify_gf2_circuit(&bad_mat, &valid_gf2).is_err());

    // 2g. Forged dst index
    let mut bad_gf2_dst = valid_gf2.clone();
    bad_gf2_dst.ops.push(Gf2XorOp {
        dst: 99,
        lhs: 0,
        rhs: 1,
        mask: 3,
    });
    bad_gf2_dst.xor_count += 1;
    assert!(verify_gf2_circuit(&midori, &bad_gf2_dst).is_err());
}
