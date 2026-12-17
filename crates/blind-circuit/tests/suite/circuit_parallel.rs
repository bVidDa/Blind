use std::time::Instant;

use blind_circuit::{
    optimize_gf2_circuit_par, synthesize_gf2_xor_opt, synthesize_gf2_xor_v2, verify_gf2_circuit,
    verify_gf2_circuit_wide, Gf2SynthOptions,
};

fn gf256_mul(mut a: u8, mut b: u8, poly: u16) -> u8 {
    let mut acc = 0u8;
    let red = (poly & 0xff) as u8;
    for _ in 0..8 {
        if (b & 1) != 0 {
            acc ^= a;
        }
        let hi = (a & 0x80) != 0;
        a <<= 1;
        if hi {
            a ^= red;
        }
        b >>= 1;
    }
    acc
}

fn block_matrix_gf256(bytes: &[Vec<u8>], poly: u16) -> Vec<Vec<u8>> {
    let br_n = bytes.len();
    let bc_n = bytes[0].len();
    let mut mat = vec![vec![0u8; bc_n * 8]; br_n * 8];
    for br in 0..br_n {
        for bc in 0..bc_n {
            let coeff = bytes[br][bc];
            for c in 0..8 {
                let prod = gf256_mul(coeff, 1u8 << c, poly);
                for r in 0..8 {
                    mat[br * 8 + r][bc * 8 + c] = (prod >> r) & 1;
                }
            }
        }
    }
    mat
}

fn aes_mixcolumns_32x32() -> Vec<Vec<u8>> {
    block_matrix_gf256(
        &[
            vec![0x02, 0x03, 0x01, 0x01],
            vec![0x01, 0x02, 0x03, 0x01],
            vec![0x01, 0x01, 0x02, 0x03],
            vec![0x03, 0x01, 0x01, 0x02],
        ],
        0x11b,
    )
}

fn whirlpool_mds_64x64() -> Vec<Vec<u8>> {
    let c = [0x01u8, 0x01, 0x04, 0x01, 0x08, 0x05, 0x02, 0x09];
    let mut rows = Vec::with_capacity(8);
    for i in 0..8 {
        let mut row = Vec::with_capacity(8);
        for j in 0..8 {
            row.push(c[(j + 8 - i) % 8]);
        }
        rows.push(row);
    }
    block_matrix_gf256(&rows, 0x11d)
}

#[test]
fn determinism_skinny_midori_and_lns() {
    let skinny = vec![
        vec![1, 0, 1, 1],
        vec![1, 0, 0, 0],
        vec![0, 1, 1, 0],
        vec![1, 0, 1, 0],
    ];
    let par_sk = synthesize_gf2_xor_v2(
        &skinny,
        Gf2SynthOptions {
            parallel: true,
            ..Default::default()
        },
    );
    let seq_sk = synthesize_gf2_xor_v2(
        &skinny,
        Gf2SynthOptions {
            parallel: false,
            ..Default::default()
        },
    );
    assert_eq!(par_sk, seq_sk, "SKINNY parallel vs sequential mismatch");
    verify_gf2_circuit_wide(&skinny, &par_sk).unwrap();
    assert_eq!(par_sk.xor_count, 3);
    assert!(par_sk.proved_optimal);

    let midori = vec![
        vec![0, 1, 1, 1],
        vec![1, 0, 1, 1],
        vec![1, 1, 0, 1],
        vec![1, 1, 1, 0],
    ];
    let par_mi = synthesize_gf2_xor_v2(
        &midori,
        Gf2SynthOptions {
            parallel: true,
            ..Default::default()
        },
    );
    let seq_mi = synthesize_gf2_xor_v2(
        &midori,
        Gf2SynthOptions {
            parallel: false,
            ..Default::default()
        },
    );
    assert_eq!(par_mi, seq_mi, "Midori parallel vs sequential mismatch");
    verify_gf2_circuit_wide(&midori, &par_mi).unwrap();
    assert_eq!(par_mi.xor_count, 6);
    assert!(par_mi.proved_optimal);

    // Direct LNS post-optimizer determinism check on AES MixColumns.
    let aes = aes_mixcolumns_32x32();
    let base = synthesize_gf2_xor_opt(
        &aes,
        Gf2SynthOptions {
            num_trials: 4,
            local_opt: false,
            parallel: true,
            ..Default::default()
        },
    );
    let opt_par = optimize_gf2_circuit_par(&base, None, 0xCAFE_BABE_1234_5678, true);
    let opt_seq = optimize_gf2_circuit_par(&base, None, 0xCAFE_BABE_1234_5678, false);
    assert_eq!(
        opt_par, opt_seq,
        "optimize_gf2_circuit_par parallel vs sequential must be bit-for-bit identical"
    );
    verify_gf2_circuit(&aes, &opt_par).unwrap();
}

#[test]
fn determinism_whirlpool_64x64() {
    let wp = whirlpool_mds_64x64();
    let trials = 4;
    let t_par0 = Instant::now();
    let par_wp = synthesize_gf2_xor_v2(
        &wp,
        Gf2SynthOptions {
            num_trials: trials,
            parallel: true,
            ..Default::default()
        },
    );
    let par_ms = t_par0.elapsed().as_millis();

    let t_seq0 = Instant::now();
    let seq_wp = synthesize_gf2_xor_v2(
        &wp,
        Gf2SynthOptions {
            num_trials: trials,
            parallel: false,
            ..Default::default()
        },
    );
    let seq_ms = t_seq0.elapsed().as_millis();

    assert_eq!(
        par_wp, seq_wp,
        "Whirlpool 64x64 parallel vs sequential must be bit-for-bit identical"
    );
    verify_gf2_circuit_wide(&wp, &par_wp).unwrap();
    println!(
        "[w55-circuit] Whirlpool 64x64 (trials={trials}): xors={}, depth={}, par={}ms, seq={}ms",
        par_wp.xor_count,
        par_wp.max_depth(),
        par_ms,
        seq_ms
    );
    #[cfg(not(debug_assertions))]
    assert!(
        par_wp.xor_count <= 490,
        "Whirlpool 64x64 must preserve <= 490 XORs, got {}",
        par_wp.xor_count
    );
}

#[test]
fn determinism_and_release_speed_aes_mixcolumns_32x32() {
    let aes = aes_mixcolumns_32x32();
    let base_opts = Gf2SynthOptions {
        num_trials: 8,
        ..Default::default()
    };

    let t_seq0 = Instant::now();
    let seq_aes = synthesize_gf2_xor_v2(
        &aes,
        Gf2SynthOptions {
            parallel: false,
            ..base_opts
        },
    );
    let seq_ms = t_seq0.elapsed().as_millis();
    verify_gf2_circuit_wide(&aes, &seq_aes).expect("AES sequential circuit must verify bit-exact");

    let t_par0 = Instant::now();
    let par_aes = synthesize_gf2_xor_v2(
        &aes,
        Gf2SynthOptions {
            parallel: true,
            ..base_opts
        },
    );
    let par_ms = t_par0.elapsed().as_millis();
    verify_gf2_circuit_wide(&aes, &par_aes).expect("AES parallel circuit must verify bit-exact");

    assert_eq!(
        par_aes, seq_aes,
        "AES MixColumns 32x32 parallel vs sequential must be bit-for-bit identical"
    );
    println!(
        "[w55-circuit] AES 32x32 MixColumns (trials={}): xors={}, depth={}, par={}ms, seq={}ms",
        base_opts.num_trials,
        par_aes.xor_count,
        par_aes.max_depth(),
        par_ms,
        seq_ms
    );

    #[cfg(not(debug_assertions))]
    {
        assert!(
            par_aes.xor_count <= 97,
            "AES MixColumns 32x32 must achieve <= 97 XORs, got {}",
            par_aes.xor_count
        );
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            2_500
        } else {
            25_000
        };
        assert!(
            par_ms < ceiling,
            "AES MixColumns 32x32 parallel must finish in < {ceiling} ms in release, took {par_ms} ms"
        );
    }
}
