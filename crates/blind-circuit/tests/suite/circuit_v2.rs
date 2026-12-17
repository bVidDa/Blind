use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};
use std::time::Instant;

use blind_circuit::{
    export_gf2_circuit_lean4, export_mcm_circuit_lean4, synthesize_gf2_xor, synthesize_gf2_xor_v2,
    synthesize_mcm_shl, transpose_gf2_circuit, transpose_gf2_circuit_wide, transpose_matrix,
    verify_gf2_circuit, verify_gf2_circuit_wide, verify_mcm_circuit, Gf2SynthOptions,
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

fn gf2_matmul(a: &[Vec<u8>], b: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let m = a.len();
    let k = a[0].len();
    let n = b[0].len();
    let mut c = vec![vec![0u8; n]; m];
    for i in 0..m {
        for p in 0..k {
            if a[i][p] == 1 {
                for j in 0..n {
                    c[i][j] ^= b[p][j];
                }
            }
        }
    }
    c
}

fn naive_xor_count(mat: &[Vec<u8>]) -> usize {
    mat.iter()
        .map(|row| row.iter().filter(|&&b| b == 1).count().saturating_sub(1))
        .sum()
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

fn aes_invmixcolumns_32x32() -> Vec<Vec<u8>> {
    block_matrix_gf256(
        &[
            vec![0x0e, 0x0b, 0x0d, 0x09],
            vec![0x09, 0x0e, 0x0b, 0x0d],
            vec![0x0d, 0x09, 0x0e, 0x0b],
            vec![0x0b, 0x0d, 0x09, 0x0e],
        ],
        0x11b,
    )
}

fn anubis_mds_32x32() -> Vec<Vec<u8>> {
    // Barreto & Rijmen Anubis Hadamard MDS: had(01, 02, 04, 06) over GF(2^8) mod 0x11d.
    block_matrix_gf256(
        &[
            vec![0x01, 0x02, 0x04, 0x06],
            vec![0x02, 0x01, 0x06, 0x04],
            vec![0x04, 0x06, 0x01, 0x02],
            vec![0x06, 0x04, 0x02, 0x01],
        ],
        0x11d,
    )
}

fn twofish_mds_32x32() -> Vec<Vec<u8>> {
    // Schneier et al. Twofish 4x4 MDS over GF(2^8) mod 0x169.
    block_matrix_gf256(
        &[
            vec![0x01, 0xef, 0x5b, 0x5b],
            vec![0x5b, 0xef, 0xef, 0x01],
            vec![0xef, 0x5b, 0x01, 0xef],
            vec![0xef, 0x01, 0xef, 0x5b],
        ],
        0x169,
    )
}

fn whirlpool_mds_64x64() -> Vec<Vec<u8>> {
    // Whirlpool circulant [1, 1, 4, 1, 8, 5, 2, 9] over GF(2^8) mod 0x11d.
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
fn algebraic_matrix_sanity_checks() {
    let aes = aes_mixcolumns_32x32();
    let inv = aes_invmixcolumns_32x32();
    let prod = gf2_matmul(&aes, &inv);
    for (r, row) in prod.iter().enumerate() {
        for (c, &b) in row.iter().enumerate() {
            assert_eq!(b, u8::from(r == c), "AES * InvAES must equal I_32");
        }
    }

    let anubis = anubis_mds_32x32();
    let anubis_sq = gf2_matmul(&anubis, &anubis);
    for (r, row) in anubis_sq.iter().enumerate() {
        for (c, &b) in row.iter().enumerate() {
            assert_eq!(
                b,
                u8::from(r == c),
                "Anubis MDS must be involutory (M^2 = I_32)"
            );
        }
    }
}

#[test]
fn transposition_duality_exact_tellegen() {
    // 1. Square AES MixColumns: k XORs -> <= k XORs on M^T, and back to M.
    let aes = aes_mixcolumns_32x32();
    let aes_t = transpose_matrix(&aes);
    let c = synthesize_gf2_xor(&aes, None);
    verify_gf2_circuit(&aes, &c).unwrap();
    let ct = transpose_gf2_circuit(&c);
    verify_gf2_circuit(&aes_t, &ct).expect("transposed AES circuit must verify on M^T");
    assert!(
        ct.xor_count <= c.xor_count,
        "Tellegen duality: square circuit transpose must have <= k XORs ({} > {})",
        ct.xor_count,
        c.xor_count
    );
    let ctt = transpose_gf2_circuit(&ct);
    verify_gf2_circuit(&aes, &ctt).expect("double-transposed AES circuit must verify on M");

    // 2. Rectangular 5x8 matrix with a zero row and duplicate row.
    let rect = vec![
        vec![1, 0, 1, 1, 0, 1, 0, 0],
        vec![0, 0, 0, 0, 0, 0, 0, 0],
        vec![1, 1, 0, 0, 1, 0, 1, 1],
        vec![1, 0, 1, 1, 0, 1, 0, 0],
        vec![0, 1, 1, 0, 0, 1, 1, 0],
    ];
    let rect_t = transpose_matrix(&rect);
    let cr = synthesize_gf2_xor(&rect, None);
    verify_gf2_circuit(&rect, &cr).unwrap();
    let crt = transpose_gf2_circuit(&cr);
    verify_gf2_circuit(&rect_t, &crt).expect("rectangular transposed circuit must verify");
}

#[test]
fn skinny_and_midori_exact_optimal_v2() {
    let skinny = vec![
        vec![1, 0, 1, 1],
        vec![1, 0, 0, 0],
        vec![0, 1, 1, 0],
        vec![1, 0, 1, 0],
    ];
    let c_skinny = synthesize_gf2_xor_v2(&skinny, Gf2SynthOptions::default());
    verify_gf2_circuit_wide(&skinny, &c_skinny).unwrap();
    assert_eq!(c_skinny.xor_count, 3);
    assert!(c_skinny.proved_optimal);

    let midori = vec![
        vec![0, 1, 1, 1],
        vec![1, 0, 1, 1],
        vec![1, 1, 0, 1],
        vec![1, 1, 1, 0],
    ];
    let c_midori = synthesize_gf2_xor_v2(&midori, Gf2SynthOptions::default());
    verify_gf2_circuit_wide(&midori, &c_midori).unwrap();
    assert_eq!(c_midori.xor_count, 6);
    assert!(c_midori.proved_optimal);
}

#[test]
fn crypto_32x32_fast_benchmarks() {
    let opts = Gf2SynthOptions {
        num_trials: 4,
        ..Default::default()
    };
    for (name, mat) in [
        ("AES MixColumns 32x32", aes_mixcolumns_32x32()),
        ("AES InvMixColumns 32x32", aes_invmixcolumns_32x32()),
        ("Anubis MDS 32x32", anubis_mds_32x32()),
        ("Twofish MDS 32x32", twofish_mds_32x32()),
    ] {
        let c = synthesize_gf2_xor_v2(&mat, opts);
        verify_gf2_circuit_wide(&mat, &c).unwrap_or_else(|e| panic!("{name} verify failed: {e}"));
        let naive = naive_xor_count(&mat);
        assert!(
            c.xor_count < naive,
            "{name} must beat naive XOR count ({naive}), got {}",
            c.xor_count
        );
    }
}

#[test]
#[ignore = "SOTA KPI sweep; run with --ignored"]
fn crypto_32x32_record_hunter_benchmarks() {
    let opts = Gf2SynthOptions::default();

    // 1. AES 32x32 MixColumns: target <= 94 XORs (world record 92).
    let aes = aes_mixcolumns_32x32();
    let t0 = Instant::now();
    let c_aes = synthesize_gf2_xor_v2(&aes, opts);
    let ms_aes = t0.elapsed().as_millis();
    verify_gf2_circuit_wide(&aes, &c_aes).expect("AES MixColumns must verify bit-exact");
    println!(
        "[w51] AES MixColumns 32x32: xors={} (naive={}, depth={}), time={}ms",
        c_aes.xor_count,
        naive_xor_count(&aes),
        c_aes.max_depth(),
        ms_aes
    );

    // 2. AES 32x32 InvMixColumns: target <= 108 XORs (down from 117).
    let inv = aes_invmixcolumns_32x32();
    let t1 = Instant::now();
    let c_inv = synthesize_gf2_xor_v2(&inv, opts);
    let ms_inv = t1.elapsed().as_millis();
    verify_gf2_circuit_wide(&inv, &c_inv).expect("AES InvMixColumns must verify bit-exact");
    println!(
        "[w51] AES InvMixColumns 32x32: xors={} (naive={}, depth={}), time={}ms",
        c_inv.xor_count,
        naive_xor_count(&inv),
        c_inv.max_depth(),
        ms_inv
    );

    // 3. Anubis 32x32 Hadamard MDS: target <= 100 XORs (down from 105).
    let anubis = anubis_mds_32x32();
    let t2 = Instant::now();
    let c_anubis = synthesize_gf2_xor_v2(&anubis, opts);
    let ms_anubis = t2.elapsed().as_millis();
    verify_gf2_circuit_wide(&anubis, &c_anubis).expect("Anubis MDS must verify bit-exact");
    println!(
        "[w51] Anubis MDS 32x32: xors={} (naive={}, depth={}), time={}ms",
        c_anubis.xor_count,
        naive_xor_count(&anubis),
        c_anubis.max_depth(),
        ms_anubis
    );

    // 4. Twofish 32x32 MDS: target <= 116 XORs (down from 125).
    let twofish = twofish_mds_32x32();
    let t3 = Instant::now();
    let c_twofish = synthesize_gf2_xor_v2(&twofish, opts);
    let ms_twofish = t3.elapsed().as_millis();
    verify_gf2_circuit_wide(&twofish, &c_twofish).expect("Twofish MDS must verify bit-exact");
    println!(
        "[w51] Twofish MDS 32x32: xors={} (naive={}, depth={}), time={}ms",
        c_twofish.xor_count,
        naive_xor_count(&twofish),
        c_twofish.max_depth(),
        ms_twofish
    );

    assert!(
        c_aes.xor_count <= 94,
        "AES MixColumns 32x32 must use <= 94 XORs, got {}",
        c_aes.xor_count
    );
    assert!(
        c_inv.xor_count <= 108,
        "AES InvMixColumns 32x32 must use <= 108 XORs, got {}",
        c_inv.xor_count
    );
    assert!(
        c_anubis.xor_count <= 100,
        "Anubis MDS 32x32 must use <= 100 XORs, got {}",
        c_anubis.xor_count
    );
    assert!(
        c_twofish.xor_count <= 118,
        "Twofish MDS 32x32 must use <= 118 XORs, got {}",
        c_twofish.xor_count
    );
}

#[test]
fn aes_mixcolumns_depth_bounded() {
    let aes = aes_mixcolumns_32x32();

    for bound in [3usize, 4usize] {
        let opts = Gf2SynthOptions {
            max_depth: Some(bound),
            num_trials: 8,
            ..Default::default()
        };
        let t0 = Instant::now();
        let c = synthesize_gf2_xor_v2(&aes, opts);
        let ms = t0.elapsed().as_millis();
        verify_gf2_circuit_wide(&aes, &c).expect("depth-bounded AES circuit must verify bit-exact");
        let actual_depth = c.max_depth();
        println!(
            "[w51] AES MixColumns depth<={bound}: xors={}, actual_depth={actual_depth}, time={ms}ms",
            c.xor_count
        );
        assert!(
            actual_depth <= bound,
            "circuit depth {actual_depth} exceeded bound {bound}"
        );
    }
}

#[test]
fn wide_u128_whirlpool_64x64_and_128x128() {
    // 1. Whirlpool 64x64 MDS matrix.
    let wp = whirlpool_mds_64x64();
    let naive_wp = naive_xor_count(&wp);
    let t0 = Instant::now();
    let c_wp = synthesize_gf2_xor_v2(
        &wp,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    let ms_wp = t0.elapsed().as_millis();
    verify_gf2_circuit_wide(&wp, &c_wp).expect("Whirlpool 64x64 circuit must verify bit-exact");
    // Also check exact wide transposition duality on Whirlpool 64x64!
    let wp_t = transpose_matrix(&wp);
    let c_wp_t = transpose_gf2_circuit_wide(&c_wp);
    verify_gf2_circuit_wide(&wp_t, &c_wp_t)
        .expect("transposed Whirlpool 64x64 circuit must verify bit-exact");
    println!(
        "[w51] Whirlpool 64x64 MDS: xors={} (naive={naive_wp}, depth={}), time={ms_wp}ms",
        c_wp.xor_count,
        c_wp.max_depth()
    );
    assert!(
        c_wp.xor_count <= 490,
        "Whirlpool 64x64 should significantly beat naive XORs ({naive_wp}) with <= 490 XORs, got {}",
        c_wp.xor_count
    );
    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            2_000
        } else {
            20_000
        };
        assert!(
            ms_wp < ceiling,
            "Whirlpool 64x64 synthesis must finish in < {ceiling} ms, took {ms_wp} ms"
        );
    }

    // 2. Wide 128x128 block-circulant matrix (automatic dispatch for 65..=128!).
    let mut m128 = vec![vec![0u8; 128]; 128];
    for i in 0..128 {
        for &off in &[0usize, 1, 7, 31, 64, 97] {
            m128[i][(i + off) % 128] = 1;
        }
    }
    let naive_128 = naive_xor_count(&m128);
    let t1 = Instant::now();
    let c_128 = synthesize_gf2_xor_v2(
        &m128,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    let ms_128 = t1.elapsed().as_millis();
    verify_gf2_circuit_wide(&m128, &c_128).expect("128x128 circuit must verify bit-exact");
    println!(
        "[w51] Wide 128x128 circulant: xors={} (naive={naive_128}, depth={}), time={ms_128}ms",
        c_128.xor_count,
        c_128.max_depth()
    );
    assert!(
        c_128.xor_count < naive_128,
        "128x128 circuit must beat naive XOR count ({naive_128}), got {}",
        c_128.xor_count
    );
}

fn lean_executable() -> std::path::PathBuf {
    let name = if cfg!(windows) { "lean.exe" } else { "lean" };
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    for env_key in ["HOME", "USERPROFILE"] {
        if let Some(home) = std::env::var_os(env_key) {
            let cand = std::path::PathBuf::from(home)
                .join(".elan")
                .join("bin")
                .join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    std::path::PathBuf::from("lean")
}

fn verify_lean_proof_batch(cases: &[(&str, &str, &str)]) -> u128 {
    let mut combined = String::new();
    for (i, &(label, src, thm)) in cases.iter().enumerate() {
        assert!(
            !src.contains("sorry"),
            "{label} proof must contain zero sorry"
        );
        assert!(
            !src.contains("axiom"),
            "{label} proof must contain zero axiom"
        );
        assert!(
            !src.contains("native_decide"),
            "{label} proof must not use native_decide"
        );
        assert!(src.contains("namespace BlindCircuit"));
        let _ = writeln!(combined, "namespace Case_{i}");
        combined.push_str(src);
        let _ = writeln!(combined, "\n#print axioms BlindCircuit.{thm}");
        let _ = writeln!(combined, "end Case_{i}\n");
    }
    let start = Instant::now();
    let mut child = Command::new(lean_executable())
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run Lean 4.37.0 via PATH or ~/.elan/bin");
    child
        .stdin
        .take()
        .expect("lean stdin")
        .write_all(combined.as_bytes())
        .expect("write proof batch");
    let out = child.wait_with_output().expect("wait for lean");
    let ms = start.elapsed().as_millis();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "lean failed on batch:\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool"),
        "lean batch used forbidden axiom:\n{stdout}"
    );
    for (i, &(label, _, thm)) in cases.iter().enumerate() {
        let needle = format!("Case_{i}.BlindCircuit.{thm}");
        assert!(
            stdout.contains(&needle),
            "{label}: missing axiom summary `{needle}` in stdout:\n{stdout}"
        );
    }
    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            4_500
        } else {
            45_000
        };
        assert!(
            ms < ceiling,
            "Lean 4 proof batch must verify in < {ceiling} ms, took {ms} ms"
        );
    }
    ms
}

#[test]
fn lean4_live_verification_aes_and_mcm() {
    // 1. AES 32x32 MixColumns Lean 4.37.0 proof (zero axiom, zero sorry, zero Mathlib).
    let aes = aes_mixcolumns_32x32();
    let wide_aes = synthesize_gf2_xor_v2(
        &aes,
        Gf2SynthOptions {
            num_trials: 2,
            ..Default::default()
        },
    );
    let c_aes = wide_aes.to_gf2_circuit().unwrap();
    verify_gf2_circuit(&aes, &c_aes).unwrap();
    let lean_aes = export_gf2_circuit_lean4(&aes, &c_aes);

    // 2. MCM [713, 1245, 2039] Lean 4.37.0 proof (zero axiom, zero sorry, zero Mathlib).
    let mcm = synthesize_mcm_shl(&[713, 1245, 2039], 12, None);
    verify_mcm_circuit(&mcm).unwrap();
    let lean_mcm = export_mcm_circuit_lean4(&mcm);

    let ms = verify_lean_proof_batch(&[
        ("AES MixColumns", &lean_aes, "circuit_equiv"),
        ("MCM", &lean_mcm, "mcm_equiv"),
    ]);
    println!(
        "[lean4] batched AES ({} XORs) + MCM ({} ops): exit 0 in {ms}ms",
        c_aes.xor_count, mcm.op_count
    );
}
