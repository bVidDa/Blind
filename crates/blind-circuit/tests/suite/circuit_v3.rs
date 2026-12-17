use std::fmt::Write as _;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

use blind_circuit::{
    certify_aes_mixcolumns_92_xor, certify_gf2_circuit, export_gf2_wide_circuit_lean4,
    optimize_gf2_circuit_v3, optimize_gf2_wide_v3, synthesize_gf2_v3, synthesize_gf2_xor_opt,
    synthesize_gf2_xor_v2, verify_gf2_circuit, verify_gf2_circuit_wide, Gf2RewriteV3Options,
    Gf2SynthOptions, AES_MIXCOLUMNS_92_XOR_OPS, AES_MIXCOLUMNS_92_XOR_OUTPUTS,
    FIPS197_AES_MIXCOLUMNS_ROWS,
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

fn byte_kron_i8(byte_mat: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let br_n = byte_mat.len();
    let bc_n = byte_mat[0].len();
    let mut mat = vec![vec![0u8; bc_n * 8]; br_n * 8];
    for br in 0..br_n {
        for bc in 0..bc_n {
            if byte_mat[br][bc] == 1 {
                for b in 0..8 {
                    mat[br * 8 + b][bc * 8 + b] = 1;
                }
            }
        }
    }
    mat
}

fn matrix_to_row_masks(mat: &[Vec<u8>]) -> Vec<u128> {
    mat.iter()
        .map(|row| {
            let mut m = 0u128;
            for (c, &b) in row.iter().enumerate() {
                if b == 1 {
                    m |= 1u128 << c;
                }
            }
            m
        })
        .collect()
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

fn camellia_p_64x64() -> Vec<Vec<u8>> {
    // RFC 3713 Section 2.2 P-function (8x8 byte matrix Kronecker I_8).
    let p8 = vec![
        vec![1, 0, 1, 1, 0, 1, 1, 1],
        vec![1, 1, 0, 1, 1, 0, 1, 1],
        vec![1, 1, 1, 0, 1, 1, 0, 1],
        vec![0, 1, 1, 1, 1, 1, 1, 0],
        vec![1, 1, 0, 0, 0, 1, 1, 1],
        vec![0, 1, 1, 0, 1, 0, 1, 1],
        vec![0, 0, 1, 1, 1, 1, 0, 1],
        vec![1, 0, 0, 1, 1, 1, 1, 0],
    ];
    byte_kron_i8(&p8)
}

fn aria_diffusion_128x128() -> Vec<Vec<u8>> {
    // RFC 5794 Section 2.2 16x16 involutory diffusion matrix A Kronecker I_8.
    let rows_idx: [&[usize]; 16] = [
        &[3, 4, 6, 8, 9, 13, 14],
        &[2, 5, 7, 8, 9, 12, 15],
        &[1, 4, 6, 10, 11, 12, 15],
        &[0, 5, 7, 10, 11, 13, 14],
        &[0, 2, 5, 8, 11, 14, 15],
        &[1, 3, 4, 9, 10, 14, 15],
        &[0, 2, 7, 9, 10, 12, 13],
        &[1, 3, 6, 8, 11, 12, 13],
        &[0, 1, 4, 7, 10, 13, 15],
        &[0, 1, 5, 6, 11, 12, 14],
        &[2, 3, 5, 6, 8, 13, 15],
        &[2, 3, 4, 7, 9, 12, 14],
        &[1, 2, 6, 7, 9, 11, 12],
        &[0, 3, 6, 7, 8, 10, 13],
        &[0, 3, 4, 5, 9, 11, 14],
        &[1, 2, 4, 5, 8, 10, 15],
    ];
    let mut a16 = vec![vec![0u8; 16]; 16];
    for (r, idxs) in rows_idx.iter().enumerate() {
        for &c in *idxs {
            a16[r][c] = 1;
        }
    }
    for i in 0..16 {
        for j in 0..16 {
            assert_eq!(a16[i][j], a16[j][i], "ARIA A must be symmetric");
            let mut dot = 0u8;
            for k in 0..16 {
                dot ^= a16[i][k] & a16[k][j];
            }
            assert_eq!(dot, u8::from(i == j), "ARIA A^2 must equal I_16");
        }
    }
    byte_kron_i8(&a16)
}

fn lean_executable() -> PathBuf {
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
            let cand = PathBuf::from(home).join(".elan").join("bin").join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    PathBuf::from("lean")
}

fn assert_clean_lean4_proof(label: &str, src: &str) {
    assert!(
        src.contains("namespace BlindCircuit"),
        "{label}: missing namespace BlindCircuit"
    );
    assert!(
        src.contains("theorem circuit_equiv"),
        "{label}: missing theorem circuit_equiv"
    );
    for forbidden in ["axiom", "sorry", "admit", "import Mathlib", "native_decide"] {
        assert!(
            !src.contains(forbidden),
            "{label}: Lean 4 proof must not contain `{forbidden}`"
        );
    }
}

fn verify_lean4_batch_live(cases: &[(&str, &str)], max_ms_release: u128) -> u128 {
    let mut combined = String::new();
    for (i, &(label, src)) in cases.iter().enumerate() {
        assert_clean_lean4_proof(label, src);
        let _ = writeln!(combined, "namespace Case_{i}");
        combined.push_str(src);
        let _ = writeln!(combined, "\n#print axioms BlindCircuit.circuit_equiv");
        let _ = writeln!(combined, "end Case_{i}\n");
    }
    let start = Instant::now();
    let mut child = Command::new(lean_executable())
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn Lean 4.37.0 via PATH or ~/.elan/bin");
    child
        .stdin
        .take()
        .expect("lean stdin")
        .write_all(combined.as_bytes())
        .expect("write Lean 4 proof batch to stdin");
    let out = child.wait_with_output().expect("wait for lean");
    let ms = start.elapsed().as_millis();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean 4.37.0 failed on batch:\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool"),
        "Lean 4.37.0 batch used forbidden axiom:\n{stdout}"
    );
    for (i, &(label, _)) in cases.iter().enumerate() {
        let needle = format!("Case_{i}.BlindCircuit.circuit_equiv");
        assert!(
            stdout.contains(&needle),
            "{label}: missing axiom summary `{needle}` in stdout:\n{stdout}"
        );
    }
    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            max_ms_release
        } else {
            max_ms_release * 10
        };
        assert!(
            ms < ceiling,
            "Lean 4.37.0 batch verification exceeded {ceiling}ms (took {ms}ms)"
        );
    }
    let _ = max_ms_release;
    ms
}

#[test]
fn determinism_par_eq_seq_v3() {
    // 1. Direct post-synthesis optimizer v3 determinism (u64) on AES 32x32.
    let aes = aes_mixcolumns_32x32();
    let base_aes = synthesize_gf2_xor_opt(
        &aes,
        Gf2SynthOptions {
            num_trials: 4,
            local_opt: false,
            ..Default::default()
        },
    );
    let rw_opts = Gf2RewriteV3Options {
        max_rounds: 1,
        ripup_probes: 8,
        seed: 0x59A0_DEAD_BEEF_0001,
        ..Default::default()
    };
    let opt_par = optimize_gf2_circuit_v3(
        &base_aes,
        Gf2RewriteV3Options {
            parallel: true,
            ..rw_opts
        },
    );
    let opt_seq = optimize_gf2_circuit_v3(
        &base_aes,
        Gf2RewriteV3Options {
            parallel: false,
            ..rw_opts
        },
    );
    assert_eq!(
        opt_par, opt_seq,
        "optimize_gf2_circuit_v3 par vs seq must be bit-identical"
    );
    verify_gf2_circuit(&aes, &opt_par).unwrap();
    assert!(opt_par.xor_count <= base_aes.xor_count);

    // 2. End-to-end synthesize_gf2_v3 determinism on AES 32x32.
    let synth_opts = Gf2SynthOptions {
        num_trials: 4,
        ..Default::default()
    };
    let aes_par = synthesize_gf2_v3(
        &aes,
        Gf2SynthOptions {
            parallel: true,
            ..synth_opts
        },
    );
    let aes_seq = synthesize_gf2_v3(
        &aes,
        Gf2SynthOptions {
            parallel: false,
            ..synth_opts
        },
    );
    assert_eq!(
        aes_par, aes_seq,
        "synthesize_gf2_v3 AES 32x32 par vs seq must be bit-identical"
    );
    verify_gf2_circuit_wide(&aes, &aes_par).unwrap();

    // 3. Wide u128 determinism on Camellia 64x64 and ARIA 128x128.
    let cam = camellia_p_64x64();
    let cam_opts = Gf2SynthOptions {
        num_trials: 2,
        ..Default::default()
    };
    let cam_par = synthesize_gf2_v3(
        &cam,
        Gf2SynthOptions {
            parallel: true,
            ..cam_opts
        },
    );
    let cam_seq = synthesize_gf2_v3(
        &cam,
        Gf2SynthOptions {
            parallel: false,
            ..cam_opts
        },
    );
    assert_eq!(
        cam_par, cam_seq,
        "synthesize_gf2_v3 Camellia 64x64 par vs seq must be bit-identical"
    );
    verify_gf2_circuit_wide(&cam, &cam_par).unwrap();

    let aria = aria_diffusion_128x128();
    let aria_par = synthesize_gf2_v3(
        &aria,
        Gf2SynthOptions {
            num_trials: 2,
            parallel: true,
            ..Default::default()
        },
    );
    let aria_seq = synthesize_gf2_v3(
        &aria,
        Gf2SynthOptions {
            num_trials: 2,
            parallel: false,
            ..Default::default()
        },
    );
    assert_eq!(
        aria_par, aria_seq,
        "synthesize_gf2_v3 ARIA 128x128 par vs seq must be bit-identical"
    );
    verify_gf2_circuit_wide(&aria, &aria_par).unwrap();
}

#[test]
fn benchmarks_aes_whirlpool_camellia_aria_v3_fast() {
    // Fast deterministic verification across AES, Whirlpool, Camellia, and ARIA (v3 <= v2).
    let aes = aes_mixcolumns_32x32();
    let aes_v2 = synthesize_gf2_xor_v2(
        &aes,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    let aes_v3 = synthesize_gf2_v3(
        &aes,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    verify_gf2_circuit_wide(&aes, &aes_v3).expect("AES MixColumns v3 must verify bit-exact");
    assert!(
        aes_v3.xor_count <= aes_v2.xor_count,
        "AES v3 ({}) must be <= v2 ({})",
        aes_v3.xor_count,
        aes_v2.xor_count
    );

    let wp = whirlpool_mds_64x64();
    let wp_base = synthesize_gf2_xor_v2(
        &wp,
        Gf2SynthOptions {
            num_trials: 2,
            ..Default::default()
        },
    );
    let c_wp = optimize_gf2_wide_v3(
        &wp_base,
        Gf2RewriteV3Options {
            max_rounds: 1,
            ..Default::default()
        },
    );
    verify_gf2_circuit_wide(&wp, &c_wp).expect("Whirlpool 64x64 v3 must verify bit-exact");
    assert!(
        c_wp.xor_count <= wp_base.xor_count,
        "Whirlpool v3 ({}) must be <= v2 ({})",
        c_wp.xor_count,
        wp_base.xor_count
    );

    let cam = camellia_p_64x64();
    let cam_base = synthesize_gf2_xor_v2(
        &cam,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    let c_cam = synthesize_gf2_v3(
        &cam,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    verify_gf2_circuit_wide(&cam, &c_cam).expect("Camellia 64x64 v3 must verify bit-exact");
    assert!(
        c_cam.xor_count <= cam_base.xor_count,
        "Camellia v3 ({}) must be <= v2 ({})",
        c_cam.xor_count,
        cam_base.xor_count
    );

    let aria = aria_diffusion_128x128();
    let aria_base = synthesize_gf2_xor_v2(
        &aria,
        Gf2SynthOptions {
            num_trials: 2,
            ..Default::default()
        },
    );
    let c_aria = synthesize_gf2_v3(
        &aria,
        Gf2SynthOptions {
            num_trials: 2,
            ..Default::default()
        },
    );
    verify_gf2_circuit_wide(&aria, &c_aria).expect("ARIA 128x128 v3 must verify bit-exact");
    assert!(
        c_aria.xor_count <= aria_base.xor_count,
        "ARIA v3 ({}) must be <= v2 ({})",
        c_aria.xor_count,
        aria_base.xor_count
    );
}

#[test]
#[ignore = "SOTA KPI sweep; run with --ignored"]
fn benchmarks_aes_whirlpool_camellia_aria_v3() {
    // 1. FIPS-197 AES 32x32 MixColumns: target <= 92 XORs in < 4 s (published SOTA: Maximov 91 / XZL 92).
    let aes = aes_mixcolumns_32x32();
    let aes_opts = Gf2SynthOptions {
        num_trials: if cfg!(debug_assertions) { 8 } else { 48 },
        ..Default::default()
    };
    let t0 = Instant::now();
    let c_aes = synthesize_gf2_v3(&aes, aes_opts);
    let ms_aes = t0.elapsed().as_millis();
    verify_gf2_circuit_wide(&aes, &c_aes).expect("AES MixColumns v3 must verify bit-exact");
    println!(
        "[w59a] AES 32x32 MixColumns v3: xors={} (depth={}, published SOTA: Maximov 91 / XZL 92), time={}ms",
        c_aes.xor_count,
        c_aes.max_depth(),
        ms_aes
    );
    #[cfg(not(debug_assertions))]
    {
        assert!(
            c_aes.xor_count <= 92,
            "AES 32x32 v3 must achieve <= 92 XORs, got {}",
            c_aes.xor_count
        );
        assert!(
            ms_aes < 4000,
            "AES 32x32 v3 must finish in < 4000ms in release, took {ms_aes}ms"
        );
    }

    // 2. Whirlpool 64x64 MDS: strictly beats v2 baseline (471 XORs).
    let wp = whirlpool_mds_64x64();
    let wp_base = synthesize_gf2_xor_v2(
        &wp,
        Gf2SynthOptions {
            num_trials: if cfg!(debug_assertions) { 4 } else { 24 },
            ..Default::default()
        },
    );
    let t1 = Instant::now();
    let c_wp = optimize_gf2_wide_v3(
        &wp_base,
        Gf2RewriteV3Options {
            max_rounds: if cfg!(debug_assertions) { 1 } else { 3 },
            ..Default::default()
        },
    );
    let ms_wp = t1.elapsed().as_millis();
    verify_gf2_circuit_wide(&wp, &c_wp).expect("Whirlpool 64x64 v3 must verify bit-exact");
    println!(
        "[w59a] Whirlpool 64x64 MDS: v2={} -> v3={} (depth={}), opt_time={}ms",
        wp_base.xor_count,
        c_wp.xor_count,
        c_wp.max_depth(),
        ms_wp
    );
    assert!(
        c_wp.xor_count <= wp_base.xor_count,
        "Whirlpool v3 ({}) must be <= v2 baseline ({})",
        c_wp.xor_count,
        wp_base.xor_count
    );
    #[cfg(not(debug_assertions))]
    assert!(
        c_wp.xor_count < wp_base.xor_count,
        "Whirlpool v3 ({}) must strictly improve on v2 baseline ({})",
        c_wp.xor_count,
        wp_base.xor_count
    );

    // 3. Camellia 64x64 P-function (RFC 3713): exact optimal 128 XORs (beating 136 v2 baseline).
    let cam = camellia_p_64x64();
    let cam_base = synthesize_gf2_xor_v2(&cam, Gf2SynthOptions::default());
    let t2 = Instant::now();
    let c_cam = synthesize_gf2_v3(&cam, Gf2SynthOptions::default());
    let ms_cam = t2.elapsed().as_millis();
    verify_gf2_circuit_wide(&cam, &c_cam).expect("Camellia 64x64 v3 must verify bit-exact");
    println!(
        "[w59a] Camellia 64x64 P-function: v2={} -> v3={} (depth={}), time={}ms",
        cam_base.xor_count,
        c_cam.xor_count,
        c_cam.max_depth(),
        ms_cam
    );
    assert!(
        c_cam.xor_count <= 128 && c_cam.xor_count < cam_base.xor_count,
        "Camellia 64x64 v3 must achieve <= 128 XORs and beat v2 ({}), got {}",
        cam_base.xor_count,
        c_cam.xor_count
    );

    // 4. ARIA 128x128 diffusion layer (RFC 5794): strictly <= v2 baseline (390 -> 384).
    let aria = aria_diffusion_128x128();
    let aria_base = synthesize_gf2_xor_v2(
        &aria,
        Gf2SynthOptions {
            num_trials: 4,
            ..Default::default()
        },
    );
    let t3 = Instant::now();
    let c_aria = synthesize_gf2_v3(
        &aria,
        Gf2SynthOptions {
            num_trials: 16,
            ..Default::default()
        },
    );
    let ms_aria = t3.elapsed().as_millis();
    verify_gf2_circuit_wide(&aria, &c_aria).expect("ARIA 128x128 v3 must verify bit-exact");
    println!(
        "[w59a] ARIA 128x128 involution: v2={} -> v3={} (depth={}), time={}ms",
        aria_base.xor_count,
        c_aria.xor_count,
        c_aria.max_depth(),
        ms_aria
    );
    assert!(
        c_aria.xor_count <= aria_base.xor_count,
        "ARIA 128x128 v3 ({}) must be <= v2 baseline ({})",
        c_aria.xor_count,
        aria_base.xor_count
    );
}

#[test]
fn external_certifier_accepts_valid_and_rejects_corrupted() {
    // Cross-verify built-in FIPS197_AES_MIXCOLUMNS_ROWS against independently computed matrix.
    let aes = aes_mixcolumns_32x32();
    let computed_rows = matrix_to_row_masks(&aes);
    assert_eq!(
        computed_rows.as_slice(),
        &FIPS197_AES_MIXCOLUMNS_ROWS,
        "FIPS197_AES_MIXCOLUMNS_ROWS must match FIPS-197 AES MixColumns bit-for-bit"
    );

    // 1. Built-in 92-XOR AES MixColumns SLP verifies with depth 5.
    let ok = certify_aes_mixcolumns_92_xor(false);
    assert!(
        ok.verified,
        "92-XOR AES circuit must verify: {:?}",
        ok.error
    );
    assert_eq!(ok.rows, 32);
    assert_eq!(ok.cols, 32);
    assert_eq!(ok.xor_count, 92);
    assert_eq!(ok.depth, 5);
    assert!(ok.error.is_none());
    assert!(ok.lean4_source.is_none());

    // 2. Accepts non-canonical operand ordering (lhs > rhs) and direct input outputs.
    let small_rows = [0b0110u128, 0b1001, 0b0001];
    let small_ops = [(2, 1), (3, 0)]; // lhs > rhs allowed for external circuits!
    let small_outs = [4, 5, 0]; // output[2] taps primary input 0 directly.
    let ok_small = certify_gf2_circuit(&small_rows, 4, &small_ops, &small_outs, true);
    assert!(
        ok_small.verified,
        "valid external small circuit failed: {:?}",
        ok_small.error
    );
    assert_eq!(ok_small.depth, 1);
    assert!(ok_small.lean4_source.is_some());

    // 3. Rejects 1-bit flipped matrix row (with lean4_source == None).
    let mut bad_rows = FIPS197_AES_MIXCOLUMNS_ROWS;
    bad_rows[17] ^= 1u128 << 9;
    let r_mat = certify_gf2_circuit(
        &bad_rows,
        32,
        &AES_MIXCOLUMNS_92_XOR_OPS,
        &AES_MIXCOLUMNS_92_XOR_OUTPUTS,
        true,
    );
    assert!(!r_mat.verified);
    assert!(r_mat.error.as_deref().unwrap_or("").contains("row 17"));
    assert!(r_mat.lean4_source.is_none());

    // 4. Rejects 1-bit tampered gate operand.
    let mut bad_ops = AES_MIXCOLUMNS_92_XOR_OPS;
    bad_ops[40].0 ^= 1;
    let r_gate = certify_gf2_circuit(
        &FIPS197_AES_MIXCOLUMNS_ROWS,
        32,
        &bad_ops,
        &AES_MIXCOLUMNS_92_XOR_OUTPUTS,
        true,
    );
    assert!(!r_gate.verified);
    assert!(r_gate.error.is_some());
    assert!(r_gate.lean4_source.is_none());

    // 5. Rejects tampered output wire index (swapping two outputs).
    let mut bad_outs = AES_MIXCOLUMNS_92_XOR_OUTPUTS;
    bad_outs.swap(0, 1);
    let r_out = certify_gf2_circuit(
        &FIPS197_AES_MIXCOLUMNS_ROWS,
        32,
        &AES_MIXCOLUMNS_92_XOR_OPS,
        &bad_outs,
        true,
    );
    assert!(!r_out.verified);
    assert!(r_out.error.is_some());
    assert!(r_out.lean4_source.is_none());

    // 6. Rejects forward reference (wire >= cols + i) and out-of-bounds output index.
    let mut fwd_ops = AES_MIXCOLUMNS_92_XOR_OPS;
    fwd_ops[5] = (0, 32 + 5); // self-reference / forward ref!
    let r_fwd = certify_gf2_circuit(
        &FIPS197_AES_MIXCOLUMNS_ROWS,
        32,
        &fwd_ops,
        &AES_MIXCOLUMNS_92_XOR_OUTPUTS,
        true,
    );
    assert!(!r_fwd.verified);
    assert!(r_fwd.error.as_deref().unwrap_or("").contains("gate[5]"));
    assert!(r_fwd.lean4_source.is_none());

    let mut oob_outs = AES_MIXCOLUMNS_92_XOR_OUTPUTS;
    oob_outs[3] = 32 + 92; // out of bounds!
    let r_oob = certify_gf2_circuit(
        &FIPS197_AES_MIXCOLUMNS_ROWS,
        32,
        &AES_MIXCOLUMNS_92_XOR_OPS,
        &oob_outs,
        true,
    );
    assert!(!r_oob.verified);
    assert!(r_oob
        .error
        .as_deref()
        .unwrap_or("")
        .contains("out of bounds"));
    assert!(r_oob.lean4_source.is_none());

    // 7. Rejects invalid cols (0, 129), length mismatch, and high bit >= cols.
    assert!(!certify_gf2_circuit(&[1], 0, &[], &[0], true).verified);
    assert!(!certify_gf2_circuit(&[1], 129, &[], &[0], true).verified);
    assert!(!certify_gf2_circuit(&[1, 2], 4, &[], &[0], true).verified);
    assert!(!certify_gf2_circuit(&[1u128 << 4], 4, &[], &[0], true).verified);
}

#[test]
fn lean4_live_certification_aes_92_and_64x64() {
    // 1. Live Lean 4.37.0 certification of the external 92-XOR depth-5 AES MixColumns SLP.
    let cert_92 = certify_aes_mixcolumns_92_xor(true);
    assert!(cert_92.verified);
    assert_eq!(cert_92.xor_count, 92);
    assert_eq!(cert_92.depth, 5);
    let lean_92 = cert_92.lean4_source.as_deref().expect("Lean 4 source");

    // 2. Live Lean 4.37.0 verification of our synthesized v3 AES 32x32 circuit.
    let aes = aes_mixcolumns_32x32();
    let c_aes = synthesize_gf2_v3(
        &aes,
        Gf2SynthOptions {
            num_trials: 2,
            local_opt: false,
            ..Default::default()
        },
    );
    verify_gf2_circuit_wide(&aes, &c_aes).unwrap();
    let lean_synth = export_gf2_wide_circuit_lean4(&aes, &c_aes);

    // 3. Live Lean 4.37.0 certification of a 64x64 circuit (Camellia 64x64).
    let cam = camellia_p_64x64();
    let c_cam = synthesize_gf2_v3(
        &cam,
        Gf2SynthOptions {
            num_trials: 2,
            local_opt: false,
            ..Default::default()
        },
    );
    let cam_rows = matrix_to_row_masks(&cam);
    let cam_ops: Vec<(usize, usize)> = c_cam.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
    let cam_outs: Vec<usize> = c_cam.output_map.iter().map(|o| o.reg.unwrap()).collect();
    let cert_cam = certify_gf2_circuit(&cam_rows, 64, &cam_ops, &cam_outs, true);
    assert!(
        cert_cam.verified,
        "Camellia 64x64 cert failed: {:?}",
        cert_cam.error
    );
    let lean_cam = cert_cam
        .lean4_source
        .as_deref()
        .expect("Camellia Lean 4 source");

    let ms = verify_lean4_batch_live(
        &[
            ("External 92-XOR AES MixColumns", lean_92),
            ("Synthesized v3 AES MixColumns", &lean_synth),
            ("Camellia 64x64", lean_cam),
        ],
        6_000,
    );
    println!(
        "[w59a-lean4] batched 3 proofs (AES92, AESv3 {} XORs, Camellia {} XORs): exit 0 in {ms}ms",
        c_aes.xor_count, cert_cam.xor_count
    );
}
