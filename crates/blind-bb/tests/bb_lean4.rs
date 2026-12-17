//! Wave 59B: Real Busy Beaver (`bbchallenge`) formal decider, zero-false-positive
//! adversarial suite, CTL micro-verifier soundness tests, and live Lean 4.37.0 kernel checking.

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::Instant;

use blind_bb::{
    decide_bb_tm, decide_ctl, simulate_tm, verify_ctl_certificate, BbDecision, BbNonHaltingProof,
    BbVerdict, SimOutcome, TuringMachine,
};

fn find_lean_exe() -> &'static PathBuf {
    static LEAN_EXE: OnceLock<PathBuf> = OnceLock::new();
    LEAN_EXE.get_or_init(|| {
        let name = if cfg!(windows) { "lean.exe" } else { "lean" };
        for key in ["USERPROFILE", "HOME"] {
            if let Some(home) = std::env::var_os(key) {
                let toolchains = PathBuf::from(&home).join(".elan").join("toolchains");
                if let Ok(entries) = std::fs::read_dir(&toolchains) {
                    let mut cands: Vec<PathBuf> = entries
                        .filter_map(|e| e.ok().map(|d| d.path()))
                        .filter(|dir| dir.join("lib").join("lean").join("Init.olean").is_file())
                        .map(|dir| dir.join("bin").join(name))
                        .filter(|p| p.is_file())
                        .collect();
                    cands.sort();
                    if let Some(p) = cands.pop() {
                        return p;
                    }
                }
                let shim = PathBuf::from(home).join(".elan").join("bin").join(name);
                if shim.is_file() {
                    return shim;
                }
            }
        }
        if let Some(paths) = std::env::var_os("PATH") {
            for dir in std::env::split_paths(&paths) {
                let cand = dir.join(name);
                if cand.is_file() {
                    return cand;
                }
            }
        }
        PathBuf::from("lean")
    })
}

fn assert_clean_lean4_static(label: &str, code: &str) {
    for forbidden in [
        "axiom ",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
    ] {
        assert!(
            !code.contains(forbidden),
            "[{label}] emitted Lean 4 code contains forbidden token `{forbidden}`"
        );
    }
    assert!(
        code.contains("namespace BlindBB") && code.contains("end BlindBB"),
        "[{label}] missing BlindBB namespace"
    );
    assert!(
        code.contains("theorem tm_never_halts : ∀ n : Nat, (tmRun n).halted = false"),
        "[{label}] missing tm_never_halts theorem"
    );
}

fn check_lean4_batch(cases: &[(&str, String)]) -> u128 {
    let mut combined = String::new();
    for (i, (label, code)) in cases.iter().enumerate() {
        assert_clean_lean4_static(label, code);
        let _ = writeln!(combined, "namespace Case_{i}");
        combined.push_str(code);
        let _ = writeln!(combined, "\n#print axioms BlindBB.tm_never_halts");
        let _ = writeln!(combined, "end Case_{i}\n");
    }
    let start = Instant::now();
    let mut child = Command::new(find_lean_exe())
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to invoke lean 4.37.0");
    child
        .stdin
        .take()
        .expect("lean stdin")
        .write_all(combined.as_bytes())
        .expect("write Lean 4 batch to stdin");
    let output = child.wait_with_output().expect("wait for lean");
    let elapsed_ms = start.elapsed().as_millis();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "[blind-bb batch] lean.exe failed (exit {:?}) in {elapsed_ms}ms:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
        output.status.code()
    );
    assert!(
        !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool"),
        "[blind-bb batch] forbidden axiom in stdout:\n{stdout}"
    );
    for (i, (label, _)) in cases.iter().enumerate() {
        let needle = format!("Case_{i}.BlindBB.tm_never_halts");
        assert!(
            stdout.contains(&needle),
            "[{label}] missing axiom summary `{needle}` in stdout:\n{stdout}"
        );
    }
    elapsed_ms
}

#[test]
fn parser_and_canonical_roundtrip() {
    let valid = [
        ("1RB1LB_1LA1RH", 2u8, 2u8, "1RB1LB_1LA1RZ"),
        (
            "1RB1LB_1LA0LC_1RH1LD_1RD0RA",
            4,
            2,
            "1RB1LB_1LA0LC_1RZ1LD_1RD0RA",
        ),
        (
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA",
            6,
            2,
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA",
        ),
        (
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_...0RA",
            6,
            2,
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA",
        ),
        (
            "1RB2LB1RC_0RC2LC1RZ_2RB0LA1RA",
            3,
            3,
            "1RB2LB1RC_0RC2LC1RZ_2RB0LA1RA",
        ),
    ];
    for &(spec, q, k, canon) in &valid {
        let tm =
            TuringMachine::parse(spec).unwrap_or_else(|e| panic!("parse `{spec}` failed: {e}"));
        assert_eq!(tm.num_states, q);
        assert_eq!(tm.num_symbols, k);
        assert_eq!(tm.canonical_spec(), canon);
        let tm2 = TuringMachine::parse(&tm.canonical_spec()).expect("roundtrip parse");
        assert_eq!(tm, tm2);
    }

    for invalid in [
        "",
        "1RB",
        "1RB1LB_1LA",
        "2RB1LB_1LA1RZ",
        "1XB1LB_1LA1RZ",
        "1RC1LB_1LA1RZ",
    ] {
        assert!(
            TuringMachine::parse(invalid).is_err(),
            "expected parse error for `{invalid}`"
        );
    }
}

#[test]
fn adversarial_zero_false_positives_real_halters() {
    // 12 real halting Turing machines spanning BB(2), BB(3), BB(4), BB(5), BB(6), and 3x3.
    // Includes BB(2) champ (6), BB(3) champs (14 & 21), BB(4) champ (107),
    // Schult 1983 BB(5) (134,467), Uhing 1984/1986 BB(5) (>2M), and Marxen-Buntrock BB(5) champ (47M).
    type HalterCase<'a> = (&'a str, &'a str, u64, Option<(u64, u64)>);
    let real_halters: &[HalterCase<'_>] = &[
        ("bb2_champ_6", "1RB1LB_1LA1RH", 100, Some((6, 4))),
        ("bb3_sigma_14", "1RB1RH_0RC1RB_1LC1LA", 100, Some((14, 6))),
        ("bb3_shift_21", "1RB1RH_1LB0RC_1LC1LA", 100, Some((21, 5))),
        (
            "bb4_halter_16",
            "1RB1LB_1LA0LC_1RH1LD_1RD0RB",
            100,
            Some((16, 3)),
        ),
        (
            "bb4_champ_107",
            "1RB1LB_1LA0LC_1RH1LD_1RD0RA",
            500,
            Some((107, 13)),
        ),
        (
            "tm3x3_halter_31",
            "1RB1LA1RZ_2LA0RC1RA_1LB1LA2RC",
            200,
            Some((31, 5)),
        ),
        (
            "tm3x3_halter_42",
            "1RB1RC1RZ_1LC2LB2RC_1RA0RB1LA",
            200,
            Some((42, 4)),
        ),
        (
            "bb6_halter_34",
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0LD",
            200,
            Some((34, 5)),
        ),
        (
            "bb5_schult_134467",
            "1RB0LC_1RC1RD_1LA0RB_0RE1RZ_1LC1RA",
            200_000,
            Some((134_467, 501)),
        ),
        (
            "bb5_uhing_1984_2m",
            "1RB1LC_0LA0LD_1LA1LZ_1LB1RE_0RD0RB",
            5_000,
            None,
        ),
        (
            "bb5_uhing_1986_2m",
            "1RB1RZ_1LC1RC_0RE0LD_1LC0LB_1RD1RA",
            5_000,
            None,
        ),
        (
            "bb5_champ_47m",
            "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA",
            5_000,
            None,
        ),
    ];

    for &(name, spec, full_budget, expected_halt) in real_halters {
        // 1. Full budget check: must halt with exact steps/ones when within budget, never NonHalting!
        let dec = decide_bb_tm(spec, full_budget, false).expect("decide_bb_tm");
        assert_ne!(
            dec.status, "non_halting",
            "FALSE POSITIVE on real halter `{name}` ({spec}): {dec:?}"
        );
        if let Some((exp_steps, exp_ones)) = expected_halt {
            assert_eq!(
                dec.verdict,
                BbVerdict::Halted {
                    steps: exp_steps,
                    ones: exp_ones,
                },
                "exact halt mismatch for `{name}`"
            );
        } else {
            assert_eq!(
                dec.status, "unknown",
                "long-running halter `{name}` under {full_budget} steps must be Unknown"
            );
        }

        // 2. Truncated budget check: force `simulate_tm` to return Running so `decide_ctl` is
        //    exercised directly on every halting machine — MUST STILL NEVER emit NonHalting!
        let short_budget = match expected_halt {
            Some((s, _)) if s > 5 => s / 2,
            _ => 2_000,
        };
        let dec_short = decide_bb_tm(spec, short_budget, false).expect("short decide_bb_tm");
        assert_ne!(
            dec_short.status, "non_halting",
            "FALSE POSITIVE under truncated budget ({short_budget}) on real halter `{name}`: {dec_short:?}"
        );
    }

    // Also verify Uhing 1984 & 1986 genuinely halt under full simulation (fast in release!).
    let uhing84 = TuringMachine::parse("1RB1LC_0LA0LD_1LA1LZ_1LB1RE_0RD0RB").unwrap();
    assert_eq!(
        simulate_tm(&uhing84, 2_500_000),
        SimOutcome::Halted {
            steps: 2_133_492,
            ones: 1_915,
        }
    );
    let uhing86 = TuringMachine::parse("1RB1RZ_1LC1RC_0RE0LD_1LC0LB_1RD1RA").unwrap();
    assert_eq!(
        simulate_tm(&uhing86, 2_500_000),
        SimOutcome::Halted {
            steps: 2_358_064,
            ones: 1_471,
        }
    );
}

#[test]
fn ctl_micro_verifier_rejects_tampered_certificates() {
    let tm = TuringMachine::parse("1RB1RD_1LC1RZ_1RD1LB_0LB0RA").unwrap();
    let cert = decide_ctl(&tm, 2_000).expect("valid CTL for BB(4) b=2 machine");
    assert!(verify_ctl_certificate(&tm, &cert));

    // 1. Removing initial blank config (0, 0, 0, 0) must be rejected.
    let mut bad_init = cert.clone();
    bad_init.allowed.retain(|&t| t != (0, 0, 0, 0));
    assert!(!verify_ctl_certificate(&tm, &bad_init));

    // 2. Violating blank-invariance `left_dfa[0][0] == 0` must be rejected.
    let mut bad_blank = cert.clone();
    bad_blank.left_dfa[0][0] = 1;
    assert!(!verify_ctl_certificate(&tm, &bad_blank));

    // 3. Dropping a reachable inductive successor must be rejected.
    let mut bad_closure = cert.clone();
    bad_closure.allowed.pop();
    assert!(!verify_ctl_certificate(&tm, &bad_closure));

    // 4. Injecting a halting `(q, h)` state `(1, 1)` (`1RZ` in state B on symbol 1) must be rejected.
    let mut bad_halt = cert;
    bad_halt.allowed.push((1, 0, 1, 0));
    assert!(!verify_ctl_certificate(&tm, &bad_halt));
}

#[test]
fn live_lean4_verification_periodic_translated_and_real_ctl() {
    let cases: &[(&str, &str, &str)] = &[
        // Periodic cyclers (BB(4) & BB(6))
        (
            "periodic_bb4",
            "1RB1LD_1RC1LB_1LC1LA_0RA1RZ",
            "periodic_cycler",
        ),
        (
            "periodic_bb6",
            "1RB0RC_1LA0LA_1RE1LB_1RZ0LC_1RE1RA_1RB1LE",
            "periodic_cycler",
        ),
        // Translated cyclers (right-drifting BB(5), left-drifting BB(5), and 3x3)
        (
            "translated_bb5_right",
            "1RB1LB_1RE0RE_0RA1LE_1RD1RZ_0LA1LA",
            "translated_cycler",
        ),
        (
            "translated_bb5_left",
            "1RB1LD_1RE0LB_1LB0LC_1RZ1LA_1LC1RA",
            "translated_cycler",
        ),
        (
            "translated_3x3",
            "1RB2LB1RC_0RC2LC1RZ_2RB0LA1RA",
            "translated_cycler",
        ),
        // 5 REAL unmodified BB(4) / BB(5) / BB(6) CTL-decided machines (all with active 1RZ!)
        ("ctl_bb4_b2", "1RB1RD_1LC1RZ_1RD1LB_0LB0RA", "ctl"),
        ("ctl_bb4_b1", "1RB1RD_1LD1LC_1RZ1LC_0RA0LB", "ctl"),
        ("ctl_bb5_b2", "1RB0LD_1RE1RE_0LD1RA_0LA1LA_1RC1RZ", "ctl"),
        ("ctl_bb5_k2", "1RB1LC_0RC1RB_1RD0LE_1LA1LD_1RZ0LA", "ctl"),
        (
            "ctl_bb6_b1",
            "1RB1LB_1LF1RE_0LA1LC_0RC1RD_0LC1LF_1RZ1RB",
            "ctl",
        ),
    ];

    let mut ctl_verified = 0usize;
    let mut batch: Vec<(&str, String)> = Vec::with_capacity(cases.len());
    for &(label, spec, expected_cat) in cases {
        let dec = decide_bb_tm(spec, 5_000, true).expect("decide_bb_tm with lean4");
        assert_eq!(dec.status, "non_halting", "[{label}] expected non_halting");
        assert_eq!(
            dec.category, expected_cat,
            "[{label}] category mismatch: got {}",
            dec.category
        );
        let lean = dec.lean4.expect("expected lean4 proof string");
        batch.push((label, lean));
        if let BbVerdict::NonHalting {
            proof: BbNonHaltingProof::Ctl { certificate },
        } = &dec.verdict
        {
            let tm = TuringMachine::parse(spec).unwrap();
            assert!(verify_ctl_certificate(&tm, certificate));
            ctl_verified += 1;
        }
    }
    let ms = check_lean4_batch(&batch);
    eprintln!(
        "[LEAN4 4.37.0 PASS] batched {} BlindBB proofs in {ms} ms",
        batch.len()
    );
    assert!(ctl_verified >= 5, "expected >= 5 real CTL Lean 4 proofs");
}

#[test]
fn corpus_audit_28_real_bbchallenge_machines_and_serde() {
    let corpus: &[(&str, &str, &str)] = &[
        // Halted (within 5000 steps)
        ("bb2_champ", "1RB1LB_1LA1RH", "halted"),
        ("bb3_sigma", "1RB1RH_0RC1RB_1LC1LA", "halted"),
        ("bb3_shift", "1RB1RH_1LB0RC_1LC1LA", "halted"),
        ("bb4_halter_16", "1RB1LB_1LA0LC_1RH1LD_1RD0RB", "halted"),
        ("bb4_champ", "1RB1LB_1LA0LC_1RH1LD_1RD0RA", "halted"),
        (
            "bb6_halter_34",
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0LD",
            "halted",
        ),
        ("tm3x3_halter_31", "1RB1LA1RZ_2LA0RC1RA_1LB1LA2RC", "halted"),
        ("tm3x3_halter_42", "1RB1RC1RZ_1LC2LB2RC_1RA0RB1LA", "halted"),
        // Periodic cyclers
        (
            "bb4_periodic_p2",
            "1RB1LD_1RC1LB_1LC1LA_0RA1RZ",
            "periodic_cycler",
        ),
        (
            "bb4_periodic_p8",
            "1RB0LC_1LA0LA_0RA1RZ_0RC1LD",
            "periodic_cycler",
        ),
        (
            "bb5_periodic_p6",
            "1RB1LA_1RD1RZ_1LD1LC_0RE0RE_0LC1LB",
            "periodic_cycler",
        ),
        (
            "bb6_periodic_p14",
            "1RB0RC_1LA0LA_1RE1LB_1RZ0LC_1RE1RA_1RB1LE",
            "periodic_cycler",
        ),
        // Translated cyclers
        ("bb3_trans_l", "1RB1LA_0RC0LB_1LA1RZ", "translated_cycler"),
        (
            "bb4_trans_r",
            "1RB0RA_0LB1LA_1RZ0LA_0LA0LC",
            "translated_cycler",
        ),
        (
            "bb5_trans_r",
            "1RB1LB_1RE0RE_0RA1LE_1RD1RZ_0LA1LA",
            "translated_cycler",
        ),
        (
            "bb5_trans_l",
            "1RB1LD_1RE0LB_1LB0LC_1RZ1LA_1LC1RA",
            "translated_cycler",
        ),
        (
            "bb6_trans_r",
            "1RB1RE_0RC0LD_1LC0LA_0RA0RB_1RF1RZ_0RD0RA",
            "translated_cycler",
        ),
        (
            "tm3x3_trans",
            "1RB2LB1RC_0RC2LC1RZ_2RB0LA1RA",
            "translated_cycler",
        ),
        // CTL regular invariants (BB(4), BB(5), BB(6))
        ("bb4_ctl_b2", "1RB1RD_1LC1RZ_1RD1LB_0LB0RA", "ctl"),
        ("bb4_ctl_b1", "1RB1RD_1LD1LC_1RZ1LC_0RA0LB", "ctl"),
        ("bb5_ctl_b2", "1RB0LD_1RE1RE_0LD1RA_0LA1LA_1RC1RZ", "ctl"),
        ("bb5_ctl_k2", "1RB1LC_0RC1RB_1RD0LE_1LA1LD_1RZ0LA", "ctl"),
        (
            "bb6_ctl_b1",
            "1RB1LB_1LF1RE_0LA1LC_0RC1RD_0LC1LF_1RZ1RB",
            "ctl",
        ),
        (
            "bb6_ctl_k1",
            "1RB1RE_1LD1RA_0RF1RB_0LD0LC_0RB1LC_1RB1RZ",
            "ctl",
        ),
        // Open / long-running holdouts (honestly Unknown under 5000 steps)
        (
            "bb5_champ_47m",
            "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA",
            "unknown",
        ),
        (
            "bb5_schult_134k",
            "1RB0LC_1RC1RD_1LA0RB_0RE1RZ_1LC1RA",
            "unknown",
        ),
        (
            "bb5_skelet_1",
            "1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC",
            "unknown",
        ),
        (
            "bb6_antihydra",
            "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA",
            "unknown",
        ),
    ];

    let mut counts = std::collections::BTreeMap::new();
    for &(name, spec, expected_cat) in corpus {
        let dec = decide_bb_tm(spec, 5_000, false).expect("corpus decide_bb_tm");
        assert_eq!(
            dec.category, expected_cat,
            "[{name}] expected `{expected_cat}`, got `{}`",
            dec.category
        );
        // Verify full serde JSON roundtrip.
        let json = serde_json::to_string(&dec).expect("serialize BbDecision");
        let parsed: BbDecision = serde_json::from_str(&json).expect("deserialize BbDecision");
        assert_eq!(dec, parsed);
        *counts.entry(dec.category).or_insert(0usize) += 1;
    }

    eprintln!("CORPUS COUNTS (N={}): {:?}", corpus.len(), counts);
    assert_eq!(counts["halted"], 8);
    assert_eq!(counts["periodic_cycler"], 4);
    assert_eq!(counts["translated_cycler"], 6);
    assert_eq!(counts["ctl"], 6);
    assert_eq!(counts["unknown"], 4);
}
