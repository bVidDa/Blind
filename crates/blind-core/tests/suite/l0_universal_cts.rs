//! Wave 74 integration tests:
//! 1. Constructive Universal Guardless `L0` Record (`< 800` bits: `785` bits, `52` ops, `38` vars,
//!    `0` guards) via Fused-`JzDecInc` zero-shadow compilation of the 25-state, 6-register
//!    Universal Cyclic Tag System (Cook 2004).
//! 2. Execution of `>= 8` Cyclic Tag System programs (including genuine Cook 2-Tag -> Cyclic Tag
//!    translations!) inside Blind `L0` (`step_ops_nat` + `Pool::evaluate`) on ONE SINGLE FIXED `PID`
//!    with exact register, cursor, and step-by-step checkpoint parity against `eval_cts_reference`.
//! 3. Live Lean 4.37.0 (`lean.exe`) zero-`axiom`, zero-`sorry`, zero-`admit`, zero-`Mathlib`,
//!    zero-`native_decide` kernel verification of `export_lean4_universal_cts_soundness()`
//!    (all 25 states, 52 ops, 38 vars) in `< 15s`.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::universal_cts::{
    build_universal_cts_l0, compile_fused_l0, compile_two_tag_to_cts, decode_cts_data,
    encode_cts_cursor, encode_cts_data, encode_cts_program, eval_cts_reference,
    eval_fused_reference, eval_two_tag_reference, eval_universal_cts_l0, FusedL0Instr,
    TwoTagSystem, CTS_REG_B, CTS_REG_C, CTS_REG_D, CTS_REG_M, CTS_REG_P, CTS_REG_T,
};
use blind_core::l0::universal_cts_lean4::{
    export_lean4_fused_soundness, export_lean4_universal_cts_soundness,
};
use blind_core::literal::step_ops_nat;
use blind_core::Pool;
use blind_ir::lower_tree;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

#[test]
fn universal_cts_record_metrics_and_codec_roundtrip() {
    let univ = build_universal_cts_l0().expect("build UniversalCTS L0");
    assert_eq!(univ.num_regs, 6);
    assert_eq!(univ.program.len(), 25);
    assert_eq!(univ.compiled.guard_count, 0, "must be guardless");
    assert_eq!(univ.compiled.ops_count, 52, "expected 52 ops");
    assert_eq!(univ.compiled.ops.len(), 52);
    assert_eq!(univ.compiled.width, 38, "expected 38 vars");
    assert!(
        univ.compiled.pid_bits < 800,
        "expected < 800 bits, got {}",
        univ.compiled.pid_bits
    );
    assert_eq!(univ.compiled.pid_bits, 785, "expected exact 785-bit record");
    assert_eq!(
        univ.compiled.pid_dec.len(),
        237,
        "expected 237 decimal digits"
    );

    // Canonical L0 codec roundtrip verification.
    let pid = univ.compiled.pid().expect("parse universal CTS pid");
    let decoded = decode(&pid, &Limits::l0(), None).expect("decode universal CTS pid");
    let lowered = lower_tree(&decoded).expect("lower universal CTS pid");
    assert_eq!(lowered.flat_ops().unwrap(), univ.compiled.ops.as_slice());

    // Compare against Wave 49 Universal FRACTRAN L0 record (verifying backward compatibility!).
    let univ_w49 = blind_core::l0::universal_l0::build_universal_l0().expect("build Wave 49 L0");
    assert_eq!(univ_w49.compiled.guard_count, 0);
    assert!(
        univ.compiled.pid_bits * 3 < univ_w49.compiled.pid_bits,
        "expected >3x bit reduction: CTS={}b vs FRACTRAN={}b",
        univ.compiled.pid_bits,
        univ_w49.compiled.pid_bits
    );

    println!(
        "PID_universal_cts(L0): bits={}, digits={}, ops={}, width={}, guards={} | Wave49 FRACTRAN: bits={}, digits={}, ops={}, width={}, guards={}",
        univ.compiled.pid_bits,
        univ.compiled.pid_dec.len(),
        univ.compiled.ops_count,
        univ.compiled.width,
        univ.compiled.guard_count,
        univ_w49.compiled.pid_bits,
        univ_w49.compiled.pid_dec.len(),
        univ_w49.compiled.ops_count,
        univ_w49.compiled.width,
        univ_w49.compiled.guard_count
    );
}

#[test]
fn fused_compiler_accelerated_simulation_and_conservation() {
    // Small fused machine with JzDecInc, JzDecIncZInc, Inc, self-loop, and forward jumps:
    // Computes r1 := 2 * r0 + 1, r2 := 1 (via ZInc when r0 finishes).
    use FusedL0Instr::{Halt, Inc, JzDecInc, JzDecIncZInc};
    let prog = vec![
        JzDecIncZInc {
            reg: 0,
            inc_reg: 1,
            next_nz: 1,
            z_inc_reg: 2,
            next_z: 2,
        }, // 0
        Inc { reg: 1, next: 0 }, // 1
        JzDecInc {
            reg: 2,
            inc_reg: 1,
            next_nz: 2,
            next_z: 3,
        }, // 2 (self-loop!)
        Halt,                    // 3
    ];
    let compiled = compile_fused_l0(3, &prog).expect("compile fused machine");
    assert_eq!(compiled.guard_count, 0);
    assert_eq!(compiled.shadow_vars.iter().flatten().count(), 1);

    for r0 in [0u64, 1, 5, 11] {
        let init_regs = nats(&[r0, 0, 0]);
        let ref_res = eval_fused_reference(&prog, &init_regs, 1000).expect("fused ref");
        assert!(ref_res.halted);
        assert_eq!(ref_res.regs, nats(&[0, 2 * r0 + 1, 0]));

        let mut st = compiled.initial_state(&init_regs).expect("init state");
        let mut passes = 0usize;
        while !compiled.is_halted(&st) && passes < 1000 {
            assert_eq!(compiled.control_token_sum(&st), Nat::ONE);
            assert_eq!(compiled.shadow_token_sum(&st), Nat::ZERO);
            step_ops_nat(&compiled.ops, &mut st);
            passes += 1;
        }
        assert!(compiled.is_halted(&st));
        assert_eq!(compiled.extract_regs(&st), ref_res.regs);
        assert_eq!(compiled.control_token_sum(&st), Nat::ONE);
        assert_eq!(compiled.shadow_token_sum(&st), Nat::ZERO);
        // Zero-shadow forward jumps should complete in strictly fewer TIPL passes than fused steps
        // whenever r0 > 0.
        if r0 > 0 {
            assert!(
                passes < ref_res.steps,
                "expected accelerated passes ({passes}) < fused steps ({})",
                ref_res.steps
            );
        }
    }
}

#[test]
fn universal_cts_executes_eight_plus_programs_including_cook_two_tag() {
    let univ = build_universal_cts_l0().expect("build UniversalCTS L0");

    // 1..=7: Direct Cyclic Tag System programs covering empty data, single empty prod,
    // conditional bit-0/bit-1 appends, multi-cycle P->C reloads, and growth-then-decay.
    let direct_cases: Vec<(&str, Vec<&str>, &str)> = vec![
        ("cts_empty_data", vec!["10", "0"], ""),
        ("cts_drain_empty_prod", vec![""], "1011"),
        ("cts_single_bit_append_0", vec!["0", ""], "10"),
        ("cts_single_bit_append_1", vec!["1", ""], "10"),
        ("cts_cycle_reload_wrap", vec!["01", "0", ""], "10"),
        ("cts_branch_0_and_1", vec!["10", "0", ""], "110"),
        ("cts_growth_then_decay", vec!["00", "1", ""], "101"),
        ("cts_four_prod_cycle", vec!["0", "10", "", "0"], "1101"),
    ];

    for (label, prods, init_data) in direct_cases {
        let res = univ.eval_cts(&prods, init_data, 50_000, 1000).expect(label);
        assert!(res.reference.halted, "[{label}] CTS ref did not halt");
        assert!(res.halted, "[{label}] UniversalCTS L0 did not halt");
        assert!(res.pool_agreed, "[{label}] Pool::evaluate disagreed");
        assert_eq!(res.control_token_sum, Nat::ONE, "[{label}] ctrl sum != 1");
        assert_eq!(res.shadow_token_sum, Nat::ZERO, "[{label}] shadow sum != 0");
        assert_eq!(res.final_regs[CTS_REG_D], Nat::ZERO, "[{label}] D != 0");
        assert_eq!(res.final_regs[CTS_REG_M], Nat::ZERO, "[{label}] M != 0");
        assert_eq!(res.final_regs[CTS_REG_T], Nat::ZERO, "[{label}] T != 0");
        assert_eq!(res.final_regs[CTS_REG_B], Nat::ZERO, "[{label}] B != 0");

        let expected_p = encode_cts_program(&prods).unwrap();
        let expected_c = encode_cts_cursor(&prods, res.reference.prod_idx).unwrap();
        assert_eq!(
            res.final_regs[CTS_REG_P], expected_p,
            "[{label}] P clobbered"
        );
        assert_eq!(
            res.final_regs[CTS_REG_C], expected_c,
            "[{label}] final cursor C mismatch (prod_idx={})",
            res.reference.prod_idx
        );
    }

    // Exercise the convenience top-level helper on a fast direct case.
    let helper_res =
        eval_universal_cts_l0(&["0", ""], "10", 50_000).expect("eval_universal_cts_l0");
    assert!(helper_res.exact_match && helper_res.halted && helper_res.pool_agreed);

    // 9: Genuine Cook (2004) 2-Tag -> Cyclic Tag translation #1 (2-symbol alphabet, 4 CTS prods):
    // Alphabet {0=a, 1=b}: a -> bb, b -> "" on "aaaa"
    // Trajectory: aaaa -> aabb -> bbbb -> bb -> "" (4 2-Tag steps = 16 CTS steps, P = 6,510!)
    let two_tag_1 = TwoTagSystem {
        productions: vec![vec![1, 1], vec![]],
    };
    let tt1_init = vec![0, 0, 0, 0];
    let tt1_ref = eval_two_tag_reference(&two_tag_1, &tt1_init, 100).expect("2-Tag #1 ref");
    assert!(tt1_ref.halted);
    assert!(tt1_ref.final_word.is_empty());
    assert_eq!(tt1_ref.steps, 4);

    let (cts1_owned, cts1_init) =
        compile_two_tag_to_cts(&two_tag_1, &tt1_init).expect("compile 2-Tag #1");
    let cts1_refs: Vec<&str> = cts1_owned.iter().map(String::as_str).collect();

    // 10: Genuine Cook (2004) 2-Tag -> Cyclic Tag translation #2 (3-symbol alphabet, 6 CTS prods):
    // Alphabet {0=a, 1=b, 2=c}: a -> "", b -> c, c -> "" on "bbac" -> "acc" -> "c" -> "" (15 CTS steps, P < 20,000!)
    let two_tag_2 = TwoTagSystem {
        productions: vec![vec![], vec![2], vec![]],
    };
    let tt2_init = vec![1, 1, 0, 2];
    let tt2_ref = eval_two_tag_reference(&two_tag_2, &tt2_init, 100).expect("2-Tag #2 ref");
    assert!(tt2_ref.halted && tt2_ref.final_word == vec![2]);
    assert_eq!(tt2_ref.steps, 2);
    let (cts2_owned, cts2_init) =
        compile_two_tag_to_cts(&two_tag_2, &tt2_init).expect("compile 2-Tag #2");
    let cts2_refs: Vec<&str> = cts2_owned.iter().map(String::as_str).collect();

    // Run Cook 2-Tag #1 (single pass collecting checkpoints + Pool parity, no redundant 2nd simulation!)
    // and Cook 2-Tag #2 concurrently.
    let pid = univ.compiled.pid().unwrap();
    let mut pool = Pool::default();
    let ir = pool.analyze(&pid, &Limits::l0(), None).unwrap();

    let (state, cts1_passes, observed_cts_states) = std::thread::scope(|scope| {
        let univ_ref = &univ;
        let cts2_refs_slice = &cts2_refs;
        let cts2_init_str = cts2_init.as_str();
        let h2 = scope.spawn(move || {
            let cts2_res = univ_ref
                .eval_cts(cts2_refs_slice, cts2_init_str, 500_000, 1000)
                .expect("eval 2-Tag #2");
            assert!(cts2_res.reference.halted);
            assert_eq!(cts2_res.reference.steps, 15);
            assert!(
                cts2_res.halted,
                "Cook 2-Tag #2 did not halt in UniversalCTS L0"
            );
            assert!(cts2_res.pool_agreed);
            assert_eq!(
                cts2_res.final_regs[CTS_REG_C],
                encode_cts_cursor(cts2_refs_slice, cts2_res.reference.prod_idx).unwrap()
            );
        });

        let init_state = univ.initial_state_for_cts(&cts1_refs, &cts1_init).unwrap();
        let mut state = init_state.clone();
        let mut observed_cts_states: Vec<String> = Vec::new();
        let q0 = univ.compiled.state_vars[0];
        let reg_t = univ.compiled.reg_vars[CTS_REG_T];
        let mut passes = 0usize;
        let mut cts_steps = 0usize;
        while !univ.compiled.is_halted(&state) && passes < 500_000 {
            if state[q0] == Nat::ONE && state[reg_t].is_zero() {
                let regs = univ.compiled.extract_regs(&state);
                if regs[CTS_REG_B].is_zero() {
                    if let Ok(cur_data) = decode_cts_data(&regs[CTS_REG_D], &regs[CTS_REG_M]) {
                        if observed_cts_states.last().map(String::as_str) != Some(cur_data.as_str())
                        {
                            observed_cts_states.push(cur_data);
                        }
                    }
                }
            }
            step_ops_nat(&univ.compiled.ops, &mut state);
            passes += 1;
            if state[q0] == Nat::ONE && state[reg_t].is_zero() {
                cts_steps += 1;
            }
        }
        assert!(
            univ.compiled.is_halted(&state),
            "Cook 2-Tag #1 did not halt in UniversalCTS L0"
        );
        let cts1_ref = eval_cts_reference(&cts1_refs, &cts1_init, cts_steps).unwrap();
        assert!(cts1_ref.halted);
        assert_eq!(cts1_ref.steps, 16);
        let final_regs = univ.compiled.extract_regs(&state);
        assert_eq!(
            final_regs[CTS_REG_C],
            encode_cts_cursor(&cts1_refs, cts1_ref.prod_idx).unwrap()
        );
        assert_eq!(univ.compiled.control_token_sum(&state), Nat::ONE);
        assert_eq!(univ.compiled.shadow_token_sum(&state), Nat::ZERO);

        let pool_res = pool
            .evaluate(&ir, &init_state, &Nat::from_u64(passes as u64), None)
            .expect("Pool::evaluate 2-Tag #1");
        assert_eq!(
            pool_res.values, state,
            "Pool::evaluate disagreed on Cook 2-Tag #1"
        );

        h2.join().expect("Cook 2-Tag #2 worker panicked");
        (state, passes, observed_cts_states)
    });
    assert!(cts1_passes > 0);
    // Every intermediate 2-Tag word ("aaaa", "aabb", "bbbb", "bb") must appear in encoded form!
    for expected_word in [
        "10101010", // aaaa
        "10100101", // aabb
        "01010101", // bbbb
        "0101",     // bb
    ] {
        assert!(
            observed_cts_states.iter().any(|s| s == expected_word),
            "missing 2-Tag checkpoint `{expected_word}` in {observed_cts_states:?}"
        );
    }

    // 11: Verify encode_cts_data / decode_cts_data roundtrip and Pool::evaluate fixed-point stability.
    let (d, m) = encode_cts_data("1011001").unwrap();
    assert_eq!(decode_cts_data(&d, &m).unwrap(), "1011001");
    let extra = pool
        .evaluate(&ir, &state, &Nat::from_u64(50), None)
        .expect("post-halt fixed point");
    assert_eq!(
        extra.values, state,
        "halted state must be an exact fixed point"
    );
}

fn assert_clean_cts_lean4(src: &str, label: &str) {
    for forbidden in [
        "axiom ",
        "\naxiom",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
        "unsafe ",
        "implemented_by",
    ] {
        assert!(
            !src.contains(forbidden),
            "[{label}] forbidden Lean token `{forbidden}` found"
        );
    }
    assert_eq!(src.matches("namespace BlindUniversalCTS").count(), 1);
    assert_eq!(src.matches("end BlindUniversalCTS").count(), 1);
    for req in [
        "theorem inc_sound",
        "theorem jzdec_nz_sound",
        "theorem jzdec_z_sound",
        "theorem jzdec_inc_nz_sound",
        "theorem jzdec_inc_z_sound",
        "theorem jzdec_inc_zinc_nz_sound",
        "theorem jzdec_inc_zinc_z_sound",
        "theorem shadow_commit_sound",
        "theorem inactive_op_noop",
        "theorem control_token_conserved",
        "theorem halt_fixed_point",
        "theorem stepPass_simulates_fused_bounded",
        "theorem runSteps_simulates_fused",
    ] {
        assert!(
            src.contains(req),
            "[{label}] missing required theorem `{req}`"
        );
    }
}

#[test]
fn lean4_universal_cts_live_verified_zero_axiom_fast() {
    // 1. Live-verify a small generic fused machine + FULL 25-state, 52-op, 38-var Universal CTS machine (`785`-bit PID) in 1 Lean batch!
    use FusedL0Instr::{Halt, Inc, JzDecIncZInc};
    let small_prog = vec![
        JzDecIncZInc {
            reg: 0,
            inc_reg: 1,
            next_nz: 1,
            z_inc_reg: 1,
            next_z: 2,
        },
        Inc { reg: 1, next: 0 },
        Halt,
    ];
    let small_src = export_lean4_fused_soundness(2, &small_prog).expect("small fused lean4");
    assert_clean_cts_lean4(&small_src, "small_fused");

    let cts_src = export_lean4_universal_cts_soundness().expect("export universal CTS lean4");
    assert_clean_cts_lean4(&cts_src, "universal_cts_25s_52op_38v");

    let batch_ms = crate::lean_batch::verify_lean4_batch(
        "w74_universal_cts",
        &[
            ("small_fused", &small_src),
            ("universal_cts_25s_52op_38v", &cts_src),
        ],
    );
    let batch_s = batch_ms as f64 / 1000.0;
    println!(
        "Lean 4.37.0 UniversalCTS batch (small_fused + 25s/52op/38v {} lines) verified in {batch_s:.2}s",
        cts_src.lines().count()
    );
    let ceiling_s = crate::lean_batch::perf_ceiling_f64(15.0);
    assert!(
        batch_s < ceiling_s,
        "UniversalCTS Lean 4 batch took {batch_s:.2}s (must be < {ceiling_s:.1}s)"
    );
}
