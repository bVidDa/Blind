//! Wave 49 Track A integration tests:
//! 1. General Minsky Register Machine -> Guardless `L0` lockstep compiler & conservation parity.
//! 2. Constructive Universal Guardless `L0` Machine (`PID_universal(L0)`) executing 6 distinct
//!    encoded FRACTRAN sub-programs (`x+3`, `2*x`, `x-y`, multi-fraction `x+y`, Collatz `divmod 2`,
//!    and 2-fraction `2*x+1`) inside `Pool::evaluate` on ONE SINGLE FIXED `PID`.
//! 3. Standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 soundness proofs live-verified
//!    by `lean` on PATH (`exit 0`).

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::universal_l0::{
    build_universal_l0, compile_minsky_to_l0, encode_subprogram, eval_fractran_reference,
    eval_minsky_reference, export_lean4_jzdec_soundness, fractran_add_const_3,
    fractran_add_two_stage, fractran_collatz_even_div2, fractran_double, fractran_double_plus_one,
    fractran_sub, minsky_add_machine, minsky_double_machine,
};
use blind_core::literal::step_ops_nat;
use blind_core::Pool;
use blind_ir::lower_tree;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

#[test]
fn compile_minsky_lockstep_parity_and_conservation() {
    let mut pool = Pool::default();

    for (label, (num_regs, prog), init_regs, expected_regs) in [
        ("add(5, 7)", minsky_add_machine(), [5u64, 7], [0u64, 12]),
        ("add(0, 9)", minsky_add_machine(), [0u64, 9], [0u64, 9]),
        (
            "double(6, 1)",
            minsky_double_machine(),
            [6u64, 1],
            [0u64, 13],
        ),
        (
            "double(0, 4)",
            minsky_double_machine(),
            [0u64, 4],
            [0u64, 4],
        ),
    ] {
        let compiled = compile_minsky_to_l0(num_regs, &prog).expect(label);
        assert_eq!(compiled.guard_count, 0, "[{label}] must be guardless");
        assert_eq!(compiled.ops.len(), compiled.ops_count);
        assert!(compiled.pid_bits > 0);

        // Verify canonical L0 codec roundtrip.
        let pid = compiled.pid().unwrap();
        let decoded = decode(&pid, &Limits::l0(), None).expect("decode L0 pid");
        let ir = lower_tree(&decoded).expect("lower decoded L0 tree");
        assert_eq!(ir.flat_ops().unwrap(), compiled.ops.as_slice());

        // Step-by-step exact 1-to-1 lockstep parity between Minsky reference and TIPL stepPass.
        let mut tipl_state = compiled.initial_state(&nats(&init_regs)).unwrap();
        let full_ref = eval_minsky_reference(&prog, &nats(&init_regs), 1000).unwrap();
        assert!(full_ref.halted, "[{label}] reference should halt");
        assert_eq!(
            full_ref.regs,
            nats(&expected_regs),
            "[{label}] reference output"
        );

        for step in 0..=full_ref.steps + 3 {
            let ref_at_t = eval_minsky_reference(&prog, &nats(&init_regs), step).unwrap();
            assert_eq!(
                compiled.extract_regs(&tipl_state),
                ref_at_t.regs,
                "[{label}] register mismatch at step {step}"
            );
            assert_eq!(
                compiled.control_token_sum(&tipl_state),
                Nat::ONE,
                "[{label}] control token sum must be 1 at step {step}"
            );
            assert_eq!(
                compiled.shadow_token_sum(&tipl_state),
                Nat::ZERO,
                "[{label}] shadow token sum must be 0 at step {step}"
            );
            assert_eq!(
                tipl_state[compiled.state_vars[ref_at_t.pc]],
                Nat::ONE,
                "[{label}] active PC token mismatch at step {step}"
            );
            assert_eq!(compiled.is_halted(&tipl_state), ref_at_t.halted);
            step_ops_nat(&compiled.ops, &mut tipl_state);
        }

        // Verify Pool::analyze + Pool::evaluate on canonical PID.
        let pool_ir = pool.analyze(&pid, &Limits::l0(), None).unwrap();
        let init_st = compiled.initial_state(&nats(&init_regs)).unwrap();
        let eval = pool
            .evaluate(&pool_ir, &init_st, &Nat::from_u64(10_000), None)
            .unwrap();
        assert!(
            compiled.is_halted(&eval.values),
            "[{label}] Pool::evaluate did not halt"
        );
        assert_eq!(
            compiled.extract_regs(&eval.values),
            nats(&expected_regs),
            "[{label}] Pool::evaluate output mismatch"
        );
    }
}

#[test]
fn universal_l0_executes_multiple_subprograms_on_single_fixed_pid() {
    let univ = build_universal_l0().expect("build universal L0");
    assert_eq!(
        univ.compiled.guard_count, 0,
        "PID_universal(L0) must have 0 guards"
    );
    assert!(univ.compiled.pid_bits > 0);
    assert_eq!(univ.compiled.ops.len(), univ.compiled.ops_count);

    // Decode & analyze ONE SINGLE FIXED PID_universal(L0) in Pool!
    let pid = univ.compiled.pid().unwrap();
    let decoded = decode(&pid, &Limits::l0(), None).expect("decode PID_universal(L0)");
    let lowered = lower_tree(&decoded).expect("lower PID_universal(L0)");
    assert_eq!(lowered.flat_ops().unwrap(), univ.compiled.ops.as_slice());

    let mut pool = Pool::default();
    let universal_ir = pool
        .analyze(&pid, &Limits::l0(), None)
        .expect("Pool::analyze(PID_universal(L0))");

    // 6 distinct real sub-programs (7 cases) executed on the SINGLE FIXED universal_ir,
    // scaled to compact exponents that exercise every FRACTRAN subprogram, state transition,
    // parity branch, and multi-fraction back-loop:
    let cases = [
        // Program 1: x -> x + 3  (N = 2^2 * 3 = 12 -> 2^5 = 32)
        ("add_const_3(x=2)", fractran_add_const_3(), 4u64 * 3, 32u64),
        // Program 2: x -> 2 * x  (N = 3^2 = 9 -> 2^4 = 16)
        ("double(x=2)", fractran_double(), 9, 16),
        // Program 3: subtraction x - y  (N = 2^2 * 3^1 = 12 -> 2^1 = 2)
        ("sub(2, 1)", fractran_sub(), 4 * 3, 2),
        // Program 4: multi-fraction back-looping addition x + y  (N = 5^1 * 2^1 = 10 -> 3^2 = 9)
        ("add_two_stage(1, 1)", fractran_add_two_stage(), 5 * 2, 9),
        // Program 5a: Collatz even step divmod 2  (N = 2^2 = 4 -> 3^1 = 3)
        ("collatz_div2(x=2)", fractran_collatz_even_div2(), 4, 3),
        // Program 5b: Collatz odd parity divmod 2  (N = 2^3 = 8 -> 3^1 * 2^1 = 6)
        ("collatz_div2(x=3)", fractran_collatz_even_div2(), 8, 6),
        // Program 6: 2-fraction 2*x + 1  (N = 3^1 * 5 = 15 -> 2^3 = 8)
        ("double_plus_one(x=1)", fractran_double_plus_one(), 3 * 5, 8),
    ];

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(cases.len());
        for (label, fracs, init_n_u64, expected_n_u64) in cases {
            let univ_ref = &univ;
            let ir_ref = &universal_ir;
            handles.push(scope.spawn(move || {
                let init_n = Nat::from_u64(init_n_u64);
                let expected_n = Nat::from_u64(expected_n_u64);
                let encoded_p = encode_subprogram(&fracs).expect(label);

                // 1. Literal FRACTRAN reference.
                let (f_out, _f_steps, f_halted) =
                    eval_fractran_reference(&fracs, &init_n, 1000).expect(label);
                assert!(f_halted, "[{label}] FRACTRAN reference did not halt");
                assert_eq!(f_out, expected_n, "[{label}] FRACTRAN reference mismatch");

                // 2. Literal Minsky reference.
                let mut init_regs = vec![Nat::ZERO; univ_ref.num_regs];
                init_regs[univ_ref.state_reg] = init_n.clone();
                init_regs[univ_ref.program_reg] = encoded_p.clone();
                let m_res =
                    eval_minsky_reference(&univ_ref.program, &init_regs, 2_000_000).expect(label);
                assert!(m_res.halted, "[{label}] Minsky reference did not halt");
                assert_eq!(
                    m_res.regs[univ_ref.state_reg], expected_n,
                    "[{label}] Minsky output mismatch"
                );
                assert_eq!(
                    m_res.regs[univ_ref.program_reg], encoded_p,
                    "[{label}] Minsky clobbered P"
                );

                // 3. Pool::evaluate on the SINGLE FIXED PID_universal(L0)!
                let tipl_init = univ_ref
                    .initial_state_for_program(&encoded_p, &init_n)
                    .expect(label);
                let max_passes = Nat::from_u64((m_res.steps as u64) + 100);
                let mut local_pool = Pool::default();
                let eval = local_pool
                    .evaluate(ir_ref, &tipl_init, &max_passes, None)
                    .expect(label);
                assert!(
                    univ_ref.compiled.is_halted(&eval.values),
                    "[{label}] Pool::evaluate on PID_universal(L0) did not halt"
                );
                assert_eq!(
                    univ_ref.extract_output_n(&eval.values),
                    expected_n,
                    "[{label}] Pool::evaluate output mismatch"
                );
                assert_eq!(
                    eval.values[univ_ref.compiled.reg_vars[univ_ref.program_reg]], encoded_p,
                    "[{label}] Pool::evaluate clobbered program register P"
                );
                assert_eq!(univ_ref.compiled.control_token_sum(&eval.values), Nat::ONE);
                assert_eq!(univ_ref.compiled.shadow_token_sum(&eval.values), Nat::ZERO);

                // Cross-check direct literal `step_ops_nat` parity on compact single-fraction cases.
                if fracs.len() == 1 && init_n_u64 <= 16 {
                    let mut lit_st = tipl_init;
                    for _ in 0..=m_res.steps {
                        if univ_ref.compiled.is_halted(&lit_st) {
                            break;
                        }
                        step_ops_nat(&univ_ref.compiled.ops, &mut lit_st);
                    }
                    assert_eq!(
                        eval.values, lit_st,
                        "[{label}] Pool::evaluate vs literal.rs parity mismatch"
                    );
                }
            }));
        }
        for h in handles {
            h.join().expect("universal L0 worker panicked");
        }
    });

    println!(
        "PID_universal(L0): bits={}, ops={}, width={}, minsky_states={}, minsky_regs={}, guards={}",
        univ.compiled.pid_bits,
        univ.compiled.ops_count,
        univ.compiled.width,
        univ.program.len(),
        univ.num_regs,
        univ.compiled.guard_count
    );
}

fn assert_clean_universal_lean4(src: &str, label: &str) {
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
    assert_eq!(src.matches("namespace BlindUniversal").count(), 1);
    assert_eq!(src.matches("end BlindUniversal").count(), 1);
    for req in [
        "theorem inc_gadget_sound",
        "theorem jzdec_zero_sound",
        "theorem jzdec_succ_sound",
        "theorem jzdec_inactive_sound",
        "theorem control_token_conserved",
        "theorem stepPass_simulates_minsky",
        "theorem runSteps_simulates_minsky",
    ] {
        assert!(
            src.contains(req),
            "[{label}] missing required theorem `{req}`"
        );
    }
}

#[test]
fn lean4_jzdec_soundness_live_verified_zero_axiom_zero_sorry() {
    let mut batch: Vec<(&str, String)> = Vec::new();
    for (label, (num_regs, prog)) in [
        ("minsky_add", minsky_add_machine()),
        ("minsky_double", minsky_double_machine()),
    ] {
        let lean_src = export_lean4_jzdec_soundness(num_regs, &prog).expect(label);
        assert_clean_universal_lean4(&lean_src, label);
        batch.push((label, lean_src));
    }
    let refs: Vec<(&str, &str)> = batch.iter().map(|(l, s)| (*l, s.as_str())).collect();
    crate::lean_batch::verify_lean4_batch("w49_universal_minsky", &refs);
}
