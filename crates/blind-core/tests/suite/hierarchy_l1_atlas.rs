//! Wave 4 (`v2.6.0`) tests: `reduce_l1_to_l0` v2 (`IdempotentGuardRelay` + mixed L1 + Lean 4.36.0)
//! and Native `L1` `PhaseAtlas` (`build_l1_phase_atlas`).

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::hierarchy::{
    build_l1_phase_atlas, emit_lean4_l1_reduce, reduce_l1_to_l0, L1ReduceRegime, L1Reduction,
};
use blind_core::l0::{PhaseAtlas, PhaseKind, Rat};
use blind_core::literal::{step_ops_nat, step_region_literal};
use blind_core::types::StopResult;
use blind_core::Pool;
use blind_ir::{lower_tree, RegionIr};

fn find_lean_exe() -> Option<std::path::PathBuf> {
    if let Ok(out) = std::process::Command::new("lean").arg("--version").output() {
        if out.status.success() {
            return Some(std::path::PathBuf::from("lean"));
        }
    }
    let home = std::env::var_os("USERPROFILE").or_else(|| std::env::var_os("HOME"))?;
    let cand = std::path::PathBuf::from(home)
        .join(".elan")
        .join("bin")
        .join(if cfg!(windows) { "lean.exe" } else { "lean" });
    cand.is_file().then_some(cand)
}

fn audit_zero_axiom(src: &str, expected_thm: &str, label: &str) {
    assert!(!src.trim().is_empty(), "[{label}] empty Lean 4 output");
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        for bad in [
            "axiom ",
            "sorry",
            "admit",
            "import Mathlib",
            "native_decide",
            "unsafe ",
            "implemented_by",
        ] {
            assert!(
                !code.contains(bad),
                "[{label}] forbidden Lean 4 token `{bad}` on line {}:\n{src}",
                lineno + 1
            );
        }
    }
    assert!(
        src.contains(expected_thm),
        "[{label}] missing expected theorem `{expected_thm}`:\n{src}"
    );
}

fn verify_live_lean4(src: &str, label: &str) {
    let lean = find_lean_exe().expect("live Lean 4.36.0 (`lean.exe`) must be available");
    let tmp = std::env::temp_dir().join(format!(
        "blind_w4_l1_reduce_{label}_{}.lean",
        std::process::id()
    ));
    std::fs::write(&tmp, src).expect("write temp lean file");
    let out = std::process::Command::new(&lean)
        .arg(&tmp)
        .output()
        .expect("run lean");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "[{label}] live Lean 4.36.0 rejected proof!\nstdout:\n{}\nstderr:\n{}\n--- SOURCE ---\n{src}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn verify_exact_one_pass_grid(region: &RegionIr, red: &L1Reduction, grid: &[u64], label: &str) {
    assert!(red.is_exact_one_pass());
    let w = region.width;
    let total = grid.len().pow(w as u32);
    let r_var = red.relay_var();
    for idx in 0..total {
        let mut n = idx;
        let mut init = Vec::with_capacity(w);
        for _ in 0..w {
            init.push(Nat::from_u64(grid[n % grid.len()]));
            n /= grid.len();
        }
        let mut l1_st = init.clone();
        step_region_literal(region, &mut l1_st, &BitBudget::default())
            .expect("step_region_literal");
        let mut flat_st = red.map_initial(&init).expect("map_initial");
        if let Some(rv) = r_var {
            assert_eq!(flat_st[rv], Nat::ZERO, "[{label}] relay r must start at 0");
        }
        step_ops_nat(&red.flat_ops, &mut flat_st);
        if let Some(rv) = r_var {
            assert_eq!(
                flat_st[rv],
                Nat::ZERO,
                "[{label}] relay r must end at 0 on init={init:?}"
            );
        }
        let proj = red.project_state(&flat_st).expect("project_state");
        assert_eq!(
            proj, l1_st,
            "[{label}] 1-pass mismatch on init={init:?} regime={:?}",
            red.regime
        );
    }
}

#[test]
fn l1_reduce_v2_guard_relay_and_canonical_1_to_10000() {
    let lim = Limits::default();

    // 1. Flagship IdempotentGuardRelay PIDs (107-110, 129, 130 + mixed pre-op 4291, 4313, 8185):
    for pid in [107u64, 108, 109, 110, 129, 130, 4291, 4313, 8185] {
        let nodes = decode(&Nat::from_u64(pid), &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        let red = reduce_l1_to_l0(&ir)
            .unwrap_or_else(|| panic!("PID {pid} must reduce via IdempotentGuardRelay"));
        assert_eq!(
            red.regime,
            L1ReduceRegime::IdempotentGuardRelay,
            "PID {pid} expected IdempotentGuardRelay"
        );
        assert_eq!(red.extra_vars, 1);
        assert!(red.is_exact_one_pass());
        assert!(red.relay_var().is_some());
        let grid: &[u64] = if ir.width <= 4 {
            &[0, 1, 2, 5]
        } else if ir.width <= 5 {
            &[0, 1, 3]
        } else {
            &[0, 1, 2]
        };
        verify_exact_one_pass_grid(&ir, &red, grid, &format!("pid_{pid}"));

        let lean = emit_lean4_l1_reduce(&ir, &red)
            .unwrap_or_else(|| panic!("PID {pid} must emit Lean 4 proof"));
        audit_zero_axiom(&lean, "theorem l1_reduce_equiv", &format!("pid_{pid}"));
        verify_live_lean4(&lean, &format!("pid_{pid}"));
    }

    // 2. Full Canonical 1..=10,000 depth-1 coverage & soundness check:
    let (mut total, mut dead, mut pre_g, mut relay, mut stut, mut none) = (0, 0, 0, 0, 0, 0);
    for pid in 1u64..=10_000 {
        let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        if !ir.has_calls || ir.depth != 1 {
            continue;
        }
        total += 1;
        match reduce_l1_to_l0(&ir) {
            Some(red) => match red.regime {
                L1ReduceRegime::DeadCallElim => dead += 1,
                L1ReduceRegime::IdempotentPreGuard => pre_g += 1,
                L1ReduceRegime::IdempotentGuardRelay => {
                    relay += 1;
                    if ir.width <= 5 && relay <= 80 {
                        verify_exact_one_pass_grid(&ir, &red, &[0, 1, 2], &format!("relay_{pid}"));
                    }
                }
                L1ReduceRegime::StutteringFlatten => stut += 1,
            },
            None => none += 1,
        }
    }
    let reduced = dead + pre_g + relay + stut;
    let exact1 = dead + pre_g + relay;
    eprintln!(
        "[L1 reduce v2] total={total} reduced={reduced} ({:.2}%) exact1={exact1} ({:.2}%) [dead={dead}, pre_guard={pre_g}, guard_relay={relay}, stutter={stut}, none={none}]",
        reduced as f64 * 100.0 / total as f64,
        exact1 as f64 * 100.0 / total as f64,
    );
    assert_eq!(total, 2872);
    assert!(
        reduced >= 2225,
        "expected >= 2225 / 2872 (>= 77.5%), got {reduced}"
    );
}

fn sum_atlas_densities(atlas: &PhaseAtlas) -> Rat {
    let to_rat = |(n, d): &(Nat, Nat)| Rat::from_parts(SignedInt::from_nat(n), d.clone());
    to_rat(&atlas.halt_density)
        .add(&to_rat(&atlas.cycle_density))
        .add(&to_rat(&atlas.div_density))
        .add(&to_rat(&atlas.never_density))
        .add(&to_rat(&atlas.open_density))
}

fn verify_atlas_probes_with_pool(
    pool: &mut Pool,
    ir: &RegionIr,
    atlas: &PhaseAtlas,
    sv: usize,
    pid: u64,
    probes: &[[u64; 12]],
) -> usize {
    let mut checked = 0usize;
    let horizon = Nat::from_u64(32);
    for p in probes {
        let init: Vec<Nat> = p[..ir.width].iter().copied().map(Nat::from_u64).collect();
        let lk = atlas.classify_state(&init);
        if lk.phase == PhaseKind::Open {
            continue;
        }
        checked += 1;
        let eval = pool
            .evaluate(ir, &init, &horizon, Some(sv))
            .unwrap_or_else(|e| {
                panic!(
                    "PID {pid} sv={sv} init={:?} eval error: {e:?}",
                    &p[..ir.width]
                )
            });
        match lk.phase {
            PhaseKind::Halts { exact_bound } => {
                let StopResult::Found(t_halt) = eval.first_zero else {
                    panic!(
                        "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said {:?}, Pool::evaluate returned {:?}!",
                        &p[..ir.width],
                        lk,
                        eval.first_zero
                    );
                };
                if let Some(b) = exact_bound {
                    assert!(
                        t_halt <= Nat::from_u64(b),
                        "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas bound={b}, halted at {t_halt}!",
                        &p[..ir.width]
                    );
                }
            }
            PhaseKind::Periodic { period } => {
                assert!(
                    !matches!(eval.first_zero, StopResult::Found(_)),
                    "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said Periodic({period}), Pool::evaluate halted at {:?}!",
                    &p[..ir.width],
                    eval.first_zero
                );
                let s_a = pool
                    .evaluate(ir, &init, &Nat::from_u64(20), None)
                    .expect("eval 20")
                    .values;
                let s_b = pool
                    .evaluate(ir, &init, &Nat::from_u64(20 + period), None)
                    .expect("eval 20+p")
                    .values;
                assert_eq!(
                    s_a,
                    s_b,
                    "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said Periodic({period}), state(20) != state(20+{period})!",
                    &p[..ir.width]
                );
            }
            PhaseKind::Diverges { .. } | PhaseKind::NeverHalt => {
                assert!(
                    !matches!(eval.first_zero, StopResult::Found(_)),
                    "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said {:?}, Pool::evaluate halted at {:?}!",
                    &p[..ir.width],
                    lk,
                    eval.first_zero
                );
            }
            PhaseKind::Open => unreachable!(),
        }
    }
    checked
}

#[test]
fn l1_phase_atlas_500_sample_and_full_10000_soundness() {
    let lim = Limits::default();
    let budget = BitBudget::default();
    let mut pool = Pool::default();

    let probes: &[[u64; 12]] = &[
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        [5, 2, 7, 3, 1, 4, 6, 2, 3, 5, 1, 2],
        [3, 3, 2, 5, 4, 1, 2, 3, 1, 4, 2, 1],
        [2, 5, 1, 0, 3, 2, 4, 1, 0, 2, 5, 1],
        [0, 3, 2, 4, 1, 2, 5, 1, 3, 2, 1, 4],
        [4, 0, 2, 3, 5, 1, 2, 3, 1, 4, 2, 3],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        [6, 4, 2, 1, 3, 5, 2, 4, 1, 3, 2, 5],
    ];

    let mut l1_pids: Vec<u64> = Vec::with_capacity(2872);
    for pid in 1u64..=10_000 {
        let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        if ir.has_calls && ir.depth == 1 {
            l1_pids.push(pid);
        }
    }
    assert_eq!(l1_pids.len(), 2872);

    // 1. Stratified 500-PID depth-1 sample across all stop_vars (Wave 71 benchmark) + Pool::evaluate probes:
    let (mut s500_cases, mut s500_built, mut s500_closed, mut s500_probes_ok) = (0, 0, 0, 0);
    let mut s500_sv0_closed = 0usize;
    for idx in 0..500 {
        let pid = l1_pids[idx * l1_pids.len() / 500];
        let nodes = decode(&Nat::from_u64(pid), &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        for sv in 0..ir.width {
            s500_cases += 1;
            let Some(atlas) = build_l1_phase_atlas(&ir, sv, &budget) else {
                continue;
            };
            s500_built += 1;
            assert_eq!(
                sum_atlas_densities(&atlas),
                Rat::one(),
                "PID {pid} sv={sv} densities must sum to 1/1!"
            );
            if atlas.open_density.0.is_zero() {
                s500_closed += 1;
                if sv == 0 {
                    s500_sv0_closed += 1;
                }
            }
            s500_probes_ok +=
                verify_atlas_probes_with_pool(&mut pool, &ir, &atlas, sv, pid, probes);
        }
    }
    eprintln!(
        "[L1 PhaseAtlas 500-sample] cases={s500_cases} built={s500_built} closed={s500_closed}/{s500_cases} ({:.2}%) sv0_closed={s500_sv0_closed}/500 ({:.2}%) pool_probes_verified={s500_probes_ok}",
        s500_closed as f64 * 100.0 / s500_cases as f64,
        s500_sv0_closed as f64 * 100.0 / 500.0,
    );
    assert!(
        s500_closed * 10 >= s500_cases * 9,
        "expected >= 90% fully closed on 500-PID L1 sample, got {s500_closed}/{s500_cases}"
    );
    assert!(
        s500_probes_ok >= 15_000,
        "expected >= 15,000 verified Pool::evaluate probes"
    );

    // 2. Flagship PIDs across all stop_vars (Route 1a, Route 1b IdempotentGuardRelay, Route 2, mixed L1):
    for pid in [
        19u64, 20, 21, 41, 107, 108, 109, 110, 129, 130, 526, 550, 591, 593, 770, 903, 1560, 4291,
        4313, 8185,
    ] {
        let nodes = decode(&Nat::from_u64(pid), &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        for sv in 0..ir.width {
            let atlas = build_l1_phase_atlas(&ir, sv, &budget)
                .unwrap_or_else(|| panic!("PID {pid} sv={sv} must build L1 PhaseAtlas"));
            assert_eq!(sum_atlas_densities(&atlas), Rat::one());
            verify_atlas_probes_with_pool(&mut pool, &ir, &atlas, sv, pid, probes);
        }
    }
    // Check PID 770 sv=0 specifically certifies `x[0] > x[1]` as Periodic(1) and leaves `x[0] <= x[1]` Open:
    let ir770 = lower_tree(&decode(&Nat::from_u64(770), &lim, None).unwrap()).unwrap();
    let a770 = build_l1_phase_atlas(&ir770, 0, &budget).unwrap();
    assert_eq!(a770.cycle_density, (Nat::ONE, Nat::from_u64(2)));
    assert_eq!(a770.open_density, (Nat::ONE, Nat::from_u64(2)));
    assert_eq!(
        a770.classify_state(&[
            Nat::from_u64(5),
            Nat::from_u64(2),
            Nat::ZERO,
            Nat::ONE,
            Nat::ONE
        ])
        .phase,
        PhaseKind::Periodic { period: 1 }
    );
    assert_eq!(
        a770.classify_state(&[Nat::ONE, Nat::from_u64(2), Nat::ZERO, Nat::ONE, Nat::ONE])
            .phase,
        PhaseKind::Open
    );

    // 3. Full 2,872 L1 PIDs across Canonical 1..=10,000 (all stop_vars):
    let (mut all_cases, mut all_closed, mut all_sv0_closed) = (0usize, 0usize, 0usize);
    for &pid in &l1_pids {
        let nodes = decode(&Nat::from_u64(pid), &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        for sv in 0..ir.width {
            all_cases += 1;
            if let Some(atlas) = build_l1_phase_atlas(&ir, sv, &budget) {
                assert_eq!(sum_atlas_densities(&atlas), Rat::one());
                if atlas.open_density.0.is_zero() {
                    all_closed += 1;
                    if sv == 0 {
                        all_sv0_closed += 1;
                    }
                }
            }
        }
    }
    eprintln!(
        "[L1 PhaseAtlas FULL 1..=10000] all_sv_closed={all_closed}/{all_cases} ({:.2}%) sv0_closed={all_sv0_closed}/2872 ({:.2}%)",
        all_closed as f64 * 100.0 / all_cases as f64,
        all_sv0_closed as f64 * 100.0 / 2872.0,
    );
    assert!(
        all_closed * 10 >= all_cases * 9,
        "expected >= 90% closed across all (pid, sv) in Canonical 1..10,000, got {all_closed}/{all_cases}"
    );
}
