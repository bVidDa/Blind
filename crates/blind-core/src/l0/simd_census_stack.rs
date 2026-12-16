//! Zero-redecode stack-to-`CompactOp` bridge for `simd_census` `GeneralL0` fallthroughs.
//!
//! Converts already-pruned `[StackOp]` slices directly into stack `SmallVec<[CompactOp; 32]>`
//! without allocating `Nat`, re-decoding `pid-tree-v1`, running `lower_tree`, or re-running
//! `classify_l0_topology` / `prune_dead_at_cut`.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp};
use smallvec::SmallVec;

use crate::census::{classify_region_engine, EngineClass};
use crate::l0::fast_census::{
    classify_decoded_l0_stack_or_pruned, try_classify_l0_u64_fast, StackClassifyOutcome, StackOp,
    MAX_STACK_OPS,
};
use crate::l0::relay_fusion::classify_pid_l0_monotonicity;
use crate::l0::simd_census::{class_slot, is_frontier_class};

#[inline]
pub(super) fn stack_op_to_compact(op: StackOp) -> CompactOp {
    let mut sources = [0u32; 2];
    if op.nsrc >= 1 {
        sources[0] = u32::from(op.s0);
    }
    if op.nsrc >= 2 {
        sources[1] = u32::from(op.s1);
    }
    let (mut guards, mut gm, mut gi) = ([0u32; 2], op.guard_mask, 0usize);
    while gm != 0 && gi < 2 {
        guards[gi] = gm.trailing_zeros();
        gm &= gm - 1;
        gi += 1;
    }
    let (mut targets, mut dm, mut di) = ([0u32; 2], op.dst_mask, 0usize);
    while dm != 0 && di < 2 {
        targets[di] = dm.trailing_zeros();
        dm &= dm - 1;
        di += 1;
    }
    CompactOp {
        sources,
        guards,
        targets,
        nsrc: op.nsrc,
        nguard: op.nguard,
        ntarget: op.ndst,
    }
}

/// Exact classification of already-decoded stack ops (`width <= 64`, `ops.len() <= 32`)
/// without re-decoding on `GeneralL0` fallthrough.
#[inline]
pub(super) fn classify_decoded_l0_stack_exact(
    ops: &[StackOp],
    width: usize,
    has_deltas: bool,
    has_guards: bool,
) -> EngineClass {
    match classify_decoded_l0_stack_or_pruned(ops, width, has_deltas, has_guards) {
        StackClassifyOutcome::Classified(cls) => cls,
        StackClassifyOutcome::GeneralL0 {
            pruned,
            plen,
            had_dead,
        } => {
            let mut compact: SmallVec<[CompactOp; MAX_STACK_OPS]> = SmallVec::with_capacity(plen);
            for &op in &pruned[..plen] {
                compact.push(stack_op_to_compact(op));
            }
            EngineClass::classify_general_l0_from_pruned(&compact, width, had_dead)
        }
    }
}

/// Exact fallback classification for rare PIDs exceeding stack bounds (`ops > 32` or `width > 64`)
/// or unaligned scalar head/tail slices.
pub(super) fn classify_slow_exact(pid: u64) -> EngineClass {
    let lim = Limits::l0();
    let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
        return EngineClass::GeneralL0;
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return EngineClass::GeneralL0;
    };
    classify_region_engine(&ir)
}

/// Inclusive scalar sweep over `[start, end_incl]` handling `pid == u64::MAX` without overflow.
pub(super) fn sweep_scalar_slice_incl(
    start: u64,
    end_incl: u64,
    collect_frontier: bool,
) -> ([u64; 16], u64, Vec<(u64, EngineClass)>) {
    let (mut counts, mut mono_count, mut frontier) = ([0u64; 16], 0u64, Vec::new());
    if start > end_incl {
        return (counts, mono_count, frontier);
    }
    for pid in start..=end_incl {
        if classify_pid_l0_monotonicity(pid).is_monotone() {
            mono_count += 1;
        }
        let cls =
            try_classify_l0_u64_fast(pid, None, None).unwrap_or_else(|| classify_slow_exact(pid));
        counts[class_slot(cls)] += 1;
        if collect_frontier && is_frontier_class(cls) {
            frontier.push((pid, cls));
        }
    }
    (counts, mono_count, frontier)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l0::pass_polyhedron::{
        try_prove_never_pass_linear, verify_pass_linear_cert, PassLinearInvariantCert,
    };
    use crate::l0::simd_census::run_l0_simd_census;
    use std::collections::BTreeMap;

    #[test]
    fn clipped_tail_reports_only_classified_pids() {
        for available in [1, 2, 18, 19, 5001] {
            let start = u64::MAX - (available - 1);
            let clipped = run_l0_simd_census(start, u64::MAX, Some(2), true);
            let exact = run_l0_simd_census(start, available, Some(1), true);
            assert_eq!(clipped.count, available);
            assert_eq!(clipped.class_counts, exact.class_counts);
            assert_eq!(clipped.frontier_pids, exact.frontier_pids);
            assert_eq!(clipped.monotone_count + clipped.zero_test_count, available);
            assert_eq!(
                clipped.class_counts.iter().map(|c| c.1).sum::<u64>(),
                available
            );
        }
        assert_eq!(run_l0_simd_census(u64::MAX, 0, None, false).count, 0);
    }

    fn assert_exact_parity(start: u64, count: u64, label: &str) {
        let simd = run_l0_simd_census(start, count, Some(1), true);
        let (mut scalar_counts, mut scalar_frontier) = (BTreeMap::new(), Vec::new());
        for offset in 0..count {
            let pid = start + offset;
            let cls = classify_slow_exact(pid);
            *scalar_counts.entry(cls.label()).or_insert(0u64) += 1;
            if is_frontier_class(cls) {
                scalar_frontier.push(pid);
            }
        }
        let simd_map: BTreeMap<String, u64> = simd.class_counts.into_iter().collect();
        assert_eq!(simd_map, scalar_counts, "[{label}] class_counts mismatch");
        let mut simd_f = simd.frontier_pids;
        simd_f.sort_unstable();
        scalar_frontier.sort_unstable();
        assert_eq!(simd_f, scalar_frontier, "[{label}] frontier_pids mismatch");
    }

    #[test]
    fn simd_census_exact_parity_low_32b_and_64b_tails() {
        assert_exact_parity(1, 50_000, "1..50k");
        assert_exact_parity(u32::MAX as u64 - 49_999, 50_000, "32b-tail 50k");
        assert_exact_parity(u64::MAX - 49_999, 50_000, "64b-tail 50k");
    }

    #[test]
    fn four_64b_tail_cryptids_and_odd_step_halting_controls() {
        for &pid in &[
            18446744073709306239u64,
            18446744073709309407,
            18446744073709312647,
            18446744073709319199,
        ] {
            let pid_nat = Nat::from_u64(pid);
            let ir = lower_tree(&decode(&pid_nat, &Limits::l0(), None).unwrap()).unwrap();
            let ops = ir.flat_ops().unwrap();
            let mut init = vec![Nat::from_u64(2); ir.width];
            init[0] = Nat::from_u64(3);
            let cert =
                crate::proof_cert::prove_never_certificate(ops, ir.width, &init, 0, Some(&pid_nat))
                    .unwrap_or_else(|| panic!("failed to prove {pid}"));
            crate::proof_cert::verify_proof_certificate(ops, ir.width, &init, &cert).unwrap();
            let lean = crate::lean4_export::export_lean4_theorem(ops, ir.width, &init, &cert);
            assert!(!lean.contains("sorry") && !lean.contains("native_decide"));
            if let Ok(dir) = std::env::var("BLIND_DUMP_LEAN_DIR") {
                let _ = std::fs::create_dir_all(&dir);
                let _ = std::fs::write(
                    format!("{dir}/pid_{pid}.lean"),
                    format!("{lean}\n#print axioms BlindCert.never_zero\n"),
                );
            }
        }
        // Adversarial period-2 halting control: halts on ODD step t = 3 (even steps t=0,2 stay >0).
        let mk = |s: &[u32], g: &[u32], t: &[u32]| CompactOp::from_slices(s, g, t);
        let nats = |xs: &[u64]| xs.iter().copied().map(Nat::from_u64).collect::<Vec<_>>();
        let odd3_ops = vec![
            mk(&[0, 1], &[], &[2]),
            mk(&[0, 4], &[], &[5]),
            mk(&[3], &[], &[0, 1]),
            mk(&[2], &[], &[3]),
            mk(&[5], &[], &[4]),
        ];
        let odd3_init = nats(&[5, 2, 0, 0, 1, 0]);
        let mut st = odd3_init.clone();
        let hit = (1..=10).find(|_| {
            crate::literal::step_ops_nat(&odd3_ops, &mut st);
            st[0].is_zero()
        });
        assert_eq!(hit, Some(3));
        assert!(try_prove_never_pass_linear(&odd3_ops, 6, &odd3_init, 0).is_none());

        // Adversarial forgery check on PassLinearInvariantCert step_period=2 missing mid_safety.
        let p2_ops = vec![
            mk(&[0, 2], &[], &[1, 4]),
            mk(&[1, 3], &[], &[0, 2]),
            mk(&[4], &[], &[1, 3]),
        ];
        let p2_init = nats(&[2, 2, 1, 0, 0]);
        let mut cert: PassLinearInvariantCert =
            try_prove_never_pass_linear(&p2_ops, 5, &p2_init, 0).unwrap();
        verify_pass_linear_cert(&p2_ops, 5, &p2_init, 0, &cert).unwrap();
        cert.step_period = 2;
        assert!(verify_pass_linear_cert(&p2_ops, 5, &p2_init, 0, &cert).is_err());

        // Genuine step_period=2 certificate & Lean 4 export check (convex hull hits x0==x1 halt).
        let alt_ops = vec![
            mk(&[0, 1], &[], &[2]),
            mk(&[0], &[], &[3]),
            mk(&[1], &[], &[0, 4]),
            mk(&[4], &[], &[0, 0]),
            mk(&[3], &[], &[0, 4]),
            mk(&[4], &[], &[1, 1]),
            mk(&[2], &[], &[1]),
        ];
        let alt_init = nats(&[3, 1, 0, 0, 0]);
        let ac = try_prove_never_pass_linear(&alt_ops, 5, &alt_init, 0).unwrap();
        assert_eq!(ac.step_period, 2);
        verify_pass_linear_cert(&alt_ops, 5, &alt_init, 0, &ac).unwrap();
        if let Ok(dir) = std::env::var("BLIND_DUMP_LEAN_DIR") {
            let pc = crate::proof_cert::ProofCertificate {
                pid: None,
                width: 5,
                stop_var: 0,
                initial: alt_init.iter().map(Nat::to_decimal_string).collect(),
                ops_count: alt_ops.len(),
                axiom: crate::proof_cert::ProofAxiom::PassLinearInvariant(ac),
            };
            let lean = crate::lean4_export::export_lean4_theorem(&alt_ops, 5, &alt_init, &pc);
            let _ = std::fs::write(
                format!("{dir}/step2_alt.lean"),
                format!("{lean}\n#print axioms BlindCert.never_zero\n"),
            );
        }
    }

    #[test]
    #[ignore]
    fn bench_64b_tail_1m_and_hunt() {
        let s200 = run_l0_simd_census(u64::MAX - 199_999, 200_000, None, true);
        let start = u64::MAX - 999_999;
        let s_mt = run_l0_simd_census(start, 1_000_000, None, true);
        let s_1t = run_l0_simd_census(start, 1_000_000, Some(1), true);
        let h = crate::l0::simd_census::hunt_frontier_batch(start, 1_000_000, &[], 2000, 0);
        println!(
            "200k MT: {:.1} ms ({:.3}M PID/s) | 1M MT: {:.1} ms ({:.3}M PID/s) | 1M 1T: {:.1} ms ({:.3}M PID/s) | unproven={}",
            s200.elapsed_ms,
            s200.pids_per_sec / 1e6,
            s_mt.elapsed_ms,
            s_mt.pids_per_sec / 1e6,
            s_1t.elapsed_ms,
            s_1t.pids_per_sec / 1e6,
            h.unproven_cryptids.len()
        );
        assert!(h.unproven_cryptids.len() <= 2);
    }
}
