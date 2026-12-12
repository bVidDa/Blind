//! Deterministic parallel execution engines for `GF(2)` XOR circuit synthesis & LNS.
//!
//! Uses `std::thread::scope` gated cleanly behind `#[cfg(not(target_arch = "wasm32"))]`
//! with an identical sequential fallback on `wasm32` (zero external crates, zero floats).
//!
//! Every parallel stage guarantees **bit-for-bit determinism** (`parallel = true` == `parallel = false`):
//! - Per-trial RNG seeds are fixed functions of `(seed, trial_idx)`.
//! - Work-stealing results are placed back into their exact index slot `0..n`.
//! - Candidate selection breaks ties deterministically by `(xor_count, max_depth, trial_idx)`.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicUsize, Ordering};

use super::gf2_depth::{eval_cone_ripup_probe, eval_mitm_cone, run_bp_from_prefix};
use super::gf2_opt::{compact_gf2_circuit, local_rewrite_gf2_circuit, transpose_gf2_circuit};
use super::gf2_wide::Gf2CircuitWide;
use super::gf2_xor::{finalize_gf2_circuit, SplitMix64};
use super::gf2_xzl::extract_unique_targets;
use super::Gf2Circuit;

/// Evaluates `f(0), ..., f(n - 1)` deterministically in parallel when enabled on native targets,
/// returning results in exact index order `0..n`.
pub(crate) fn par_eval_indexed<T, F>(n: usize, parallel: bool, f: F) -> Vec<T>
where
    T: Send,
    F: Fn(usize) -> T + Sync,
{
    if n == 0 {
        return Vec::new();
    }
    #[cfg(not(target_arch = "wasm32"))]
    if parallel && n > 1 {
        let nw = std::thread::available_parallelism()
            .map(|p| p.get())
            .unwrap_or(1)
            .min(n)
            .max(1);
        if nw > 1 {
            let cursor = AtomicUsize::new(0);
            let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
            let f_ref = &f;
            let cursor_ref = &cursor;
            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(nw);
                for _ in 0..nw {
                    handles.push(s.spawn(move || {
                        let mut local = Vec::new();
                        loop {
                            let idx = cursor_ref.fetch_add(1, Ordering::Relaxed);
                            if idx >= n {
                                break;
                            }
                            local.push((idx, f_ref(idx)));
                        }
                        local
                    }));
                }
                for h in handles {
                    for (idx, val) in h.join().expect("parallel worker panicked") {
                        slots[idx] = Some(val);
                    }
                }
            });
            return slots
                .into_iter()
                .map(|o| o.expect("all indexed slots populated"))
                .collect();
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = parallel;

    (0..n).map(f).collect()
}

/// Deterministic tie-breaker: prefers `(xor_count, max_depth, trial_idx)`.
#[inline]
pub(crate) fn is_better_circuit(cand: &Gf2Circuit, cur: &Gf2Circuit) -> bool {
    (cand.xor_count, cand.max_depth()) < (cur.xor_count, cur.max_depth())
}

/// Deterministic tie-breaker for wide `u128` circuits: prefers `(xor_count, max_depth, trial_idx)`.
#[inline]
pub(crate) fn is_better_wide(cand: &Gf2CircuitWide, cur: &Gf2CircuitWide) -> bool {
    (cand.xor_count, cand.max_depth()) < (cur.xor_count, cur.max_depth())
}

/// Deterministically selects the best circuit from an indexed sequence by `(xor_count, max_depth, idx)`.
pub(crate) fn accept_circuit(
    cand: Gf2Circuit,
    max_depth: Option<usize>,
    best_c: &mut Option<Gf2Circuit>,
    best_n: &mut usize,
) {
    if max_depth.is_some_and(|md| cand.max_depth() > md) {
        return;
    }
    let better = match best_c {
        None => cand.xor_count < *best_n,
        Some(cur) => is_better_circuit(&cand, cur),
    };
    if better {
        *best_n = cand.xor_count;
        *best_c = Some(cand);
    }
}

/// Deterministically selects the best wide circuit by `(xor_count, max_depth, idx)`.
pub(crate) fn accept_wide(
    cand: Gf2CircuitWide,
    max_depth: Option<usize>,
    best_c: &mut Option<Gf2CircuitWide>,
    best_n: &mut usize,
) {
    if max_depth.is_some_and(|md| cand.max_depth() > md) {
        return;
    }
    let better = match best_c {
        None => cand.xor_count < *best_n,
        Some(cur) => is_better_wide(&cand, cur),
    };
    if better {
        *best_n = cand.xor_count;
        *best_c = Some(cand);
    }
}

/// Deterministic parallel Exact Meet-In-The-Middle Cone Reduction.
pub(crate) fn mitm_cone_reduce_par(circuit: &Gf2Circuit, seed: u64, parallel: bool) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 4 || circuit.rows > 64 {
        return circuit.clone();
    }
    let row_masks: Vec<u64> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() {
        return circuit.clone();
    }
    let mut best = compact_gf2_circuit(circuit);
    let mut rng = SplitMix64::new(seed);

    loop {
        let (n, k) = (best.cols, best.ops.len());
        let total = n + k;
        let mut cones: Vec<Vec<bool>> = Vec::with_capacity(k + 32);
        for g_idx in 0..k {
            let mut rem = vec![false; total];
            rem[n + g_idx] = true;
            let mut cnt = 1usize;
            for op in &best.ops[(g_idx + 1)..] {
                if rem[op.lhs] || rem[op.rhs] {
                    rem[op.dst] = true;
                    cnt += 1;
                }
            }
            if (2..=24).contains(&cnt) {
                cones.push(rem);
            }
        }
        for _ in 0..32 {
            if k < 4 {
                break;
            }
            let (g1, g2) = ((rng.next_u64() as usize) % k, (rng.next_u64() as usize) % k);
            if g1 == g2 {
                continue;
            }
            let mut rem = vec![false; total];
            rem[n + g1] = true;
            rem[n + g2] = true;
            let mut cnt = 2usize;
            for op in &best.ops {
                if !rem[op.dst] && (rem[op.lhs] || rem[op.rhs]) {
                    rem[op.dst] = true;
                    cnt += 1;
                }
            }
            if (3..=20).contains(&cnt) {
                cones.push(rem);
            }
        }

        let res = par_eval_indexed(cones.len(), parallel && cones.len() >= 4, |idx| {
            eval_mitm_cone(&best, &row_masks, &targets, &cones[idx])
        });
        let mut improved: Option<Gf2Circuit> = None;
        for c in res.into_iter().flatten() {
            if c.xor_count < best.xor_count
                && improved
                    .as_ref()
                    .is_none_or(|cur| is_better_circuit(&c, cur))
            {
                improved = Some(c);
            }
        }
        if let Some(next_best) = improved {
            best = next_best;
        } else {
            break;
        }
    }
    best
}

/// Deterministic wave-parallel Cone-Deletion LNS.
pub(crate) fn cone_ripup_lns_par(
    circuit: &Gf2Circuit,
    seed: u64,
    max_probes: usize,
    parallel: bool,
) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 6 || circuit.rows > 64 {
        return circuit.clone();
    }
    let row_masks: Vec<u64> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return circuit.clone();
    }

    let mut best = circuit.clone();
    let mut rng = SplitMix64::new(seed);
    let mut probes = 0usize;
    const WAVE: usize = 18;

    'outer: while probes < max_probes {
        let (n, k) = (best.cols, best.ops.len());
        let total = n + k;
        let mut candidates: Vec<(usize, u64, usize)> = Vec::with_capacity(k);
        for g_idx in 0..k {
            let mut rem = vec![false; total];
            rem[n + g_idx] = true;
            let mut cnt = 1usize;
            for op in &best.ops[(g_idx + 1)..] {
                if rem[op.lhs] || rem[op.rhs] {
                    rem[op.dst] = true;
                    cnt += 1;
                }
            }
            if cnt >= 2 && cnt <= (k * 2) / 3 {
                let bucket = if cnt <= 18 {
                    0usize
                } else if cnt <= 36 {
                    1
                } else {
                    2
                };
                candidates.push((bucket, rng.next_u64(), g_idx));
            }
        }
        candidates.sort_unstable();

        let mut pos = 0usize;
        while pos < candidates.len() && probes < max_probes {
            let batch_len = WAVE.min(candidates.len() - pos).min(max_probes - probes);
            let mut tasks: Vec<(usize, u8, u64)> = Vec::with_capacity(batch_len);
            for &(_, _, g_idx) in &candidates[pos..(pos + batch_len)] {
                probes += 1;
                let mode = [1u8, 2, 3, 5][probes % 4];
                tasks.push((g_idx, mode, rng.next_u64()));
            }
            pos += batch_len;

            let res = par_eval_indexed(tasks.len(), parallel && tasks.len() >= 2, |ti| {
                let (g_idx, mode, pseed) = tasks[ti];
                eval_cone_ripup_probe(&best, &row_masks, &targets, g_idx, mode, pseed)
            });
            let mut improved: Option<Gf2Circuit> = None;
            for c in res.into_iter().flatten() {
                if c.xor_count < best.xor_count
                    && improved
                        .as_ref()
                        .is_none_or(|cur| is_better_circuit(&c, cur))
                {
                    improved = Some(c);
                }
            }
            if let Some(next_best) = improved {
                best = next_best;
                continue 'outer;
            }
        }
        break;
    }
    best
}

/// Deterministic parallel Prefix-Ripup LNS.
pub(crate) fn prefix_ripup_lns_par(
    circuit: &Gf2Circuit,
    seed: u64,
    rounds: usize,
    parallel: bool,
) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 4 || circuit.rows > 64 {
        return circuit.clone();
    }
    let row_masks: Vec<u64> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return circuit.clone();
    }
    let best = circuit.clone();
    let mut rng = SplitMix64::new(seed);
    let fracs = [30usize, 45, 60, 72];
    let mut tasks: Vec<(usize, u8, u64)> = Vec::with_capacity(rounds);
    for r in 0..rounds {
        let cut = (best.ops.len() * fracs[r % fracs.len()]) / 100;
        let rseed = rng.next_u64();
        if cut > 0 && cut < best.ops.len() {
            tasks.push((cut, [1u8, 2, 3, 5][r % 4], rseed));
        }
    }
    let res = par_eval_indexed(tasks.len(), parallel && tasks.len() >= 2, |ti| {
        let (cut, mode, rseed) = tasks[ti];
        let ops = run_bp_from_prefix(
            best.cols,
            &targets,
            &best.ops[..cut],
            mode,
            rseed,
            best.xor_count,
            4,
        )?;
        if ops.len() >= best.xor_count {
            return None;
        }
        let cand = compact_gf2_circuit(&finalize_gf2_circuit(
            best.rows, best.cols, &row_masks, ops, false,
        ));
        (cand.xor_count < best.xor_count).then_some(cand)
    });
    let mut out = best;
    for c in res.into_iter().flatten() {
        if is_better_circuit(&c, &out) {
            out = c;
        }
    }
    out
}

/// Full deterministic local post-optimization pipeline with explicit `parallel` control.
pub fn optimize_gf2_circuit_par(
    circuit: &Gf2Circuit,
    max_depth: Option<usize>,
    seed: u64,
    parallel: bool,
) -> Gf2Circuit {
    let mut best = local_rewrite_gf2_circuit(circuit, max_depth);
    if best.rows <= 64 && best.cols <= 64 && best.xor_count > 0 {
        for _ in 0..3 {
            let before = best.xor_count;
            let dual = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&best), None);
            let back = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&dual), max_depth);
            if back.xor_count < best.xor_count && max_depth.is_none_or(|md| back.max_depth() <= md)
            {
                best = back;
            }
            if best.xor_count == before {
                break;
            }
        }
    }
    if max_depth.is_none() && best.cols >= 12 && best.rows <= 64 && best.xor_count > best.rows {
        for pass in 0..4 {
            let before = best.xor_count;
            let ps = seed ^ (0x5151_1234_ABCD_EF01u64.wrapping_mul((pass + 1) as u64));
            let m1 = mitm_cone_reduce_par(&best, ps ^ 0xAAAA_BBBB, parallel);
            if m1.xor_count < best.xor_count {
                best = m1;
            }
            let dual_m = transpose_gf2_circuit(&best);
            let m2 = mitm_cone_reduce_par(&dual_m, ps ^ 0xCCCC_DDDD, parallel);
            if m2.xor_count < dual_m.xor_count {
                let back = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&m2), None);
                if back.xor_count < best.xor_count {
                    best = back;
                }
            }
            let c1 = cone_ripup_lns_par(&best, ps, 36, parallel);
            if c1.xor_count < best.xor_count {
                best = local_rewrite_gf2_circuit(&c1, None);
            }
            let dual = transpose_gf2_circuit(&best);
            let d1 = cone_ripup_lns_par(&dual, ps ^ 0x9988_7766_5544_3322, 36, parallel);
            if d1.xor_count < dual.xor_count {
                let back = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&d1), None);
                if back.xor_count < best.xor_count {
                    best = back;
                }
            }
            let p1 = prefix_ripup_lns_par(&best, ps ^ 0x1357_2468, 8, parallel);
            if p1.xor_count < best.xor_count {
                best = local_rewrite_gf2_circuit(&p1, None);
            }
            if best.xor_count == before {
                break;
            }
        }
    }
    best
}
