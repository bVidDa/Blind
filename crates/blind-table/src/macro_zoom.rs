//! Macro-Scale Grand Table Pyramid (`1x -> 10^6x`, Wave 73).
//!
//! Aggregates prime-sieve topology, zero-test monotonicity density, and optional
//! `PhaseAtlas` + age-tube samples across arbitrary-span L0 PID pyramids `[p0, p0 + total_span)`
//! partitioned into `1..=512` tiles.
//!
//! Pure integer arithmetic (zero floats, permilles `0..=1000`), `wasm32`-clean, with
//! deterministic tile-level parallelization via `std::thread::scope` on native targets.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicUsize, Ordering};

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::{
    atlas_is_phase_mixed, atlas_total_never_density, build_phase_atlas, classify_ops_monotonicity,
    decode_l0_u64_to_compact, probe_age_tube_l0,
};
use blind_ir::past::MAX_PAST_VARS;
use blind_ir::{
    classify_prime_sieve_l0, classify_prime_sieve_region, lower_tree, CompactOp, PrimeSieveClass,
};
use serde::{Deserialize, Serialize};

use crate::window::TableLimitsKind;

/// Default per-tile prime sample cap for phase-atlas and age-tube probing.
pub const DEFAULT_SAMPLE_PER_TILE: usize = 64;
/// Maximum number of tiles in a [`MacroPyramidQuery`].
pub const MAX_PYRAMID_TILES: usize = 512;
const MAX_STACK_OPS: usize = 32;
#[cfg(not(target_arch = "wasm32"))]
const PARALLEL_SPAN_THRESHOLD: u64 = 1_024;

const EMPTY_COMPACT_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

const fn default_sample_per_tile() -> usize {
    DEFAULT_SAMPLE_PER_TILE
}

/// Query describing a macro-scale tiled pyramid over PIDs `[p0, p0 + total_span)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MacroPyramidQuery {
    pub p0: u64,
    pub total_span: u64,
    pub num_tiles: usize,
    #[serde(default = "default_sample_per_tile")]
    pub sample_per_tile: usize,
    #[serde(default)]
    pub include_phase_sample: bool,
    #[serde(default)]
    pub limits: TableLimitsKind,
}

impl Default for MacroPyramidQuery {
    fn default() -> Self {
        Self {
            p0: 1,
            total_span: 10_000,
            num_tiles: 16,
            sample_per_tile: DEFAULT_SAMPLE_PER_TILE,
            include_phase_sample: false,
            limits: TableLimitsKind::L0,
        }
    }
}

/// Pure-integer summary statistics for one tile `[start_pid, end_pid)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MacroTile {
    pub tile_index: usize,
    pub start_pid: u64,
    pub end_pid: u128,
    pub scanned: u64,
    pub prime_count: u64,
    pub prime_permille: u32,
    pub strict_reducible_permille: u32,
    pub composite_permille: u32,
    pub passive_sink_permille: u32,
    pub const_guard_permille: u32,
    pub zero_test_permille: u32,
    pub phase_sampled: u32,
    pub phase_halt_permille: u32,
    pub phase_mixed_permille: u32,
    pub phase_never_permille: u32,
    pub age_tube_count: u32,
    pub exemplar_prime_pid: Option<u64>,
}

/// Full pyramid summary returned by [`render_macro_pyramid`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MacroPyramidReport {
    pub p0: u64,
    pub total_span: u64,
    pub num_tiles: usize,
    pub total_scanned: u64,
    pub total_primes: u64,
    pub elapsed_us: u64,
    pub tiles: Vec<MacroTile>,
}

#[inline]
fn permille(num: u64, den: u64) -> u32 {
    if den == 0 {
        0
    } else {
        ((u128::from(num) * 1_000) / u128::from(den)).min(1_000) as u32
    }
}

fn decode_l0_fallback(pid: u64) -> Option<(Vec<CompactOp>, usize)> {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).ok()?;
    let ir = lower_tree(&nodes).ok()?;
    Some((ir.flat_ops()?.to_vec(), ir.width))
}

fn scan_tile(
    tile_index: usize,
    start_pid: u64,
    tile_len: u64,
    sample_per_tile: usize,
    include_phase_sample: bool,
    limits_kind: TableLimitsKind,
    stack_buf: &mut [CompactOp; MAX_STACK_OPS],
) -> MacroTile {
    let end_pid = u128::from(start_pid) + u128::from(tile_len);
    let mut scanned = 0u64;
    let mut prime_count = 0u64;
    let mut strict_reducible = 0u64;
    let mut composite = 0u64;
    let mut passive_sink = 0u64;
    let mut const_guard = 0u64;
    let mut zero_test_count = 0u64;

    let mut primes_probed = 0usize;
    let mut phase_sampled = 0u32;
    let mut phase_halt = 0u64;
    let mut phase_mixed = 0u64;
    let mut phase_never = 0u64;
    let mut age_tube_count = 0u32;
    let mut exemplar_prime_pid = None;

    let is_l0 = limits_kind == TableLimitsKind::L0;
    let codec_limits = limits_kind.to_limits();
    let mut fallback_buf: Vec<CompactOp>;

    for offset in 0..tile_len {
        let pid = start_pid + offset;
        scanned += 1;

        if is_l0 {
            let (ops_slice, width): (&[CompactOp], usize) =
                if let Some((len, w)) = decode_l0_u64_to_compact(pid, stack_buf) {
                    (&stack_buf[..len], w)
                } else if let Some((vec_ops, w)) = decode_l0_fallback(pid) {
                    fallback_buf = vec_ops;
                    (&fallback_buf, w)
                } else {
                    strict_reducible += 1;
                    continue;
                };

            if !classify_ops_monotonicity(ops_slice, width).is_monotone() {
                zero_test_count += 1;
            }

            let (cls, _) = classify_prime_sieve_l0(ops_slice, width);
            match cls {
                PrimeSieveClass::StrictReducible => strict_reducible += 1,
                PrimeSieveClass::Composite => composite += 1,
                PrimeSieveClass::PassiveSink => passive_sink += 1,
                PrimeSieveClass::ConstGuard => const_guard += 1,
                PrimeSieveClass::IrreduciblePrime => {
                    prime_count += 1;
                    if exemplar_prime_pid.is_none() {
                        exemplar_prime_pid = Some(pid);
                    }
                    if include_phase_sample && primes_probed < sample_per_tile {
                        primes_probed += 1;
                        if width > 0 && width <= MAX_PAST_VARS {
                            if let Some(atlas) = build_phase_atlas(ops_slice, width, 0) {
                                phase_sampled += 1;
                                let (h_num, h_den) = &atlas.halt_density;
                                let (n_num, n_den) = atlas_total_never_density(&atlas);
                                if !h_den.is_zero() && h_num == h_den {
                                    phase_halt += 1;
                                } else if !n_den.is_zero() && n_num == n_den {
                                    phase_never += 1;
                                } else if atlas_is_phase_mixed(&atlas) {
                                    phase_mixed += 1;
                                }
                            }
                        }
                        if probe_age_tube_l0(ops_slice, width).is_some() {
                            age_tube_count += 1;
                        }
                    }
                }
            }
            continue;
        }

        let Ok(nodes) = decode(&Nat::from_u64(pid), &codec_limits, None) else {
            strict_reducible += 1;
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            strict_reducible += 1;
            continue;
        };
        let width = ir.width;
        if let Some(ops_slice) = ir.flat_ops() {
            if !classify_ops_monotonicity(ops_slice, width).is_monotone() {
                zero_test_count += 1;
            }
        } else if ir.has_guards || ir.has_deltas {
            zero_test_count += 1;
        }

        let (cls, _) = classify_prime_sieve_region(&ir);
        match cls {
            PrimeSieveClass::StrictReducible => strict_reducible += 1,
            PrimeSieveClass::Composite => composite += 1,
            PrimeSieveClass::PassiveSink => passive_sink += 1,
            PrimeSieveClass::ConstGuard => const_guard += 1,
            PrimeSieveClass::IrreduciblePrime => {
                prime_count += 1;
                if exemplar_prime_pid.is_none() {
                    exemplar_prime_pid = Some(pid);
                }
                if include_phase_sample && primes_probed < sample_per_tile {
                    if let Some(ops_slice) = ir.flat_ops() {
                        primes_probed += 1;
                        if width > 0 && width <= MAX_PAST_VARS {
                            if let Some(atlas) = build_phase_atlas(ops_slice, width, 0) {
                                phase_sampled += 1;
                                let (h_num, h_den) = &atlas.halt_density;
                                let (n_num, n_den) = atlas_total_never_density(&atlas);
                                if !h_den.is_zero() && h_num == h_den {
                                    phase_halt += 1;
                                } else if !n_den.is_zero() && n_num == n_den {
                                    phase_never += 1;
                                } else if atlas_is_phase_mixed(&atlas) {
                                    phase_mixed += 1;
                                }
                            }
                        }
                        if probe_age_tube_l0(ops_slice, width).is_some() {
                            age_tube_count += 1;
                        }
                    }
                }
            }
        }
    }

    MacroTile {
        tile_index,
        start_pid,
        end_pid,
        scanned,
        prime_count,
        prime_permille: permille(prime_count, scanned),
        strict_reducible_permille: permille(strict_reducible, scanned),
        composite_permille: permille(composite, scanned),
        passive_sink_permille: permille(passive_sink, scanned),
        const_guard_permille: permille(const_guard, scanned),
        zero_test_permille: permille(zero_test_count, scanned),
        phase_sampled,
        phase_halt_permille: permille(phase_halt, u64::from(phase_sampled)),
        phase_mixed_permille: permille(phase_mixed, u64::from(phase_sampled)),
        phase_never_permille: permille(phase_never, u64::from(phase_sampled)),
        age_tube_count,
        exemplar_prime_pid,
    }
}

fn tile_bounds(p0: u64, base: u64, rem: u64, tile_index: usize) -> (u64, u64) {
    let idx = tile_index as u64;
    let tile_len = base + u64::from(idx < rem);
    let offset = u128::from(idx) * u128::from(base) + u128::from(idx.min(rem));
    let start_u128 = u128::from(p0) + offset;
    let start_pid = u64::try_from(start_u128).unwrap_or(u64::MAX);
    (start_pid, tile_len)
}

fn render_tiles_sequential(
    p0: u64,
    actual_span: u64,
    num_tiles: usize,
    sample_per_tile: usize,
    include_phase_sample: bool,
    limits: TableLimitsKind,
) -> Vec<MacroTile> {
    let base = actual_span / (num_tiles as u64);
    let rem = actual_span % (num_tiles as u64);
    let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];
    let mut tiles = Vec::with_capacity(num_tiles);
    for t in 0..num_tiles {
        let (start_pid, tile_len) = tile_bounds(p0, base, rem, t);
        tiles.push(scan_tile(
            t,
            start_pid,
            tile_len,
            sample_per_tile,
            include_phase_sample,
            limits,
            &mut stack_buf,
        ));
    }
    tiles
}

#[cfg(not(target_arch = "wasm32"))]
fn render_tiles_parallel(
    p0: u64,
    actual_span: u64,
    num_tiles: usize,
    sample_per_tile: usize,
    include_phase_sample: bool,
    limits: TableLimitsKind,
    n_threads: usize,
) -> Vec<MacroTile> {
    let base = actual_span / (num_tiles as u64);
    let rem = actual_span % (num_tiles as u64);
    let next_tile = AtomicUsize::new(0);

    let worker_tiles: Vec<Vec<MacroTile>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let next_ref = &next_tile;
            handles.push(s.spawn(move || {
                let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];
                let mut local = Vec::new();
                loop {
                    let t = next_ref.fetch_add(1, Ordering::Relaxed);
                    if t >= num_tiles {
                        break;
                    }
                    let (start_pid, tile_len) = tile_bounds(p0, base, rem, t);
                    local.push(scan_tile(
                        t,
                        start_pid,
                        tile_len,
                        sample_per_tile,
                        include_phase_sample,
                        limits,
                        &mut stack_buf,
                    ));
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("macro_zoom worker panicked"))
            .collect()
    });

    let mut tiles = Vec::with_capacity(num_tiles);
    for w in worker_tiles {
        tiles.extend(w);
    }
    tiles.sort_by_key(|t| t.tile_index);
    tiles
}

/// Render a macro-scale pyramid with an explicit optional thread count override
/// (for deterministic 1-thread vs multi-thread parity verification).
#[must_use]
pub fn render_macro_pyramid_with_threads(
    q: &MacroPyramidQuery,
    #[allow(unused_variables)] threads: Option<usize>,
) -> MacroPyramidReport {
    #[cfg(not(target_arch = "wasm32"))]
    let t0 = std::time::Instant::now();

    let num_tiles = q.num_tiles.clamp(1, MAX_PYRAMID_TILES);
    let actual_span = if q.total_span == 0 {
        0
    } else if q.p0 == 0 {
        q.total_span
    } else {
        q.total_span.min((u64::MAX - q.p0).saturating_add(1))
    };

    let tiles = {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let n_threads = threads
                .unwrap_or_else(|| {
                    if num_tiles > 1 && actual_span >= PARALLEL_SPAN_THRESHOLD {
                        std::thread::available_parallelism()
                            .map(|n| n.get())
                            .unwrap_or(1)
                    } else {
                        1
                    }
                })
                .max(1)
                .min(num_tiles);

            if n_threads > 1 && actual_span > 0 {
                render_tiles_parallel(
                    q.p0,
                    actual_span,
                    num_tiles,
                    q.sample_per_tile,
                    q.include_phase_sample,
                    q.limits,
                    n_threads,
                )
            } else {
                render_tiles_sequential(
                    q.p0,
                    actual_span,
                    num_tiles,
                    q.sample_per_tile,
                    q.include_phase_sample,
                    q.limits,
                )
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            render_tiles_sequential(
                q.p0,
                actual_span,
                num_tiles,
                q.sample_per_tile,
                q.include_phase_sample,
                q.limits,
            )
        }
    };

    let mut total_scanned = 0u64;
    let mut total_primes = 0u64;
    for tile in &tiles {
        total_scanned += tile.scanned;
        total_primes += tile.prime_count;
    }

    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_us = t0.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
    #[cfg(target_arch = "wasm32")]
    let elapsed_us = 0u64;

    MacroPyramidReport {
        p0: q.p0,
        total_span: q.total_span,
        num_tiles,
        total_scanned,
        total_primes,
        elapsed_us,
        tiles,
    }
}

/// Render a macro-scale Grand Table pyramid over L0 PIDs `[p0, p0 + total_span)`.
#[must_use]
pub fn render_macro_pyramid(q: &MacroPyramidQuery) -> MacroPyramidReport {
    render_macro_pyramid_with_threads(q, None)
}

/// JSON convenience wrapper around [`render_macro_pyramid`] (for WASM/FFI bridges).
pub fn render_macro_pyramid_json(query_json: &str) -> Result<String, String> {
    let query: MacroPyramidQuery = serde_json::from_str(query_json)
        .map_err(|e| format!("invalid macro pyramid query JSON: {e}"))?;
    let report = render_macro_pyramid(&query);
    serde_json::to_string(&report)
        .map_err(|e| format!("failed to serialize macro pyramid report: {e}"))
}
