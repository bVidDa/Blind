//! Unified integration test suite for $crate (single link binary for fast builds).

mod axiom_leap;
mod cone_router_and_exact;
mod d0_wave19;
mod determinism_parity;
mod hierarchy_l2_compose;
mod hierarchy_siblings;
mod hierarchy_wave14;
mod hierarchy_wave17;
mod hierarchy_wave20;
mod l0_bounds_returns;
mod l0_pair_phases;
mod l0_plan_cache_wave18;
mod l0_res_fast;
mod l0_wave15_bounds;
mod l0_wave17;
mod l0_wave18;
mod l1_atlas_wave4;
mod l2_alg_loops;
mod lean4_axiom_free;
mod phase3_l0_convergence;
mod stress_audit;
mod wave21_hier_comp;
mod wave21_l0_dag;
mod wave22_cone_unroll;
mod wave22_inspect;
mod wave23_stop_never;
mod wave24_fast_census_ram;
mod wave26_algebraic_ring;
mod wave27_v121_blocks12;
mod wave28_tropical_dag_bisim;
mod wave29_proof_certs_and_seq_synth;
mod wave30_ehrhart_densities;
mod wave31_simd_census;
mod wave37_p0;
mod wave37_perf;
mod wave38_axioms;
mod wave38_smt2;
mod wave39_compact_simd;
mod wave39_hier_synth;
mod wave41_pass_polyhedron;
mod wave41_periodic_stride;
mod wave42_formal_v2;
mod wave42_modular_epoch;
mod wave43_edgedd_spectrum;
mod wave43_ehrhart_v2;
mod wave43_synth_prune;
mod wave44_sandpile_cache;
mod wave44_seq_synth_v3;
mod wave45_qw12;
mod wave45_qw34_slice;
mod wave47_edgedd_qdq;
mod wave47_skolem;
mod wave48_seq_deg8;
mod wave49_l0_perf;
mod wave49_universal_l0;
mod wave50_hier_comp;
mod wave52_qdq_hankel;
mod wave53_prime_sieve;
mod wave54_hier_multiloc;
mod wave55_hier_hoist;
mod wave62_past_basin;
mod wave67_pool_cone_mem;
mod wave68_hier_past_lean4;
mod wave68_prime_frontier;
mod wave69_l1_reduce;
mod wave70_hier_basin;
mod wave71_phase_atlas;
mod wave73_blind_query;
mod wave74_universal_cts;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct ThreadCountingAlloc;

thread_local! {
    static TRACK_ENABLED: Cell<bool> = const { Cell::new(false) };
    static TRACK_ALLOCS: Cell<u64> = const { Cell::new(0) };
    static TRACK_ALLOC_BYTES: Cell<u64> = const { Cell::new(0) };
    static TRACK_LIVE_BYTES: Cell<isize> = const { Cell::new(0) };
}

#[global_allocator]
static SUITE_ALLOC: ThreadCountingAlloc = ThreadCountingAlloc;

#[inline]
fn on_alloc(size: usize) {
    let _ = TRACK_ENABLED.try_with(|en| {
        if en.get() {
            let _ = TRACK_ALLOCS.try_with(|c| c.set(c.get().wrapping_add(1)));
            let _ = TRACK_ALLOC_BYTES.try_with(|b| b.set(b.get().wrapping_add(size as u64)));
            let _ = TRACK_LIVE_BYTES.try_with(|l| l.set(l.get() + size as isize));
        }
    });
}

#[inline]
fn on_dealloc(size: usize) {
    let _ = TRACK_ENABLED.try_with(|en| {
        if en.get() {
            let _ = TRACK_LIVE_BYTES.try_with(|l| l.set(l.get() - size as isize));
        }
    });
}

#[inline]
fn on_realloc(old_size: usize, new_size: usize) {
    let _ = TRACK_ENABLED.try_with(|en| {
        if en.get() {
            let _ = TRACK_ALLOCS.try_with(|c| c.set(c.get().wrapping_add(1)));
            let _ = TRACK_ALLOC_BYTES.try_with(|b| b.set(b.get().wrapping_add(new_size as u64)));
            let _ = TRACK_LIVE_BYTES
                .try_with(|l| l.set(l.get() + new_size as isize - old_size as isize));
        }
    });
}

unsafe impl GlobalAlloc for ThreadCountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc(layout);
        if !p.is_null() {
            on_alloc(layout.size());
        }
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        on_dealloc(layout.size());
        System.dealloc(ptr, layout);
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc_zeroed(layout);
        if !p.is_null() {
            on_alloc(layout.size());
        }
        p
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let p = System.realloc(ptr, layout, new_size);
        if !p.is_null() {
            on_realloc(layout.size(), new_size);
        }
        p
    }
}

pub(crate) fn reset_thread_alloc_stats() {
    TRACK_ENABLED.with(|e| e.set(false));
    TRACK_ALLOCS.with(|c| c.set(0));
    TRACK_ALLOC_BYTES.with(|b| b.set(0));
    TRACK_LIVE_BYTES.with(|l| l.set(0));
    TRACK_ENABLED.with(|e| e.set(true));
}

pub(crate) fn pause_thread_alloc_stats() -> (u64, u64, isize) {
    TRACK_ENABLED.with(|e| e.set(false));
    (
        TRACK_ALLOCS.with(Cell::get),
        TRACK_ALLOC_BYTES.with(Cell::get),
        TRACK_LIVE_BYTES.with(Cell::get),
    )
}

pub(crate) fn current_thread_live_bytes() -> isize {
    TRACK_LIVE_BYTES.with(Cell::get)
}
