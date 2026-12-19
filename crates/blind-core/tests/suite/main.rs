//! Unified integration test suite for $crate (single link binary for fast builds).

mod axiom_leap;
mod axioms_pisano_census;
mod codec_inspect_radiograph;
mod cone_router_and_exact;
mod d0_algebraic_ring;
mod d0_edgedd_qdq;
mod d0_edgedd_spectrum;
mod d0_edgedd_synth;
mod d0_qdq_and_hankel;
mod d0_seq_deg8;
mod d0_seq_synth_hankel;
mod d0_skolem_lrs;
mod d0_synth_prune;
mod d0_synthesis_dag;
mod determinism_parity;
mod ehrhart_birkhoff;
mod ehrhart_cone_densities;
mod hierarchy_comp_accel;
mod hierarchy_comp_extended;
mod hierarchy_composition;
mod hierarchy_dag_summary;
mod hierarchy_fast_eval;
mod hierarchy_formal_smt_lean4;
mod hierarchy_hoist;
mod hierarchy_l1_atlas;
mod hierarchy_l1_reduce;
mod hierarchy_l2_compose;
mod hierarchy_multiloc_its;
mod hierarchy_past_basin;
mod hierarchy_past_lean4;
mod hierarchy_projections;
mod hierarchy_siblings;
mod hierarchy_synth;
mod hierarchy_v310_proofs;
mod l0_bounds_exact;
mod l0_bounds_returns;
mod l0_census_ram;
mod l0_compact_simd;
mod l0_cone_unroll;
mod l0_dag_scheduler;
mod l0_eval_hotpath;
mod l0_eval_perf;
mod l0_fast_regimes;
mod l0_modular_epoch;
mod l0_pair_phases;
mod l0_pass_polyhedron;
mod l0_past_basin;
mod l0_periodic_stride;
mod l0_petri_and_slicing;
mod l0_phase_atlas;
mod l0_plan_cache;
mod l0_pool_cone_mem;
mod l0_prime_frontier;
mod l0_prime_sieve;
mod l0_proof_axioms;
mod l0_proof_certs_seq;
mod l0_proof_soundness;
mod l0_query_programs;
mod l0_res_fast;
mod l0_residuals_and_crt;
mod l0_sandpile_cache;
mod l0_semigroup_growth;
mod l0_simd_census;
mod l0_smt2_export;
mod l0_stop_and_never;
mod l0_tropical_bisim;
mod l0_universal_cts;
mod l0_universal_minsky;
mod l2_alg_loops;
mod lean4_axiom_free;
mod lean_batch;
mod phase3_l0_convergence;
mod stress_audit;
mod v320_w1_proofs;
mod v320_w2_l0_exec;
mod v320_w3_census;
mod v320_w4_bigint_pool;
mod v320rc2_w1_fast_census;
mod v320rc2_w2_lean4;
mod v320rc2_w3_hier_delta;
mod v320rc2_w4_fractran_its;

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
