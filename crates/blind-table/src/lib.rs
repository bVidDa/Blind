//! `blind-table`: Exact "La Gran Tabla" 2D window renderer & cell inspector.
//!
//! Renders arbitrary 2D windows `[p0, p0 + rows) x [s0, s0 + cols)` over `pid-tree-v1`
//! programs and arbitrary-precision integer columns `s` (up to `10^300`+) in pure integer
//! arithmetic (zero floating point, `wasm32-unknown-unknown` compatible):
//! - **Gödel p-adic sliding sieve** (`godel`) with zero factorization of `s`, O(1) bitmask
//!   no-op filtering, exact symbolic deltas & reduced rational multipliers, and horizontal
//!   state deduplication.
//! - **Morton Z-order & hypercube interval affine collapse** (`morton`) over `Nat` limbs,
//!   collapsing nonlinear L0 rows into exact 1- or 2-branch affine maps with bit-exact fallback.
//! - **Vertical Suffix-DAG** (`suffix_dag`) exploiting `pid-tree-v1` trailing-op sharing and
//!   optional irreducible-prime filtering.
//! - **Asymptotic Fate Map** (`fate`) classifying `G^(inf)(p, s)` into `Fixed`, `Periodic`,
//!   `Halts`, `ProvedNever`, `Diverges`, or `Open` with zero oracle discrepancies.

pub mod age_render;
pub mod classify;
pub mod fate;
pub mod fate_morton;
pub mod fate_ray;
pub mod fate_tile;
pub mod genealogy;
pub mod godel;
pub mod inspect;
pub mod macro_zoom;
pub mod morton;
pub mod morton_zorder;
pub mod past_render;
pub mod suffix_dag;
pub mod window;

pub use classify::CellCode;
pub use fate::{FateKind, FateOutcome};
pub use genealogy::{
    trace_genealogy, trace_genealogy_json, GenealogyEdge, GenealogyNode, GenealogyQuery,
    GenealogyReport, MAX_GENEALOGY_FUTURE_STEPS, MAX_GENEALOGY_PAST_DEPTH,
    MAX_GENEALOGY_PAST_NODES,
};
pub use godel::{
    compute_godel_delta_and_multiplier, exact_padic_valuation, first_primes, godel_decode_single,
    DeltaVec, GodelSieveWindow, OpNoOpFilter, RationalMultiplier,
};
pub use inspect::{inspect_table_cell, inspect_table_cell_json};
pub use macro_zoom::{
    render_macro_pyramid, render_macro_pyramid_json, render_macro_pyramid_with_threads,
    MacroPyramidQuery, MacroPyramidReport, MacroTile, DEFAULT_SAMPLE_PER_TILE, MAX_PYRAMID_TILES,
};
pub use morton::{
    morton_deinterleave, morton_deinterleave_u64, morton_reinterleave, try_compile_morton_affine,
    AffineChunkPlan, MortonChunk, MortonWidthPlan,
};
pub use suffix_dag::{DecodedRow, SuffixDag, SuffixGroup};
pub use window::{
    render_table_window, render_table_window_json, TableCellDetail, TableCellQuery, TableCoord,
    TableLimitsKind, TableMode, TableWindowQuery, TableWindowResult, TableWindowStats,
};
