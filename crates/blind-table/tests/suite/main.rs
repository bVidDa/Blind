//! Unified integration test suite for blind-table (single link binary for fast builds).

mod fate_regression;
mod table_age;
mod table_grand;
mod table_hier_past;
mod table_macro_genealogy;
mod table_past_and_tiling;
mod table_v310_l1h1_d0;

#[inline]
#[cfg(not(debug_assertions))]
pub(crate) fn perf_ceiling_u64(strict: u64) -> u64 {
    if std::env::var_os("BLIND_STRICT_PERF").is_some() {
        strict
    } else {
        strict.saturating_mul(10)
    }
}
