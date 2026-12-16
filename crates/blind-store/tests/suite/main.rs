//! Unified integration test suite for $crate (single link binary for fast builds).

mod orbit_batch;
mod prime_range;
mod scale_100k;
mod store_hier_synth;
mod store_incremental_wal;
mod store_io_mmap;
mod store_mitm_atlas;
mod store_mitm_fast;
mod store_persist_atlas;
mod store_prime_atlas;
mod store_seq_search;
mod store_succinct;
mod wal_crash_audit;
mod wal_stress;
mod wal_v5_roundtrip;
