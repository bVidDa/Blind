//! Unified integration test suite for $crate (single link binary for fast builds).

mod orbit_batch;
mod prime_range;
mod scale_100k;
mod wal_crash_audit;
mod wal_stress;
mod wal_v5_roundtrip;
mod wave20_fast_io_mmap;
mod wave24_incremental_wal;
mod wave25_seq_search;
mod wave30_succinct_store;
mod wave58_prime_atlas;
mod wave64_mitm_atlas;
mod wave66_mitm_v220;
mod wave69_hier_synth;
mod wave72_persist_v230;
