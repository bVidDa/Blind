# ADR 0016 — Program identity and PID eviction under memory pressure

## Context

Internal iteration `rc0.1` on `dev1.9.0-RC1` starts at v1.8.2. The C and Python bridges
kept an extra strong reference on every successful analysis. These references outlived
LRU eviction. Evicting a single IR also scanned the complete PID index and dirty set.
A bulk SQLite read could decode an entire snapshot before evicting most of it.

## Decision

* Validate the request through the existing Rust analysis path before interning a
  pool-local integer handle by IR hash. Never recycle a handle during the pool lifetime.
  Resolve old handles from the resident IR or rebuild from exact codec inputs and
  verify the hash. Use the existing canonical minimum PID where available. For disk
  hits without a minimum, keep one compact input alias. A Python object owns its IR.
  The C bridge keeps one last IR for immediate use even with a one-byte budget.
  Alternating old C IDs that have all been evicted can require repeated decoding.
* Keep the borrowed PID index API. Group compact pending aliases by owner so eviction
  only has to unlink that IR's keys. Build the reverse index for clean rows on demand.
  The first eviction after loading clean rows costs one linear partition. Subsequent
  evictions touch only the owner's aliases. Default, L0 and D0 aliases with 64-bit PIDs
  fit inline. Other inputs retain the exact arbitrary-precision PID and all four limits.
  Preserve independent dirty flags, historical minima and LRU timestamp validation.
* For bulk SQLite hydration under pressure, limit admission by available cache space.
  Admit useful PID/IR pairs together, preserve reverse minima, and keep the v5 format,
  single read snapshot, explicit selective loads and ordinary save paths unchanged.
  For databases whose file size suggests pressure, order recent IR keys by
  `updated_at` before fetching their blobs. Ties carry no PID ordering guarantee.
  If only a subset fits, admit its aliases and reverse minima, then stop. If all IRs
  fit, check costs for auxiliary records too. A partial warm-up can return fewer
  loaded rows. Callers with known targets can continue to use `load_selected`.

## Checks

Compare both bridges, old IDs across eviction, aliases, limits, incremental saves and
loads under pressure. Measure private memory separately from tracked cache bytes.
The budget covers cache payloads. Application-owned objects, identity metadata,
SQLite buffers and scratch allocations can also contribute to process memory.
In particular, a batch can still group decoded support, power and hierarchy rows
before checking admission of each assembled object. The index of canonical minima
and the handle registry grow with the number of distinct programs in a live pool.
