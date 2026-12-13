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

## RC1 follow-up for v2.2.0

The original C constructor, `blind_pool_new`, promises a pool-local ID for the
life of the pool. Eviction may discard the decoded IR. It cannot discard the
compact identity needed to recover an ID, even during `shrink_to_fit`.
Clients that can balance references may use `blind_pool_new_managed`. Every
successful analysis transfers one reference, including on repeated hits.
Acquire one reference for each additional owner and release each exactly once.
The ctypes bridge uses this protocol when available and retains compatibility
with previous libraries. Cached programs can outlive a weak reference to the pool.

Count live slots on transitions between zero and one reference. Automatic pruning
of a managed registry waits until at least half the slots are reclaimable, using
the sum of resident IRs and live slots as an upper bound on the protected set.
Explicit compaction can reclaim unreferenced, evicted entries sooner.

The estimated cache charge includes one PID slot per resident IR, with room for
the canonical/L0 pair in a single-IR cache smaller than the usual IR overhead.
Additional aliases pay for a map entry, owner storage and a possible boxed key.
Large PID heap storage is charged twice for the forward and reverse keys.
This intentionally overestimates compact and clean aliases. The calculation
uses the map lengths and one running heap counter. SQLite checks the charge
before admitting another key. This changes neither the schema nor persisted keys.

## Checks

Compare both bridges, old IDs across eviction, aliases, limits, incremental saves and
loads under pressure. Measure private memory separately from tracked cache bytes.
The budget covers cache payloads. Application-owned objects, identity metadata,
SQLite buffers and scratch allocations can also contribute to process memory.
In particular, a batch can still group decoded support, power and hierarchy rows
before checking admission of each assembled object. The index of canonical minima
and the handle registry grow with the number of distinct programs in a live pool.

For the RC1 alias stress check, use a 64 KiB cache and PID 1 with distinct
depth limits. After warming 100 keys, extend to 100,000 and compact. Across
four fresh Windows processes per build the private byte increase was
23.65–24.03 MiB on 33ca435 and 0–4 KiB on RC1. This measures the change
after warm-up and compaction, not peak memory or total process size.
