# ADR 0015 — Compact first saves and incremental WAL writes

## Context

The writer in [ADR 0011](0011-l0-plan-cache-symbolic-add-and-frontier-engines.md) built a new database in one transaction. [ADR 0012](0012-engine-composition-structural-inspect-never-and-sequence-search.md) avoided a checkpoint every time a small WAL closed. Two properties must hold together. A delta must report the size of the whole committed payload, and the time to save 50 programs should stay near the historical 2 ms on the reference machine.

An intermediate implementation opened a new WAL, committed the schema and facts separately, and checkpointed the result at close. That made a single portable save take about 18 ms. Counting only the most recent delta was also incorrect, since a delta can replace rows and omit unchanged data.

## Decision

- For a missing local file in normal mode, construct the schema and data in one private SQLite transaction. Stage the completed database in the destination directory. Publish it by creating a hard link with no replacement and then remove the staging name. A concurrent creator wins safely. Unsupported links, pre-existing files, special paths and orphan journals use the ordinary SQLite path. Clear dirty flags only after publication succeeds.
- For pools tracking up to 1 MiB with at least 512 KiB of unassigned pool budget, cap the SQLite memory image at 64 pages of 2 KiB. The cap applies to the image, not total process memory. SQLite's private memdb VFS exposes a contiguous image through the serializer. The in-memory VFS cannot enter WAL mode. After checking the SQLite 3 signature and read/write versions, set bytes 18 and 19 of the new header to 2, the WAL format used by the bundled SQLite implementation in `sqlite3BtreeSetVersion`. The image has no outstanding journal frames. Existing files are never patched.
- If the image outgrows this limit, the VFS is unavailable, or the pool is large or tight on RAM, use file-backed construction. During snapshot construction, the private staging file uses an in-memory rollback journal and disabled synchronization. SQLite switches the closed transaction to WAL before publication.
- When an existing store has a physically empty WAL, a normal delta may initialize it with the unchanged v5 user version. Check for zero length again under an immediate write lock. Disable sync only for that metadata transaction and restore NORMAL before writing facts, including after a failed attempt. Never skip synchronization on a reused WAL. The extra initial frame costs one page plus its frame header. Keep the 4 MiB close policy. Full mode bypasses both fast paths.
- Keep the same v5 keys, columns and encodings. New databases use the existing primary keys of `pid_index`, `reverse_pids` and `d0_links` directly with `WITHOUT ROWID`. Existing v5 files retain their original layout. Blind never queries implicit row IDs. An external tool that assumes implicit row IDs must use the declared keys.
- Read-only bulk loads and one-shot snapshots skip write-only bookkeeping. Writable stores share one index for known supports and orbit masks. After a cold incremental save, read the six-table total when no exact cached total is available.

## Limits and checks

Normal mode targets a rebuildable cache. Publication avoids exposing a partially constructed snapshot to another process. It does not force the new file or its directory entry to stable storage. A process killed during staging can leave an unreferenced `.blind-*.tmp` file. Use full synchronization for durable commits. The 128 KiB image limit excludes the SQLite page cache, transient allocations and the pool itself.

Check standalone copies, the size-limit fallback, WAL contention and rollback, active WAL reads, full synchronization, direct slot 80 writes, and the [benchmark comparison](../BENCHMARKS.md#sqlite-maintenance-comparison). Validate old and new v5 files in both directions. Count logical bytes separately from file sizes.
