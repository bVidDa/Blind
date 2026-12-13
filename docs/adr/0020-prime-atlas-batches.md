# 0020. Share one PrimeAtlas across independent inverse queries

## Context

The Python entry point scanned the entire PID range per query. Classification
built complete factor reports, including branches for read-only guards, even
for rejected PIDs. In the two-step search, each distinct intermediate matrix
was stored twice and sorted before the 512-candidate cutoff.

## Decision

Keep the complete factorizer for callers that inspect factors. The atlas
uses the same strict normal form, read/write sets and connected components.
A nonempty candidate with no strict reductions must have equal read and
write sets (neither passive sinks nor constant guards) and exactly one
component. Only then keep the strict hash and evaluate the four probes.

Workers merge in ascending PID order. The probe index stores one head per
hash and one next index per entry. Reverse insertion preserves the original
lookup order. Reloading a snapshot hashes the actual probe vectors. Lookup
still compares all values. Public entry types and BLNDPRAT v1 bytes stay
unchanged.

Expose `inverse_search_primes_batch` in Rust and both Python backends. The
C symbol `blind_inverse_search_primes_batch_json` takes `queries` instead of
`pairs` and returns an ordered array of reports. Python builds one atlas
per nonempty call. Rust decodes once on demand after identity and canonical
probe lookup. Only widths eligible for permutation search need decoded
operations. Each query owns its verification pool and candidate counter.

Two-step search uses one flat intermediate matrix and a max-heap of at
most 512 ranks. The first occurrence of an exact state wins because the
atlas is ordered by PID. Keep its index even after eviction. A later
duplicate may have a better variable order but a higher PID. Replay each
hash hit and compare the entire state before discarding a duplicate. The
rank ends in the original enumeration index to preserve stable ties.
Replay surviving first steps in order. The second step reuses scratch
space and retries over natural numbers from the original input on overflow.
Literal verification on every example remains mandatory.

## Consequences

The heap is bounded. The index of distinct states, the list of embedded
programs and the input batch still scale with the workload. Replay trades
some arithmetic for fewer allocations. Nothing is retained globally or
written to disk. A successful search verifies a witness for the supplied
examples. The existing search bounds do not guarantee a globally minimal
PID or prove impossibility on a miss.

Run `python -B benchmarks/prime_batches.py --rounds 21` on each backend.
The script includes range construction and compares every report against
individual calls. The Wave 58 Rust tests cover probe ordering, snapshots,
composition and candidate counts. The IR differential test compares the
lightweight decision with full factorization on the first 4096 L0 PIDs.

## Partial output follow-up for v2.2.0

A hidden output may be a scratch register or an untouched suffix. For input
`(5,2,9)`, PID 2 matches both `(3,None,9)` and `(3,None,None)`. Restricting
the second search to the changed positions or to all hidden positions
misses its width-two prefix.

After the original stages miss, check the remaining contiguous prefixes
that cover every observed change and fit the permutation limit. Canonical
width-`k` programs operate on the first `k` registers. This keeps previous
winners first and avoids enumerating arbitrary wildcard subsets. The
atlas, embedding and composition limits still apply.

Compare permutations in local coordinates before remapping instructions.
On final-step overflow restart from the input in exact naturals and check
only the observed outputs. Always verify the resulting PID literally.

## RC1 review measurements

Local Windows release builds, compared with `0fd244d`. The table uses L0
PIDs 1 through 10,000. Native timings are medians of six alternating
runs per build, each taking the median of five samples after warmup.
Separate allocator-instrumented runs counted requested live heap bytes.
Build memory is retained after construction. Query memory is the extra
peak above the existing atlas and examples. These counts exclude allocator
overhead, thread stacks and Python objects.

| Native operation | Before | RC1 | Heap before | Heap RC1 |
|---|---:|---:|---:|---:|
| Build, 176 entries | 9.084 ms | 1.451 ms | 90,463 B | 71,775 B |
| Direct canonical probes | 2.0 µs | 2.0 µs | 2,048 B | 2,048 B |
| Compose 344 then 775 | 83.8 µs | 21.6 µs | 33,644 B | 27,740 B |
| Compose 1771 twice | 3.026 ms | 0.802 ms | 321,312 B | 142,360 B |
| Four-variable miss | 27.824 ms | 8.133 ms | 1,143,320 B | 649,992 B |

The composition inputs come from `prime_inverse_composition_2_recovery`.
The miss uses `workloads()["mixed"][-1]` in `benchmarks/prime_batches.py`.
Snapshot and report checksums matched on ranges of 2,000, 10,000 and
50,000 PIDs. Direct probe timings varied by one clock tick (0.1 µs) in
the other ranges. Treat these as unchanged within measurement resolution.

For four direct queries, sharing the scan improved end-to-end throughput
by 3.93× on PyO3 and 3.84× on ctypes relative to the **optimized** single
calls. For 16 mixed queries the factors were 1.69× and 1.65×. One-query
batches offer no dependable advantage.

The quick run had a 2.37% increase in corpus time. The follow-up used 20
paired full runs with alternating order, the same path and CPU affinity.
Taking the median p50 per case and geometric mean of time ratios per suite
gave D0 +1.76%, L0 −0.39%, hierarchy −0.37%, mnemotechnics +0.05% and
corpus +0.35%. Tracked RAM and disk sizes matched. The entire D0 increase
came from a 1.1 to 1.2 µs measurement. Repeating D0 with 1,000 calls per
timed sample gave −1.00% for the suite and −1.24% for that permutation.
The first full Rust run exceeded the existing 25 µs FIR check at 25.76 µs.
The project's separate serial latency pass measured 24.33 µs.
