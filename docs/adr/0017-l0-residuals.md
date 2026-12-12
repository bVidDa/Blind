# ADR 0017 — Reuse L0 plans when reachable operations change

## Evidence

Internal iteration `rc0.2` builds on `rc0.1`. The two releases used for diagnosis
(v1.8.2 and rc0.1) have identical L0 and D0 solver sources. In eight alternating
pairs on the 64-variable CRT case, median warm time rose from 79.45 to 84.60 µs.
Stopping after one active pass took 4.1 and 4.2 µs. Evaluating from the state at
pass 1,078,182 took 55.60 and 62.20 µs. These comparisons localize the loss to the
active tail. They do not identify a compiler or hardware cause for the difference.

After a D0 jump the positive support can shrink. The old cached path stepped once
then sent the remainder to the uncached collaborative evaluator, repeating
reachability, pruning and topology work. The old map for entry and post-pass reductions
could keep 512 derived regions alive outside the pool's byte budget.

## Decision

* Share one reduction path at entry and when a reachable set shrinks. Compute the
  monotone positive closure on the original operations including read-only guards.
  Only drop operations with provably unreachable prerequisites. Preserve order and
  require a strict decrease in operation count. Keep the wide and short fallbacks.
* Key the last reduction by its parent plan and exact support for widths up to 64.
  Post-pass reductions have a separate key. Cache structure only. Each invocation
  supplies its current natural values, remaining horizon, budget and stop variable.
* Partition independent residual components once. Let the existing component
  evaluator advance the STOP owner first and advance siblings to that exact date.
  Retain either a hash and a packed slice of flat operations or a decomposition.
  Charge this to the parent LRU entry and release it on replacement or eviction.
  These transient plans require no change to the SQLite schema.
* For a sibling with no guards or deltas and exactly one target per transfer,
  compose destinations in reverse operation order. Reuse D0 functional powering
  for the selected number of passes. A merged amount can only move or grow, so
  the final budget check cannot miss an earlier overflow. Operations with zero
  targets could discard an overflow before STOP. Keep the whole reduction flat
  if any operation has no destination, since even ordinary matrix powering can
  skip the overflowing pass. Fan-out and guards use their existing evaluators.
* Check full states, event offsets, guard changes, bit limits and eviction in both
  warm and cold runs. Compare with the literal interpreter and both prior builds.

## Consequences

The first prototype retained a dense matrix and a support graph per independent
cycle. It raised the wake case to 36,708 tracked bytes and thrashed a 32 KiB pool.
Routing unit transfers avoids those entries. A resident reduction still costs
memory and alternating supports can replace it on each call. The byte limit
applies to retained pool entries. Live evaluations, thread-local state and
allocator overhead are outside that counter.

Charging complete flat regions to the pool raised the 50-PID case to 62,540
bytes, above its existing 60,000-byte limit. Dropping redundant port metadata
reduced this to 59,220 bytes. Reserving the exact non-delta count and limiting
the initial cone allocation to the number of available operations brought it
down to 57,148 bytes.

The [measurements](../BENCHMARKS.md#l0-wake-up-rc02) cover both the gain and
the extra retained bytes. The parent and its reduction leave the LRU together.
Independently compiled children have their own budgeted entries.
