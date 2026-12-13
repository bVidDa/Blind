# 0021. Separate inverse witnesses from bounds on the search

## Context

A sink erases an amount `d` from its sources. Inversion restores the same
nonnegative amount to each source before inverting the prefix. A ray of
inputs can map to a single value of `d`, even when that value exceeds the
64 positive amounts probed. Conversely, many successful probes can belong
to a large finite set.

## Decision

Share the prefix constraints between concrete inversion and the prepared
existence filter. If a source and an untouched coordinate have identical
expressions on every piece, their output difference fixes the amount.
For a transfer after an unconditional clear, the cleared target also
determines the amount. Both equalities work at arbitrary precision.

To prove finiteness, rule out nonzero recession directions on every
piece and find a concrete input. Fixed nonnegative rows covering all
input coordinates are sufficient to rule out such directions. Otherwise
use the exact cone solver. A rational feasibility check can exclude an
interval, but does not produce an integer witness.

Share a work budget across recursive calls. If the search is incomplete,
keep any witnesses, omit the exact count and mark the result truncated.
Use `Unknown` unless an independent proof settles the kind. A finite
result with an unknown count requires two witnesses before the table
can display a funnel. A truncated ancestor layer prevents saturation.
Existence filters reject only proven absence, so unresolved states cannot
prune inverse search and do not count as proven Garden-of-Eden states.

## Forward evaluation under repeated use

The warm 50-program benchmark repeatedly decomposed tiny flat programs.
The existing IR read set includes both sources and guards. If every target
is outside that set, no instruction can replenish a source or a guard.
Each instruction either fires and clears at least one source, or already
has a zero source or guard. That zero persists, so all subsequent passes
are idle.

Use one literal pass for this case in the short-run and uncached
one/two-instruction paths. Check the bit budget after the pass and return
the requested step count. Keep the existing paths for stop queries, CALLs,
feedback and cached long runs of width at most four. The proof uses
existing port metadata and requires no new cache or serialized data.

## Checks

- L0 PID 4137499 maps every `(a,b,n)` to `(0,n,0)`. Test both sides of
  the probe boundary, large naturals and the canonical CALL PID 227649905.
- L0 PID 38797 maps `(a,b,c)` to `(0,0,a+b+c)`. Test exact small counts,
  values around the work limit and counts larger than a machine word.
- Check every emitted sample by forward evaluation. Force an unresolved
  prefix beyond the symbolic width and check filtering and saturation.

## RC1 measurements against 33ca435

On the same Windows host, alternate the release binaries in one directory
with fixed CPU affinity. The median of eight PyO3 runs with four requested
predecessors gave these per-query times. The old answers were incorrect
for the last three rows.

| PID | Output | Before (µs) | RC1 (µs) | RC1 result |
|---|---|---:|---:|---|
| 4137499 | (0,64,0) | 87.84 | 5.51 | InfiniteRay |
| 4137499 | (0,65,0) | 86.33 | 5.48 | InfiniteRay |
| 38797 | (0,0,2⁵¹) | 11.85 | 7.35 | Finite, count omitted |
| 227649905 | (0,1,0,65,0) | 88.44 | 57.74 | InfiniteRay |

Across 30 alternating pairs of full runs, the 50-program warm evaluation
fell from 75.73 to 29.70 µs. Its tracked cache fell from 115,404 to 110,386
bytes and the serialized payload from 2,945 to 2,919 bytes. Holding 16,000
live L0 programs with a one-byte IR budget took 38.85 ms versus 126.39 ms.
This does not include releasing the handles.

The table gives geometric means of RC1 time changes relative to master.
Positive means slower. The full column uses the median p50 per case over
30 alternating pairs. The longer check used 16 alternating pairs with
1,000 rounds per suite and the same benchmark functions. The corpus
function uses half the supplied rounds.

| Suite | Full | Longer check |
|---|---:|---:|
| D0 | +1.76% | 0.00% |
| L0 | −0.07% | +0.51% |
| Hierarchy and .xd | +3.41% | −0.57% |
| Mnemotechnics | −19.45% | warm case only, −66.77% |
| Mixed corpus | +2.87% | −2.59% |

Two full-run results exceed the 2% tolerance. The slowdown did not
reproduce in sustained runs. Timing 160 calls per sample gave +0.03% for
hierarchy. In 24 paired corpus runs across six logical CPUs, all six
medians improved, with a combined median of 114.90 versus 117.45 µs.
These checks do not exclude an initial warm-up cost.

The existing FIR latency test remains marginal. A serial run measured
25.55 µs. Ten further runs with fixed CPU affinity had a median of
24.62 µs, with one failure at 25.41 µs. The limit remains 25 µs.
