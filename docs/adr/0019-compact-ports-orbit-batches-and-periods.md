# 0019. Compact ports, grouped orbit queries and certified D0 periods

## Context

The lowering pass keeps both sorted lists and masks of the same four sets.
Orbit queries on an existing atlas repeat the same initial transitions. Some
wide D0 programs synthesized for periodic sequences spend most of their time
constructing powers for a single matrix-vector product.

## Decision

* In a region of at most 64 variables, enumerate canonical port sets by
  clearing the lowest set bit. Use a single index buffer with range boundaries
  for wide or noncanonical sets. Keep the four ordered sequences in SQLite
  v5, preserve IR hashes and account for retained capacities. Rust clients
  reading public vector fields must move to the corresponding iterator methods.
* Make a batch explicit. For one seed and output coordinate, advance each
  cluster along its orbit once while at least one requested prefix matches.
  Compute prediction totals over all matches even when retaining only the top k.
  Restrict the optimization to bounded groups and exact dyadic sums. Otherwise
  run the existing scalar queries in order. Python keeps its existing cluster
  identities and fractions, and submits the already indexed programs to the
  same Rust implementation. Do not retain a second index.
* Check for a sparse periodic identity at power-plan construction. On the
  invariant image after the first step, prove that a small power of M is
  I + N with nilpotent N. Reject overlapping supports when representing
  coefficients by bits. For T - 1 = pq + r, apply the finite binomial sum
  for (I + N)^q to M^(r+1)x. Require exact natural arithmetic and sufficient
  bit and cache budgets. Use the existing evaluator if a precondition fails.
  Keep STOP analysis, matrix identities and reverse PID links independent
  of acceleration. Do not serialize the detector or change the disk format.

The native atlas tracks up to 32 live prefixes in a word and retains at most
32 ranked matches per request on the shared path. Unbounded requests keep
the scalar path. An exponent at most 64 and a numerator bounded by the PID
count times the denominator guarantee that the sum over at most u64::MAX
PIDs fits in u128 under any addition order. The Python bridge streams cluster
ordinals, retains Python quotient hashes and reconstructs exact fractions.
ctypes uses a fixed transfer buffer of 64 rows, each five u64s. Mixed-pool
ctypes inputs and numbers outside the transfer format use individual queries.

The detector examines binary square matrices of width 17 through 64 with
zero rows, after the functional and short-step paths. Search at most eight
periods, including one. A cached certificate stores two masks per coordinate.
Check the growth bound for the input, residual steps and binomial expansion.
If an evaluation requires the dense fallback, cache it only after successful
evaluation and within budget. The original matrix and support graph remain
available for STOP and disk snapshots. A unit lap product in a functional
graph proves that each positive integral edge has weight one. Its partial
lap reduces to a rotation. In L0, both sweep directions add reachable bits
monotonically, so a complete sweep without additions proves the same fixed
point regardless of transfer ordering. If every operation was enabled in
one sweep, subsequent additions cannot disable any of them. These two
stopping conditions eliminate a final scan. Canonical regions also skip
a redundant lookup in the IR cache.

For PyO3 analysis with a PID of at most 16 bits and no instruction limit,
try to acquire the pool mutex without waiting before detaching from Python.
This avoids a GIL handoff for a small uncontended decode or cache hit.
If the mutex is busy, release the GIL before waiting. Larger inputs and
instruction-limited requests retain the existing detached path. Both paths
use the same program registry, limits, and cache accounting.

The default debug run also exposed a pre-existing failure of the 50×
hierarchical Fibonacci test on this host. For a polynomial exactly equal to
`x^m (x² - x - 1)`, the remainder of `x^T` for `T >= m+2` is
`x^m (F_{T-m-1} + F_{T-m} x)`. This follows by induction from the quadratic
relation, including the zero-root transient. Reuse the existing fast doubling
routine for 256 through 2²⁰ steps when T fits the value bit budget. Each
intermediate Fibonacci number then fits too. Keep small powers through x^128
in the reusable v5 basis for shorter jumps. Preserve ordinary coefficient
reduction outside that range and check matrix and output budgets as before.

Repeated runs of `counter_machine.xd` exposed a regression in short delta
calls with 10 and 20 passes. For flat children without a local stop, reuse
the existing checked short evaluator when the state fits the 16 inline
slots, the values fit u64 and 9 through 32 passes cost at most 64 operations
in total. A transfer adds at most the largest coordinate to a target, so
128 bits suffice for this bounded work. Require room for that bound and
the corresponding square matrix. On u64 overflow the short evaluator
replays from the original input with exact naturals. Keep the existing
dispatch for tight budgets, other shapes and stop-sensitive calls.

## Consequences

The Rust port access change is source-visible. Existing Python scalar calls
and the pid-tree-v1 and .xd formats stay unchanged. Compare old disk images
in both directions, include narrow, wide, sparse and rejected cases, and
measure each workload separately. The period detector must stay out of hot
paths for unsupported cached plans. Query-local memory includes the results
the caller requests, including all distinct predicted values.
