# 0018. Reuse verified transitions within one synthesis batch

## Context

A PID is meaningful in its encoding language. Related sequences can share a D0 transition
while having different seeds, output coordinates and coefficients. A matching prefix
alone cannot justify substituting one program for another.

## Decision

Expose an explicit Rust batch operation and thin Python bindings. Keep the existing
one-sequence API independent of batch state. Apply the same inference, order limits
and precedence to each input. Only reuse compilation of small square D0 matrices,
after checking the entire matrix and operation limit. A hash can only filter candidates
or choose a slot to evict. Check decoded flat, unguarded, delta-free code on every
unit vector, including zeroed auxiliary coordinates. By linearity this proves the
transition for natural inputs with the specified initial auxiliaries. Rebuild the
encoded state and verify every prefix literally even on a hit. Discard a failed hit
and retry ordinary compilation.

Allow four entries and at most 8192 estimated retained bytes per batch. Count reserved
slots, inline matrix coefficients, PID, index map and IR storage. Exclude allocator
overhead, inputs, outputs and working temporaries. Skip retention when space is
insufficient. Never persist entries or share them across calls. No changes to the
Pool, codec, evaluator, proof rules or SQLite schema.

For consecutive observations of a single program, jump to the first requested
horizon and advance from the complete state. Keep isolated jumps and STOP queries
separate. At the PyO3 boundary, borrow immutable tuple items, fill the caller's
state buffer directly and convert natural numbers straight into the output tuple.
This avoids building a second vector of Python objects for every pass. The
existing conversion functions still handle integers above 64 bits. Reuse the
existing SequenceAtlas explicitly for repeated queries over one fixed range
and language.

## Consequences

Batch callers choose related inputs and pay for batch conversion and temporary
storage. Independent queries can continue using scalar synthesis. Compare complete
descriptors, hidden predictions, failures, distinct matrices and North Star timings
before accepting the change.
