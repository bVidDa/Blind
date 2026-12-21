# Operational Semantics (`SEMANTICS.md`)

This document is the single normative specification of program execution in Blind.

---

## 1. Machine State

A program of width $W \ge 1$ operates on a state vector $x \in \mathbb{N}^W$ of exact nonnegative integers (`Nat`).
A **pass** executes a body's items sequentially in order, mutating $x$ in place.

---

## 2. Ordinary Instructions

Let an ordinary instruction be `(sources, guards, targets)`:

1. Check guard condition: `all(x[g] > 0 for g in guards)`.
   - Notice guards are evaluated **at this instruction's exact cut** (after preceding instructions in the same pass, before this instruction mutates anything).
   - If any guard is `0`, the instruction is a **no-op**.
2. Compute transferred amount `amount`:
   - If `sources == (s0,)` (D0 / unary source): `amount = x[s0]`.
   - If `sources == (s0, s1)` (Delta / binary source): `amount = min(x[s0], x[s1])`.
3. Update state in place (roles are pairwise disjoint, so order between subtractions and additions does not alias):
   - For each `s in sources`: `x[s] -= amount` (for unary D0, `x[s0]` becomes `0`).
   - For each `d in targets`: `x[d] += amount`.

---

## 3. `CALL` Instructions

Let a `CALL` node be `Call(header=(timer, guard_opt, counter_opt), body)`:

1. Upon reaching the `CALL` instruction, read the initial pass budget:
   $$B = x[\text{timer}].$$
2. Initialize completed passes counter $k = 0$.
3. Loop while $k < B$:
   - If `guard_opt` is present and $x[\text{guard\_opt}] == 0$, **stop** the loop immediately (checked **before** pass 1 and **between** consecutive passes of `body`).
   - Execute one full pass of `body` on $x$.
   - Increment $k \leftarrow k + 1$.
4. Upon returning from the `CALL`:
   - `x[timer] -= k`
   - If `counter_opt` is present: `x[counter_opt] += k`.

**Scope guarantee:** By `pid-tree-v1`, `timer` and `counter_opt` are inaccessible throughout `body` and all its descendants. Thus `B` is strictly invariant while `body` runs, while `guard_opt` may be read or modified by `body`.

---

## 4. External Horizon `T` and `STOP` Semantics

- **`apply(x0, T)`**: Executes $T \in \mathbb{N}$ root passes starting from $x_0$, returning the final state $x_T$. (For $T = 0$, returns $x_0$.)
- **`evaluate(x0, T, stop_variable=v)`**:
  - Observes $x[v]$ **at entry ($t = 0$)** and **at the end of each root pass ($t = 1, 2, \dots, T$)**.
  - Intermediate zeros inside a root pass (or inside a `CALL` body) that become positive again before the root pass completes **do not** trigger `STOP`.
  - Returns `(state, steps_executed, first_zero)` where `steps_executed` is the first root frontier $t \in [0, T]$ with $x_t[v] == 0$, or `T` if $v$ stayed positive across all $0 \dots T$.
  - Every successful result contains the complete state at that frontier. If a coordinate exceeds the configured bit budget, evaluation reports a budget error. A projected STOP date can shorten the replay needed to recover the complete state.
- **`first_zero_until(x0, T, stop_variable=v)`** can use a projection that omits unrelated coordinates, even if those would exceed the bit budget during full evaluation. It returns a tri-valued `StopResult`:
  - `Found(t)` — exact earliest root frontier $t$ where $x_t[v] == 0$ (even if $t > T$, when already proven by the engine, though `evaluate` caps execution at $T$).
  - `UpTo(T)` — proven positive on all root frontiers $0 \dots T$, global status open.
  - `Never` — mathematically proven that $x_t[v] > 0$ for **all** $t \in \mathbb{N}$.

---

## 5. Preventive Resource Budgets

To protect the host from arithmetic blowup (e.g., repeated squaring or exponential towers):
- `BitBudget` enforces upper bounds on integer bit-length (`max_value_bits`), matrix cell counts (`max_matrix_cells`), and total matrix bits (`max_matrix_bits`) **before** allocating large buffers.
- `max_instructions` bounds AST materialization during `decode` and applies to each `Pool.analyze` request, including cache hits. Each ordinary instruction and each `CALL` header counts once.
- `max_ram_bytes` bounds retained memory inside `Pool`; LRU eviction discards cold entries while preserving correctness.

---

## 6. Native `FRACTRAN` Frontend Convention

The optional native `FRACTRAN -> MultiLocIts` frontend (`crates/blind-core/src/fractran.rs`) uses **unreduced fraction semantics**: each fraction `num / den` is stored directly as raw prime-exponent vectors without dividing by `gcd(num, den)`. Consequently, a fraction such as `4 / 2` requires `x_2 >= 1` to fire and halts when `x_2 = 0`, which intentionally differs from Conway/MathWorld's reduced-fraction convention whenever `gcd(num, den) > 1`. Duplicate prime exponents passed through `from_exps` / `try_from_exps` are checked against `u32::MAX` overflow instead of saturating.
