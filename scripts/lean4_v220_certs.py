"""Wave 68 (Blind v2.2.0) Lean 4.36.0 live-kernel certificate corpus additions (8 theorems -> 110 total).

Adds:
- 4 Hierarchical `CALL` `InfiniteRay` certificates (`PID 19` at `(0,0)`, `PID 20` at `(0,1,0)`,
  `PID 21` at `(0,3,0)`, `PID 41` at `(0,0,0)`), each proving both `evalCall (witness k) = target`
  AND injectivity `witness k1 = witness k2 -> k1 = k2` (infinitely many distinct predecessors).
- 1 Hierarchical `CALL` `Finite(1)` backward-uniqueness certificate (`PID 19` at `(0,1)` proving
  `∀ x0 x1, evalCall [x0, x1] = [0, 1] -> x0 = 0 ∧ x1 = 1`).
- 1 Multi-item depth-1 `CALL` (`FlatBlock` prefix + `CallNode` + `FlatBlock` suffix) `InfiniteRay`
  certificate proving `evalRegion (witness k) = target` AND injectivity.
- 2 Real-PID Axiom 18 `BackwardBasinSaturation` certificates (`PID 28` and `PID 38`).

Zero `axiom`, zero `sorry`, zero `admit`, zero Mathlib, zero `native_decide`.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import blind_tipl as ba

_LEAN_PID19_RAY = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: PID 19 Hierarchical CALL InfiniteRay
-- PID 19 = Call(header=((0,), (), ()), body=(((1,), (), ()),)) at target [0, 0]
namespace BlindV220Pid19Ray

set_option linter.unusedVariables false

def target : List Nat := [0, 0]

def witness (k : Nat) : List Nat := [k + 1, 0]

def evalOp0 : List Nat → List Nat
  | [x0, x1] => [x0, 0]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp0 st

def iterBody : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => iterBody n (stepBody st)

def evalCall : List Nat → List Nat
  | [x0, x1] =>
    if x0 > 0 then
      match iterBody x0 [x0, x1] with
      | [y0, y1] => [y0 - x0, y1]
      | st => st
    else
      [x0, x1]
  | st => st

private theorem iterBody_zero (n tv : Nat) :
    iterBody n [tv, 0] = [tv, 0] := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [iterBody, stepBody, evalOp0]
    exact ih

theorem pid19_infinite_family (k b : Nat) : evalCall [k + 1, b] = target := by
  simp only [evalCall, target]
  split
  case isFalse => omega
  have hiter : iterBody (k + 1) [k + 1, b] = [k + 1, 0] := by
    simp only [iterBody, stepBody, evalOp0]
    exact iterBody_zero k (k + 1)
  rw [hiter]
  dsimp only
  simp only [List.cons.injEq]
  repeat (first | constructor | omega)

theorem pid19_infinite_predecessors (k : Nat) : evalCall (witness k) = target :=
  pid19_infinite_family k 0

theorem pid19_infinite_predecessors_injective
    (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by
  simp only [witness, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, _⟩
  omega

end BlindV220Pid19Ray
"""

_LEAN_PID20_RAY = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: PID 20 Guarded CALL InfiniteRay
-- PID 20 = Call(header=((0,), (1,), ()), body=(((2,), (), ()),)) at target [0, 1, 0]
namespace BlindV220Pid20Ray

set_option linter.unusedVariables false

def target : List Nat := [0, 1, 0]

def witness (k : Nat) : List Nat := [k + 1, 1, 0]

def evalOp0 : List Nat → List Nat
  | [x0, x1, x2] => [x0, x1, 0]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp0 st

def iterBody : Nat → Nat → List Nat → List Nat × Nat
  | 0, done, st => (st, done)
  | n + 1, done, st =>
    match st with
    | [x0, x1, x2] =>
      if x1 > 0 then
        iterBody n (done + 1) (stepBody [x0, x1, x2])
      else
        ([x0, x1, x2], done)
    | _ => (st, done)

def evalCall : List Nat → List Nat
  | [x0, x1, x2] =>
    if x0 > 0 ∧ x1 > 0 then
      match iterBody x0 0 [x0, x1, x2] with
      | ([y0, y1, y2], done) => [y0 - done, y1, y2]
      | (st, _) => st
    else
      [x0, x1, x2]
  | st => st

private theorem iterBody_fixed (n done tv : Nat) :
    iterBody n done [tv, 1, 0] = ([tv, 1, 0], done + n) := by
  induction n generalizing done with
  | zero => simp [iterBody]
  | succ m ih =>
    simp only [iterBody, stepBody, evalOp0]
    split
    case isFalse => omega
    rw [ih (done + 1)]
    congr 1
    omega

theorem pid20_infinite_predecessors (k : Nat) : evalCall (witness k) = target := by
  simp only [evalCall, witness, target]
  split
  case isFalse => omega
  have hiter := iterBody_fixed (k + 1) 0 (k + 1)
  rw [hiter]
  dsimp only
  simp only [List.cons.injEq]
  repeat (first | constructor | omega)

theorem pid20_infinite_predecessors_injective
    (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by
  simp only [witness, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, _, _⟩
  omega

end BlindV220Pid20Ray
"""

_LEAN_PID21_RAY = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: PID 21 Counter-Bounded CALL Body Sink Ray
-- PID 21 = Call(header=((0,), (), (1,)), body=(((2,), (), ()),)) at target [0, 3, 0]
namespace BlindV220Pid21Ray

set_option linter.unusedVariables false

def target : List Nat := [0, 3, 0]

def witness (k : Nat) : List Nat := [1, 2, k]

def evalOp0 : List Nat → List Nat
  | [x0, x1, x2] => [x0, x1, 0]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp0 st

def iterBody : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => iterBody n (stepBody st)

def evalCall : List Nat → List Nat
  | [x0, x1, x2] =>
    if x0 > 0 then
      match iterBody x0 [x0, x1, x2] with
      | [y0, y1, y2] => [y0 - x0, y1 + x0, y2]
      | st => st
    else
      [x0, x1, x2]
  | st => st

theorem pid21_infinite_predecessors (k : Nat) : evalCall (witness k) = target := by
  simp [evalCall, witness, target, iterBody, stepBody, evalOp0]

theorem pid21_infinite_predecessors_injective
    (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by
  simp only [witness, List.cons.injEq, and_true] at h
  rcases h with ⟨_, _, h2⟩
  omega

end BlindV220Pid21Ray
"""

_LEAN_PID41_RAY = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: PID 41 Delta-Body CALL InfiniteRay
-- PID 41 = Call(header=((0,), (), ()), body=(((1, 2), (), ()),)) at target [0, 0, 0]
namespace BlindV220Pid41Ray

set_option linter.unusedVariables false

def target : List Nat := [0, 0, 0]

def witness (k : Nat) : List Nat := [1, k, k]

def evalOp0 : List Nat → List Nat
  | [x0, x1, x2] =>
    if x1 ≤ x2 then
      [x0, 0, x2 - x1]
    else
      [x0, x1 - x2, 0]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp0 st

def iterBody : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => iterBody n (stepBody st)

def evalCall : List Nat → List Nat
  | [x0, x1, x2] =>
    if x0 > 0 then
      match iterBody x0 [x0, x1, x2] with
      | [y0, y1, y2] => [y0 - x0, y1, y2]
      | st => st
    else
      [x0, x1, x2]
  | st => st

theorem pid41_infinite_predecessors (k : Nat) : evalCall (witness k) = target := by
  simp only [evalCall, witness, target]
  split
  case isFalse => omega
  have hstep : stepBody [1, k, k] = [1, 0, 0] := by
    simp only [stepBody, evalOp0]
    split
    case isFalse => omega
    simp only [List.cons.injEq]
    repeat (first | constructor | omega)
  simp only [iterBody, hstep]

theorem pid41_infinite_predecessors_injective
    (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by
  simp only [witness, List.cons.injEq, and_true] at h
  rcases h with ⟨_, h1, _⟩
  omega

end BlindV220Pid41Ray
"""

_LEAN_PID19_FINITE1 = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: PID 19 Finite(1) Backward Uniqueness at [0, 1]
-- Proves ∀ x0 x1 : Nat, evalCall [x0, x1] = [0, 1] → x0 = 0 ∧ x1 = 1
namespace BlindV220Pid19Finite1

set_option linter.unusedVariables false

def evalOp0 : List Nat → List Nat
  | [x0, x1] => [x0, 0]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp0 st

def iterBody : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => iterBody n (stepBody st)

def evalCall : List Nat → List Nat
  | [x0, x1] =>
    if x0 > 0 then
      match iterBody x0 [x0, x1] with
      | [y0, y1] => [y0 - x0, y1]
      | st => st
    else
      [x0, x1]
  | st => st

private theorem iterBody_zero (n tv : Nat) :
    iterBody n [tv, 0] = [tv, 0] := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [iterBody, stepBody, evalOp0]
    exact ih

theorem pid19_finite_unique (x0 x1 : Nat) (h : evalCall [x0, x1] = [0, 1]) :
    x0 = 0 ∧ x1 = 1 := by
  cases x0 with
  | zero =>
    simp only [evalCall] at h
    split at h
    case isTrue => omega
    simp only [List.cons.injEq, and_true] at h
    rcases h with ⟨_, h1⟩
    exact ⟨rfl, h1⟩
  | succ n =>
    simp only [evalCall] at h
    split at h
    case isFalse => omega
    have hiter : iterBody (n + 1) [n + 1, x1] = [n + 1, 0] := by
      simp only [iterBody, stepBody, evalOp0]
      exact iterBody_zero n (n + 1)
    rw [hiter] at h
    dsimp only at h
    simp only [List.cons.injEq, and_true] at h
    omega

end BlindV220Pid19Finite1
"""

_LEAN_PREFIX_CALL_SUFFIX = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: Multi-Item Prefix + CALL + Suffix InfiniteRay
-- Region: (2 || 3); Call((0 || ), [(1 || )]); (3 || 4) at target [0, 0, 0, 0, 5]
namespace BlindV220PrefixCallSuffix

set_option linter.unusedVariables false

def target : List Nat := [0, 0, 0, 0, 5]

def witness (k : Nat) : List Nat := [k + 1, 0, 0, 0, 5]

def evalOp0 : List Nat → List Nat
  | [x0, x1, x2, x3, x4] => [x0, x1, 0, x3 + x2, x4]
  | st => st

def evalOp1 : List Nat → List Nat
  | [x0, x1, x2, x3, x4] => [x0, 0, x2, x3, x4]
  | st => st

def evalOp2 : List Nat → List Nat
  | [x0, x1, x2, x3, x4] => [x0, x1, x2, 0, x4 + x3]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp1 st

def iterBody : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => iterBody n (stepBody st)

def evalCall : List Nat → List Nat
  | [x0, x1, x2, x3, x4] =>
    if x0 > 0 then
      match iterBody x0 [x0, x1, x2, x3, x4] with
      | [y0, y1, y2, y3, y4] => [y0 - x0, y1, y2, y3, y4]
      | st => st
    else
      [x0, x1, x2, x3, x4]
  | st => st

def evalRegion (st : List Nat) : List Nat :=
  evalOp2 (evalCall (evalOp0 st))

private theorem iterBody_fixed (n tv : Nat) :
    iterBody n [tv, 0, 0, 0, 5] = [tv, 0, 0, 0, 5] := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [iterBody, stepBody, evalOp1]
    exact ih

theorem prefix_call_suffix_infinite_ray (k : Nat) : evalRegion (witness k) = target := by
  simp only [evalRegion, witness, target, evalOp0, evalCall]
  split
  case isFalse => omega
  have hiter := iterBody_fixed (k + 1) (k + 1)
  rw [hiter]
  dsimp only
  simp only [evalOp2, List.cons.injEq]
  repeat (first | constructor | omega)

theorem prefix_call_suffix_injective
    (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by
  simp only [witness, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, _, _, _, _⟩
  omega

end BlindV220PrefixCallSuffix
"""


def _basin_case(
    case_cls: Callable[..., Any],
    name: str,
    pid: int,
    initial: list[int],
    *,
    quick: bool = False,
) -> Any:
    rep = ba.backward_basin_prove(pid, initial, stop_variable=0, lean4=True, smt2=False)
    if (
        not rep.get("proven")
        or rep.get("axiom") != "BackwardBasinSaturation"
        or not rep.get("lean4")
    ):
        raise RuntimeError(f"backward_basin_prove failed for {name} (PID {pid}): {rep}")
    return case_cls(
        name=name,
        family="BackwardBasinSaturation::RealPID",
        lean_src=rep["lean4"],
        quick=quick,
    )


def build_v220_cases(
    case_cls: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate 8 Wave 68 (Blind v2.2.0) Lean 4.36.0 certificates (or 2 fast certs in `--quick`)."""
    cases: list[Any] = [
        case_cls(
            name="w68_hier_past_pid19_ray",
            family="HierPast::InfiniteRay",
            lean_src=_LEAN_PID19_RAY,
            quick=True,
        ),
        case_cls(
            name="w68_hier_past_pid21_ray",
            family="HierPast::InfiniteRay",
            lean_src=_LEAN_PID21_RAY,
            quick=True,
        ),
    ]
    if quick:
        return cases

    cases.extend(
        [
            case_cls(
                name="w68_hier_past_pid20_ray",
                family="HierPast::InfiniteRay",
                lean_src=_LEAN_PID20_RAY,
            ),
            case_cls(
                name="w68_hier_past_pid41_ray",
                family="HierPast::InfiniteRay",
                lean_src=_LEAN_PID41_RAY,
            ),
            case_cls(
                name="w68_hier_past_pid19_finite1",
                family="HierPast::FiniteExact",
                lean_src=_LEAN_PID19_FINITE1,
            ),
            case_cls(
                name="w68_hier_past_prefix_call_suffix",
                family="HierPast::MultiItemRay",
                lean_src=_LEAN_PREFIX_CALL_SUFFIX,
            ),
            _basin_case(case_cls, "w68_basin_pid28", 28, [13, 11, 9, 7, 5]),
            _basin_case(case_cls, "w68_basin_pid38", 38, [13, 11, 9, 7]),
        ]
    )
    return cases
