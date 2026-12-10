"""TIPL Molecular Chemistry Algebra & Bidirectional Nonlinear Synthesis (zero-float).

Provides 5 sound AST combinators (`compose_sequential`, `compose_parallel`,
`compose_guarded`, `compose_feedback`, `compose_call_loop`), the canonical
128-bit FNV-1a behavioral hash contract shared bit-for-bit with Rust
`BLNDSUCC`, the verified nonlinear synthesis library (`min`, `abs_diff`,
`max`, `divmod`, `mod`, `gcd`, `pow2_scale`), and `BidirectionalSynthesizer`.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from operator import index as op_index

from . import Call, Limits, Pool, decode, encode

__all__ = [
    "BidirectionalSynthesizer", "Molecule", "NONLINEAR_TARGETS",
    "behavioral_signature_hash", "canonical_behavioral_probes",
    "compose_call_loop", "compose_feedback", "compose_guarded",
    "compose_parallel", "compose_sequential", "compute_behavioral_hash",
    "synthesize_nonlinear",
]

_UNRESTRICTED_LIMITS = Limits()
_BEHAVIORAL_PRIMES = (2, 5, 3, 7, 11, 13, 17, 19)
_FNV1A_128_OFFSET = 0x6C62272E07BB014262B821756295C58D
_FNV1A_128_PRIME = 0x0000000001000000000000000000013B
_FNV1A_128_MASK = (1 << 128) - 1

NONLINEAR_TARGETS: tuple[str, ...] = ("min", "abs_diff", "max", "divmod", "mod", "gcd", "pow2_scale")
_TARGET_ALIASES: dict[str, str] = {
    "min": "min", "min(a,b)": "min", "abs_diff": "abs_diff", "absdiff": "abs_diff",
    "|a-b|": "abs_diff", "max": "max", "max(a,b)": "max", "divmod": "divmod",
    "divmod(a,b)": "divmod", "mod": "mod", "mod(a,b)": "mod", "rem": "mod",
    "gcd": "gcd", "gcd(a,b)": "gcd", "pow2_scale": "pow2_scale", "pow2": "pow2_scale",
    "2^k*a": "pow2_scale", "shl": "pow2_scale",
}


def _check_int(value: object, name: str, min_val: int = 0) -> int:
    if isinstance(value, bool):
        raise TypeError(f"{name} must be an integer, not bool")
    if (iv := op_index(value)) < min_val:
        raise ValueError(f"{name} must be >= {min_val}")
    return iv


def _next_unused(used: set[int], start: int = 0) -> int:
    v = start
    while v in used:
        v += 1
    used.add(v)
    return v


def _check_triple(
    raw: object, max_lens: tuple[int, int, int], blocked: frozenset[int], label: str,
) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    if not isinstance(raw, Sequence) or isinstance(raw, (str, bytes)) or len(raw) != 3:
        raise ValueError(f"{label} must be a 3-tuple")
    triple = tuple(tuple(sorted(_check_int(v, f"{label} var") for v in g)) for g in raw)
    if not (1 <= len(triple[0]) <= max_lens[0]) or len(triple[1]) > max_lens[1] or len(triple[2]) > max_lens[2]:
        raise ValueError(f"invalid {label} shape: {triple!r}")
    all_v = triple[0] + triple[1] + triple[2]
    if len(set(all_v)) != len(all_v) or blocked.intersection(all_v):
        raise ValueError(f"invalid {label} variables: {triple!r}")
    return triple  # type: ignore[return-value]


def _normalize_and_validate_tree(tree: Sequence[object], blocked: frozenset[int] = frozenset()) -> tuple:
    if isinstance(tree, Call) or not isinstance(tree, Sequence) or isinstance(tree, (str, bytes)):
        raise TypeError("program tree must be a non-empty sequence of AST nodes")
    if not tree:
        raise ValueError("program tree must be non-empty")
    return tuple(
        Call(hdr := _check_triple(n.header, (1, 1, 1), blocked, "Call header"),
             _normalize_and_validate_tree(n.body, blocked | frozenset(hdr[0] + hdr[2])))
        if isinstance(n, Call) else _check_triple(n, (2, 2, 2), blocked, "leaf")
        for n in tree
    )


def _iter_triples(tree: tuple) -> Iterator[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]:
    for node in tree:
        if isinstance(node, Call):
            yield node.header
            yield from _iter_triples(node.body)
        else:
            yield node


def _tree_vars(triples: Sequence[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]) -> list[int]:
    return list(dict.fromkeys(v for t in triples for g in t for v in g))


def _remap_tree(tree: tuple, mapping: Mapping[int, int]) -> tuple:
    return tuple(
        Call(tuple(tuple(sorted(mapping[v] for v in g)) for g in n.header), _remap_tree(n.body, mapping))
        if isinstance(n, Call) else tuple(tuple(sorted(mapping[v] for v in g)) for g in n)
        for n in tree
    )


def _normalize_var_seq(raw: int | Sequence[int], name: str, max_len: int | None = None) -> tuple[int, ...]:
    if isinstance(raw, bool):
        raise TypeError(f"{name} must be an integer or sequence of integers, not bool")
    if isinstance(raw, int):
        vals = (_check_int(raw, name),)
    elif isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        vals = tuple(_check_int(v, name) for v in raw)
    else:
        raise TypeError(f"{name} must be an integer or sequence of integers")
    uniq = tuple(sorted(set(vals)))
    if len(uniq) != len(vals):
        raise ValueError(f"{name} contains duplicate variable indices: {vals!r}")
    if max_len is not None and len(uniq) > max_len:
        raise ValueError(f"{name} accepts at most {max_len} variable(s), got {len(uniq)}")
    return uniq


# --- Exact Shared 128-bit Behavioral Hash Contract (bit-for-bit Rust parity) ---


def canonical_behavioral_probes(width: int) -> tuple[tuple[int, ...], ...]:
    """Return the 6 canonical behavioral probe vectors (`p=0..5`) for `width >= 1`."""
    w = _check_int(width, "width", 1)
    return (
        (1,) + (0,) * (w - 1),
        (0, 1) + (0,) * (w - 2) if w >= 2 else (2,),
        tuple(range(1, w + 1)),
        tuple(range(w, 0, -1)),
        (3,) + (2,) * (w - 1),
        tuple(_BEHAVIORAL_PRIMES[i % 8] for i in range(w)),
    )


def behavioral_signature_hash(
    width: int, outputs_by_probe_t: Sequence[tuple[int, int, Sequence[int]]],
) -> str:
    """Compute canonical 128-bit FNV-1a behavioral hash (32 lowercase hex chars)."""
    w = _check_int(width, "width", 1)
    by_pt: dict[tuple[int, int], tuple[int, ...]] = {}
    for entry in outputs_by_probe_t:
        if len(entry) != 3:
            raise ValueError("each entry must be (probe_index, steps_t, output_vec)")
        p, t = _check_int(entry[0], "probe index"), _check_int(entry[1], "steps t", 1)
        if p > 5 or t not in (1, 2):
            raise ValueError(f"expected probe in 0..5 and t in (1, 2), got (p={p}, t={t})")
        out = tuple(_check_int(v, "output value") for v in entry[2])
        if len(out) != w:
            raise ValueError(f"output length {len(out)} does not match width {w}")
        if (p, t) in by_pt:
            raise ValueError(f"duplicate (p={p}, t={t}) entry in behavioral signature")
        by_pt[(p, t)] = out
    if len(by_pt) != 12:
        raise ValueError(f"expected all 12 (p=0..5, t=1..2) entries, got {len(by_pt)}")
    payload = f"B1|w={w}|" + "".join(
        f"p={p}|t={t}|{','.join(str(v) for v in by_pt[(p, t)])};"
        for p in range(6) for t in (1, 2)
    )
    h = _FNV1A_128_OFFSET
    for b in payload.encode("ascii"):
        h = ((h ^ b) * _FNV1A_128_PRIME) & _FNV1A_128_MASK
    return f"{h:032x}"


def _eval_program_behavioral_hash(ap: object) -> str:
    w = _check_int(ap.width, "width", 1)  # type: ignore[attr-defined]
    rows = [
        (p, t, tuple(int(v) for v in ap.apply(probe, steps=t)))  # type: ignore[attr-defined]
        for p, probe in enumerate(canonical_behavioral_probes(w)) for t in (1, 2)
    ]
    return behavioral_signature_hash(w, rows)


def _with_analyzed(pid: int, limits: Limits, pool: Pool | None, fn: Callable[[object], object]) -> object:
    if pool is not None:
        return fn(pool.analyze(pid, limits=limits))
    with Pool() as tmp:
        return fn(tmp.analyze(pid, limits=limits))


def compute_behavioral_hash(
    prog_or_tree: object, limits: Limits | None = None, *, pool: Pool | None = None,
) -> str:
    """Compute exact 128-bit behavioral hash for a PID, `AnalyzedProgram`, `Molecule`, or AST."""
    if hasattr(prog_or_tree, "apply") and hasattr(prog_or_tree, "width"):
        return _eval_program_behavioral_hash(prog_or_tree)
    lim = _UNRESTRICTED_LIMITS if limits is None else limits
    if not isinstance(lim, Limits):
        raise TypeError("limits must be a Limits instance or None")
    if isinstance(prog_or_tree, Molecule):
        pid, lim = prog_or_tree.pid, prog_or_tree.limits
    elif isinstance(prog_or_tree, int) and not isinstance(prog_or_tree, bool):
        pid = _check_int(prog_or_tree, "pid", 1)
    else:
        pid, _ = encode(_normalize_and_validate_tree(prog_or_tree), limits=lim)  # type: ignore[arg-type]
    return str(_with_analyzed(pid, lim, pool, _eval_program_behavioral_hash))


# --- 5 Sound TIPL Molecular Combinators ---


def compose_sequential(
    tree_a: Sequence[object], tree_b: Sequence[object],
    wire_map: Mapping[int, int] | None = None, *, shared_vars: int = 1,
) -> tuple:
    """Compose `tree_a` followed sequentially by `tree_b` with strict injective wiring."""
    norm_a, norm_b = _normalize_and_validate_tree(tree_a), _normalize_and_validate_tree(tree_b)
    ta, tb = list(_iter_triples(norm_a)), list(_iter_triples(norm_b))
    vars_a, vars_b = _tree_vars(ta), _tree_vars(tb)
    used, mapping = set(vars_a), {}
    if wire_map is not None:
        for raw_src, raw_dst in wire_map.items():
            src, dst = _check_int(raw_src, "wire_map key"), _check_int(raw_dst, "wire_map value")
            mapping[src] = dst
            used.add(dst)
        if len(set(mapping.values())) != len(mapping):
            raise ValueError("wire_map must be injective")
    elif (k := _check_int(shared_vars, "shared_vars")) > 0:
        a_src = list(dict.fromkeys(v for t in ta for v in t[0]))
        a_tgt = list(dict.fromkeys(v for t in ta for v in t[2]))
        b_src = list(dict.fromkeys(v for t in tb for v in t[0]))
        for bv, av in zip(
            list(dict.fromkeys([*b_src, *vars_b]))[:k],
            list(dict.fromkeys([*reversed(a_tgt), *reversed(a_src), *vars_a]))[:k],
        ):
            mapping[bv] = av
    next_var = (max(used) + 1) if used else 0
    for vb in vars_b:
        if vb not in mapping:
            mapping[vb] = (next_var := _next_unused(used, next_var))
            next_var += 1
    return _normalize_and_validate_tree(norm_a + _remap_tree(norm_b, mapping))


def compose_parallel(tree_a: Sequence[object], tree_b: Sequence[object]) -> tuple:
    """Disjoint tensor product: shifts all registers in `tree_b` strictly above `tree_a`."""
    norm_a, norm_b = _normalize_and_validate_tree(tree_a), _normalize_and_validate_tree(tree_b)
    vars_a = _tree_vars(list(_iter_triples(norm_a)))
    vars_b = _tree_vars(list(_iter_triples(norm_b)))
    offset = (max(vars_a) + 1) if vars_a else 0
    return _normalize_and_validate_tree(norm_a + _remap_tree(norm_b, {v: v + offset for v in vars_b}))


def compose_guarded(tree: Sequence[object], guard_vars: int | Sequence[int]) -> tuple:
    """Attach read-only positive guard(s) `[if x_g > 0]` to every top-level op/Call header."""
    norm = _normalize_and_validate_tree(tree)
    g_add = _normalize_var_seq(guard_vars, "guard_vars", max_len=2)
    if not g_add:
        return norm
    g_set, out = set(g_add), []
    for node in norm:
        if isinstance(node, Call):
            timers, guards, counters = node.header
            if g_set.intersection(timers) or g_set.intersection(counters):
                raise ValueError(f"guard_vars {g_add} collides with Call controls {node.header!r}")
            merged = tuple(sorted(set(guards) | g_set))
            if len(merged) > 1:
                raise ValueError(f"Call header supports at most 1 guard variable, got {merged!r}")
            out.append(Call((timers, merged, counters), node.body))
        else:
            sources, guards, targets = node
            if g_set.intersection(sources) or g_set.intersection(targets):
                raise ValueError(f"guard_vars {g_add} collides with leaf sources/targets {node!r}")
            merged = tuple(sorted(set(guards) | g_set))
            if len(merged) > 2:
                raise ValueError(f"leaf instruction supports at most 2 guards, got {merged!r}")
            out.append((sources, merged, targets))
    return _normalize_and_validate_tree(tuple(out))


def compose_feedback(tree: Sequence[object], loopback_map: Mapping[int, int]) -> tuple:
    """Sound conservation/feedback rewiring routing specified outputs back into targets."""
    norm = _normalize_and_validate_tree(tree)
    if not isinstance(loopback_map, Mapping):
        raise TypeError("loopback_map must be a mapping of output_var -> target_var")
    if not loopback_map:
        return norm
    vars_tree = set(_tree_vars(list(_iter_triples(norm))))
    edges: dict[int, int] = {}
    for raw_src, raw_dst in loopback_map.items():
        src, dst = _check_int(raw_src, "loopback_map key"), _check_int(raw_dst, "loopback_map value")
        if src not in vars_tree:
            raise ValueError(f"loopback source variable {src} does not appear in tree")
        if src == dst:
            raise ValueError(f"self-loop {src} -> {dst} is invalid in TIPL feedback")
        edges[src] = dst
    if len(set(edges.values())) != len(edges):
        raise ValueError("loopback_map must be strictly injective")
    used, rem, ops = set(vars_tree) | set(edges.values()), dict(edges), []
    progressed = True
    while rem and progressed:
        progressed = False
        for src in sorted(list(rem)):
            if (dst := rem[src]) not in rem:
                ops.append(((src,), (), (dst,)))
                del rem[src]
                progressed = True
    while rem:
        start = min(rem)
        cycle, cur = [start], rem[start]
        while cur != start:
            cycle.append(cur)
            cur = rem[cur]
        tmp = _next_unused(used)
        ops.append(((cycle[-1],), (), (tmp,)))
        for idx in range(len(cycle) - 2, -1, -1):
            ops.append(((cycle[idx],), (), (cycle[idx + 1],)))
        ops.append(((tmp,), (), (cycle[0],)))
        for node in cycle:
            del rem[node]
    return _normalize_and_validate_tree(norm + tuple(ops))


def compose_call_loop(
    timer_var: int, body_tree: Sequence[object], *,
    timer_targets: int | Sequence[int] = (), guards: int | Sequence[int] = (),
    body_wire_map: Mapping[int, int] | None = None,
) -> tuple:
    """Construct a valid hierarchical `Call(((timer_var,), guards, timer_targets), body)`."""
    t_var = _check_int(timer_var, "timer_var")
    g_tup = _normalize_var_seq(guards, "guards", max_len=1)
    tgt_tup = _normalize_var_seq(timer_targets, "timer_targets", max_len=1)
    hdr_all = (t_var,) + g_tup + tgt_tup
    if len(set(hdr_all)) != len(hdr_all):
        raise ValueError(f"Call header variables must be pairwise distinct: {hdr_all!r}")
    norm_body = _normalize_and_validate_tree(body_tree)
    body_vars = _tree_vars(list(_iter_triples(norm_body)))
    blocked, mapping = {t_var, *tgt_tup}, {}
    if body_wire_map is not None:
        for raw_src, raw_dst in body_wire_map.items():
            src, dst = _check_int(raw_src, "body_wire_map key"), _check_int(raw_dst, "body_wire_map value")
            if dst in blocked:
                raise ValueError(f"body_wire_map target {dst} collides with blocked Call control {blocked}")
            mapping[src] = dst
        if len(set(mapping.values())) != len(mapping):
            raise ValueError("body_wire_map must be strictly injective")
        reserved = set(blocked) | set(g_tup) | set(mapping.values())
        for v in body_vars:
            if v not in mapping:
                mapping[v] = _next_unused(reserved) if v in reserved else (reserved.add(v) or v)
    else:
        reserved = set(body_vars) | blocked | set(g_tup)
        mapping = {v: (_next_unused(reserved) if v in blocked else v) for v in body_vars}
    return _normalize_and_validate_tree((Call(((t_var,), g_tup, tgt_tup), _remap_tree(norm_body, mapping)),))


# --- Molecule Dataclass & Verified Nonlinear Synthesis Library ---


@dataclass(frozen=True)
class Molecule:
    """Canonical verified TIPL molecule with exact I/O register contract."""

    name: str; pid: int; limits: Limits; tree: tuple; width: int; depth: int  # noqa: E702
    input_vars: tuple[int, ...]; output_vars: tuple[int, ...]; steps_spec: int; description: str  # noqa: E702

    def build_state(self, args: Sequence[int]) -> tuple[int, ...]:
        vals = tuple(_check_int(v, "input value") for v in args)
        if len(vals) == len(self.input_vars):
            state = [0] * self.width
            for var_idx, val in zip(self.input_vars, vals):
                state[var_idx] = val
            return tuple(state)
        if len(vals) == self.width:
            return vals
        raise ValueError(f"expected {len(self.input_vars)} inputs or width-{self.width} state, got {len(vals)}")

    def evaluate(self, args: Sequence[int], *, pool: Pool | None = None, steps: int | None = None) -> tuple[int, ...]:
        st, init = (self.steps_spec if steps is None else _check_int(steps, "steps")), self.build_state(args)
        out = _with_analyzed(self.pid, self.limits, pool, lambda ap: ap.apply(init, steps=st))  # type: ignore[attr-defined]
        return tuple(int(out[v]) for v in self.output_vars)  # type: ignore[index]

    def behavioral_hash(self, *, pool: Pool | None = None) -> str:
        return compute_behavioral_hash(self, pool=pool)

    def verify(
        self, oracle_fn: Callable[..., object], test_inputs: Sequence[Sequence[int]], *, pool: Pool | None = None,
    ) -> dict[str, object]:
        """Verify round-trip codec soundness and exact oracle agreement on `test_inputs`."""
        roundtrip_ok = decode(self.pid, limits=self.limits) == self.tree and encode(self.tree, limits=self.limits)[0] == self.pid

        def _run(ap: object) -> tuple[int, int, dict[str, object] | None]:
            passed, failed, cex = 0, 0, None
            for raw_inp in test_inputs:
                inp = tuple(_check_int(v, "test input") for v in raw_inp)
                got = tuple(int(ap.apply(self.build_state(inp), steps=self.steps_spec)[v]) for v in self.output_vars)  # type: ignore[attr-defined]
                exp_raw = oracle_fn(*inp)
                exp = tuple(_check_int(v, "expected output") for v in exp_raw) if isinstance(exp_raw, tuple) else (_check_int(exp_raw, "expected output"),)
                if got == exp:
                    passed += 1
                else:
                    failed += 1
                    cex = cex or {"input": inp, "expected": exp, "got": got}
            return passed, failed, cex

        passed, failed, counterexample = _with_analyzed(self.pid, self.limits, pool, _run)  # type: ignore[misc]
        return {
            "verified": roundtrip_ok and failed == 0 and passed == len(test_inputs),
            "roundtrip_ok": roundtrip_ok, "name": self.name, "pid": self.pid,
            "tested": len(test_inputs), "passed": passed, "failed": failed, "counterexample": counterexample,
        }

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name, "pid": self.pid, "width": self.width, "depth": self.depth,
            "input_vars": list(self.input_vars), "output_vars": list(self.output_vars),
            "steps_spec": self.steps_spec, "description": self.description,
        }


def _finalize_molecule(
    name: str, tree: Sequence[object], input_vars: tuple[int, ...], output_vars: tuple[int, ...],
    steps_spec: int, description: str, *, limits: Limits = _UNRESTRICTED_LIMITS, pool: Pool | None = None,
) -> Molecule:
    pid, var_map = encode(_normalize_and_validate_tree(tree), limits=limits)
    width, depth = _with_analyzed(pid, limits, pool, lambda ap: (int(ap.width), int(ap.depth)))  # type: ignore[attr-defined,misc]
    return Molecule(
        name, pid, limits, decode(pid, limits=limits), width, depth,
        tuple(int(var_map[v]) for v in input_vars), tuple(int(var_map[v]) for v in output_vars),
        steps_spec, description,
    )


def _build_euclid_sub_body() -> tuple:
    # Vars: 1=b, 3=rem, 5=r, 6=m, 7=m2. Guarded capture fires iff b_rem (var 1) > 0 (i.e. rem < b).
    delta_step, capture_r = (((1, 3), (), (6, 7)),), compose_guarded((((6,), (), (5,)),), 1)
    prefix = compose_sequential(
        compose_sequential(delta_step, capture_r, wire_map={6: 6, 1: 1, 5: 5}), (((6,), (), ()),), wire_map={6: 6},
    )
    return compose_feedback(prefix, {7: 1})


def _build_nonlinear_spec(key: str) -> tuple[tuple, tuple[int, ...], tuple[int, ...], str]:
    if key == "min":
        return ((((0, 1), (), (2,)),), (0, 1), (2,), "Exact delta-cancellation min(a, b) for all a, b >= 0 in t=1.")
    if key == "abs_diff":
        tree = compose_sequential((((0, 1), (), ()),), (((1,), (), (0,)),), wire_map={0: 0, 1: 1})
        return (tree, (0, 1), (0,), "Exact delta-remainder |a - b| for all a, b >= 0 in t=1.")
    if key == "max":
        tree = compose_sequential((((0, 1), (), (2,)),), (((0,), (), (2,)), ((1,), (), (2,))), wire_map={0: 0, 1: 1, 2: 2})
        return (tree, (0, 1), (2,), "Exact min(a, b) + |a - b| conservation max(a, b) for all a, b >= 0 in t=1.")
    if key == "mod":
        loop = compose_call_loop(2, _build_euclid_sub_body(), guards=(3,))
        tree = compose_sequential((((0,), (), (2, 3)),), loop, wire_map={1: 1, 2: 2, 3: 3, 5: 5, 6: 6, 7: 7})
        return (tree, (0, 1), (5,), "Self-sufficient CALL Euclidean modulo a % b for all a >= 0, b >= 1 in t=1.")
    if key == "divmod":
        euclid = compose_call_loop(2, _build_euclid_sub_body(), guards=(3,), timer_targets=(4,))
        st1 = compose_sequential((((0,), (), (2, 3)),), euclid, wire_map={1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6, 7: 7})
        signum = compose_call_loop(0, (((7,), (), ()),), guards=(7,), timer_targets=(6,))
        st2 = compose_sequential((((5,), (), (6, 7)), ((6,), (), (5, 0))), signum, wire_map={0: 0, 6: 6, 7: 7})
        st23 = compose_sequential(st2, (((4, 6), (), ()),), wire_map={4: 4, 6: 6})
        tree = compose_sequential(st1, st23, wire_map={0: 0, 4: 4, 5: 5, 6: 6, 7: 7})
        return (tree, (0, 1), (4, 5), "Self-sufficient CALL Euclidean divmod(a, b) for all a >= 0, b >= 1 in t=1.")
    if key == "gcd":
        step = compose_feedback(
            compose_sequential((((3, 4), (), (5,)),), (((4,), (), (3,)),), wire_map={3: 3, 4: 4}), {5: 4},
        )
        loop = compose_call_loop(2, step, guards=(4,))
        tree = compose_sequential((((0,), (), (2, 3)), ((1,), (), (2, 4))), loop, wire_map={2: 2, 3: 3, 4: 4, 5: 5})
        return (tree, (0, 1), (3,), "Self-sufficient CALL Euclidean mutual-subtraction gcd(a, b) for all a, b >= 0 in t=1.")
    dbl = compose_feedback(compose_sequential((((0,), (), (2, 3)),), (((2,), (), (3,)),), wire_map={2: 2, 3: 3}), {3: 0})
    return (compose_call_loop(1, dbl), (0, 1), (0,), "Exact CALL binary doubling (a << k) = 2^k * a for all a, k >= 0 in t=1.")


def synthesize_nonlinear(target_name: str, *, pool: Pool | None = None, limits: Limits = _UNRESTRICTED_LIMITS) -> Molecule:
    """Synthesize a verified canonical `pid-tree-v1` molecule for a named nonlinear target."""
    key = _TARGET_ALIASES.get(target_name.strip().lower().replace(" ", ""))
    if key is None:
        raise ValueError(f"unknown nonlinear target {target_name!r}; expected one of {NONLINEAR_TARGETS}")
    tree, in_v, out_v, desc = _build_nonlinear_spec(key)
    return _finalize_molecule(key, tree, in_v, out_v, 1, desc, limits=limits, pool=pool)


# --- BidirectionalSynthesizer (Meet-in-the-Middle + Duck-Typed SuccinctStore) ---


def _extract_succinct_pids(raw: object) -> tuple[int, ...]:
    if raw is None or isinstance(raw, bool):
        return ()
    if isinstance(raw, int):
        return (raw,) if raw >= 1 else ()
    if isinstance(raw, Mapping):
        if isinstance(raw.get("pids"), Sequence) and not isinstance(raw["pids"], (str, bytes)):
            return tuple(_check_int(x, "succinct pid", 1) for x in raw["pids"])
        for k in ("min_pid", "pid"):
            if raw.get(k) is not None:
                return (_check_int(raw[k], "succinct pid", 1),)
        return ()
    if isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        return tuple(_check_int(x, "succinct pid", 1) for x in raw)
    return ()


def _default_test_inputs(name: str) -> tuple[tuple[int, int], ...]:
    if name in ("divmod", "mod"):
        return ((0, 1), (0, 5), (1, 1), (2, 5), (5, 5), (17, 5), (25, 7), (144, 89))
    if name == "pow2_scale":
        return ((0, 0), (0, 5), (1, 0), (1, 8), (3, 10), (7, 4), (19, 6))
    return ((0, 0), (0, 5), (5, 0), (1, 1), (3, 5), (5, 3), (12, 18), (144, 89))


_DEFAULT_ORACLES: dict[str, Callable[[int, int], object]] = {
    "min": lambda a, b: min(a, b), "abs_diff": lambda a, b: abs(a - b), "max": lambda a, b: max(a, b),
    "divmod": lambda a, b: divmod(a, b), "mod": lambda a, b: a % b,
    "gcd": lambda a, b: math.gcd(a, b), "pow2_scale": lambda a, k: a << k,
}


class BidirectionalSynthesizer:
    """Meet-in-the-middle TIPL synthesizer combining `SuccinctStore`, frontier, & structural algebra."""

    def __init__(
        self, pool: Pool, *, succinct_store: object | None = None,
        limits: Limits | None = None, frontier_pids: Sequence[int] = (1, 2, 3, 4, 7, 8, 13, 19),
    ) -> None:
        self.pool, self.succinct_store = pool, succinct_store
        self.limits = _UNRESTRICTED_LIMITS if limits is None else limits
        if not isinstance(self.limits, Limits):
            raise TypeError("limits must be a Limits instance or None")
        self._frontier_by_hash: dict[str, Molecule] = {}
        self._nonlinear: dict[str, Molecule] = {}
        self._build_frontier(frontier_pids)

    def _index_molecule(self, mol: Molecule) -> None:
        try:
            bh = mol.behavioral_hash(pool=self.pool)
        except Exception:
            return
        if (cur := self._frontier_by_hash.get(bh)) is None or mol.pid < cur.pid:
            self._frontier_by_hash[bh] = mol

    def _full_molecule(self, label: str, pid: int, desc: str) -> Molecule:
        ap = self.pool.analyze(pid, limits=self.limits)
        w = int(ap.width)
        return Molecule(label, pid, self.limits, decode(pid, limits=self.limits), w, int(ap.depth), tuple(range(w)), tuple(range(w)), 1, desc)

    def _index_tree(self, label: str, tree: tuple, desc: str) -> None:
        try:
            pid, _ = encode(tree, limits=self.limits)
            self._index_molecule(self._full_molecule(label, pid, desc))
        except Exception:
            return

    def _build_frontier(self, frontier_pids: Sequence[int]) -> None:
        for name in NONLINEAR_TARGETS:
            self._nonlinear[name] = (mol := synthesize_nonlinear(name, pool=self.pool, limits=self.limits))
            self._index_molecule(mol)
        atoms: list[tuple[int, tuple]] = []
        for raw_pid in frontier_pids:
            pid = _check_int(raw_pid, "frontier pid", 1)
            try:
                mol = self._full_molecule(f"atom_{pid}", pid, f"Base TIPL atom PID {pid}.")
            except Exception:
                continue
            self._index_molecule(mol)
            atoms.append((pid, mol.tree))
        for idx, (pa, ta) in enumerate(atoms[:5]):
            for pb, tb in atoms[:5]:
                if pa != pb:
                    self._index_tree(f"seq_{pa}_{pb}", compose_sequential(ta, tb), f"Sequential {pa}->{pb}.")
                    self._index_tree(f"par_{pa}_{pb}", compose_parallel(ta, tb), f"Parallel {pa}||{pb}.")
            if idx < 3:
                self._index_tree(f"loop_{pa}", compose_call_loop(0, ta), f"CALL loop over PID {pa}.")

    @property
    def frontier_size(self) -> int:
        return len(self._frontier_by_hash)

    def lookup_behavioral_hash(self, behavioral_hash: str) -> dict[str, object] | None:
        """Query optional `SuccinctStore` in O(1), falling back to the molecular frontier."""
        bhash = behavioral_hash.strip().lower()
        if self.succinct_store is not None and hasattr(self.succinct_store, "lookup_hash"):
            raw = self.succinct_store.lookup_hash(bhash)  # type: ignore[attr-defined]
            if (pids := _extract_succinct_pids(raw)):
                pid = min(pids)
                mol = self._full_molecule(f"succinct_{pid}", pid, f"O(1) SuccinctStore recall for {bhash}.")
                res: dict[str, object] = {"method": "succinct_store", "behavioral_hash": bhash, "pid": pid, "pids": pids, "molecule": mol}
                if isinstance(raw, Mapping):
                    res["succinct_entry"] = dict(raw)
                return res
        if (hit := self._frontier_by_hash.get(bhash)) is not None:
            return {"method": "molecular_frontier", "behavioral_hash": bhash, "pid": hit.pid, "pids": (hit.pid,), "molecule": hit}
        return None

    def _hash_state_oracle(self, oracle_fn: Callable[..., object], width: int) -> str | None:
        rows: list[tuple[int, int, tuple[int, ...]]] = []
        try:
            for p, probe in enumerate(canonical_behavioral_probes(width)):
                o1 = oracle_fn(probe)
                v1 = tuple(_check_int(x, "oracle output") for x in o1) if isinstance(o1, Sequence) and len(o1) == width else None
                if v1 is None:
                    return None
                o2 = oracle_fn(v1)
                v2 = tuple(_check_int(x, "oracle output") for x in o2) if isinstance(o2, Sequence) and len(o2) == width else None
                if v2 is None:
                    return None
                rows.extend(((p, 1, v1), (p, 2, v2)))
            return behavioral_signature_hash(width, rows)
        except Exception:
            return None

    def synthesize(
        self, target: str | Callable[..., object], *,
        test_inputs: Sequence[Sequence[int]] | None = None,
        width: int | None = None, behavioral_hash: str | None = None,
    ) -> dict[str, object] | None:
        """Synthesize a verified TIPL molecule by name, behavioral hash, or oracle spec."""
        if behavioral_hash is not None and (hit := self.lookup_behavioral_hash(behavioral_hash)) is not None:
            return hit
        if isinstance(target, str):
            mol = synthesize_nonlinear(target, pool=self.pool, limits=self.limits)
            ver = mol.verify(_DEFAULT_ORACLES[mol.name], _default_test_inputs(mol.name) if test_inputs is None else test_inputs, pool=self.pool)
            return {"method": "structural_nonlinear", "molecule": mol, "pid": mol.pid, "behavioral_hash": mol.behavioral_hash(pool=self.pool), "verification": ver}
        if not callable(target):
            raise TypeError("target must be a nonlinear target name or callable oracle")
        if width is not None and (bhash := self._hash_state_oracle(target, _check_int(width, "width", 1))) is not None:
            if (hit := self.lookup_behavioral_hash(bhash)) is not None:
                return hit
        if not test_inputs:
            return None
        sample_in = tuple(_check_int(v, "test input") for v in test_inputs[0])
        sample_out = target(*sample_in)
        in_arity, out_arity = len(sample_in), (len(sample_out) if isinstance(sample_out, tuple) else 1)
        for method, pool_mols in (
            ("structural_nonlinear", list(self._nonlinear.values())),
            ("molecular_frontier", sorted(self._frontier_by_hash.values(), key=lambda m: m.pid)),
        ):
            for mol in pool_mols:
                if len(mol.input_vars) == in_arity and len(mol.output_vars) == out_arity:
                    if (ver := mol.verify(target, test_inputs, pool=self.pool))["verified"]:
                        return {"method": method, "molecule": mol, "pid": mol.pid, "behavioral_hash": mol.behavioral_hash(pool=self.pool), "verification": ver}
        return None
