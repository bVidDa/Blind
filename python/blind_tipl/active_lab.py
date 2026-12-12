"""Compositional Atom Synthesis & Exact Solomonoff Active Scientist for Blind v1.3.0.

All Solomonoff weights, posteriors, and optimal experiment design Gini-entropy split
scores use exact `fractions.Fraction` / integer arithmetic (zero floats).
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction

from . import AnalyzedProgram, Call, Limits, Pool, SequenceAtlas, decode, encode, synthesize_sequence
from .chemistry import (
    BidirectionalSynthesizer,
    Molecule,
    _check_int,
    _extract_succinct_pids,
    _iter_triples,
    _next_unused,
    _normalize_and_validate_tree,
    _remap_tree,
    _tree_vars,
    behavioral_signature_hash,
    compose_call_loop,
    compose_feedback,
    compose_guarded,
    compose_parallel,
    compose_sequential,
    compute_behavioral_hash,
    synthesize_nonlinear,
)
from .search import _dyadic_from_pid, _dyadic_parts, _fraction_to_decimal, _pad_input

__all__ = [
    "ActiveScientist", "BidirectionalSynthesizer", "ComposedMolecule", "Hypothesis",
    "IrreducibleAtom", "Molecule", "behavioral_signature_hash", "build_compositional_library",
    "compose_call_loop", "compose_call_nested", "compose_feedback", "compose_guarded",
    "compose_parallel", "compose_sequential", "compute_behavioral_hash",
    "extract_irreducible_atoms", "synthesize_nonlinear", "to_json_safe",
]

_L0_LIMITS = Limits(max_depth=0)
_D0_LIMITS = Limits(max_deltas=0)
_UNRESTRICTED_LIMITS = Limits()
_SYNTHESIS_LIMITS = {
    "d0": _D0_LIMITS, "l0": _L0_LIMITS,
    "canonical": _UNRESTRICTED_LIMITS, "full": _UNRESTRICTED_LIMITS,
}
_GROWTH_BASE = {"Zero": 0, "Constant": 1, "BoundedFinite": 2, "Affine": 4, "Unknown": 6, "Exponential": 7}


def _format_tag(raw: object) -> str:
    if isinstance(raw, Mapping) and len(raw) == 1:
        k, v = next(iter(raw.items()))
        return f"{k}({v})"
    return raw if isinstance(raw, str) else str(raw)


def _growth_rank(label: str) -> tuple[int, int]:
    if label in _GROWTH_BASE:
        return (_GROWTH_BASE[label], 0)
    if label.startswith("Periodic(") and label.endswith(")"):
        return (3, int(label[9:-1]))
    return (5, int(label[11:-1])) if label.startswith("Polynomial(") and label.endswith(")") else (6, 0)


def _dominant_growth_law(components: Sequence[Mapping[str, object]]) -> tuple[str, tuple[str, ...]]:
    laws = tuple(_format_tag(c.get("growth_law", "Unknown")) for c in components)
    return (max(laws, key=_growth_rank), laws) if laws else ("Unknown", ())


def _is_scc_connected(components: Sequence[Mapping[str, object]]) -> bool:
    if not components:
        return False
    adj: dict[int, set[int]] = {int(c["scc_id"]): set() for c in components}
    for c in components:
        u = int(c["scc_id"])
        for v in (int(nb) for nb in (*c.get("upstream_sccs", ()), *c.get("downstream_sccs", ())) if int(nb) in adj):
            adj[u].add(v)
            adj[v].add(u)
    seen, stack = set(), [int(components[0]["scc_id"])]
    while stack:
        if (cur := stack.pop()) not in seen:
            seen.add(cur)
            stack.extend(adj[cur] - seen)
    return len(seen) == len(components)


def _limits_key(lim: Limits) -> tuple[int | None, int | None, int | None, int | None]:
    return (lim.max_depth, lim.max_deltas, lim.max_variables, lim.max_children)


def to_json_safe(obj: object) -> object:
    """Recursively convert `Fraction`, `Limits`, and tuples into JSON-serializable values."""
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}"
    if isinstance(obj, Limits):
        return {"max_depth": obj.max_depth, "max_deltas": obj.max_deltas, "max_variables": obj.max_variables, "max_children": obj.max_children}
    if isinstance(obj, Mapping):
        return {str(k): to_json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [to_json_safe(v) for v in obj]
    return obj


@dataclass(frozen=True)
class IrreducibleAtom:
    """Canonical irreducible behavioral atom deduplicated by `quotient_hash`."""
    quotient_hash: str; min_pid: int; canonical_pid: int; pid_count: int; weight: Fraction  # noqa: E702
    width: int; depth: int; op_count: int; scc_count: int; growth_law: str  # noqa: E702
    component_growth_laws: tuple[str, ...]; minimal_sublanguage: str; tree: tuple; ir_hash: str = ""  # noqa: E702
    @property
    def is_single_scc(self) -> bool: return self.scc_count == 1
    @property
    def weight_mantissa(self) -> int: return _dyadic_parts(self.weight)[0]
    @property
    def weight_exp_shift(self) -> int: return _dyadic_parts(self.weight)[1]
    def to_dict(self) -> dict[str, object]:
        return {
            "quotient_hash": self.quotient_hash, "min_pid": self.min_pid, "canonical_pid": self.canonical_pid,
            "pid_count": self.pid_count, "weight_fraction": f"{self.weight.numerator}/{self.weight.denominator}",
            "weight_mantissa": self.weight_mantissa, "weight_exp_shift": self.weight_exp_shift,
            "width": self.width, "depth": self.depth, "op_count": self.op_count, "scc_count": self.scc_count,
            "is_single_scc": self.is_single_scc, "growth_law": self.growth_law,
            "component_growth_laws": list(self.component_growth_laws),
            "minimal_sublanguage": self.minimal_sublanguage, "ir_hash": self.ir_hash,
        }


@dataclass(frozen=True)
class ComposedMolecule:
    """Synthesized multi-step or `CALL`-nested molecule built from irreducible atoms."""
    pid: int; quotient_hash: str; kind: str; parent_pids: tuple[int, ...]; tree: tuple  # noqa: E702
    width: int; depth: int; op_count: int; growth_law: str; minimal_sublanguage: str  # noqa: E702
    weight: Fraction; limits: Limits; analyzed: object  # noqa: E702
    @property
    def bit_length(self) -> int: return max(1, int(self.pid).bit_length())
    def to_dict(self) -> dict[str, object]:
        return {
            "pid": self.pid, "bit_length": self.bit_length, "quotient_hash": self.quotient_hash,
            "kind": self.kind, "parent_pids": list(self.parent_pids), "width": self.width,
            "depth": self.depth, "op_count": self.op_count, "growth_law": self.growth_law,
            "minimal_sublanguage": self.minimal_sublanguage,
            "weight_fraction": f"{self.weight.numerator}/{self.weight.denominator}",
        }


@dataclass
class Hypothesis:
    """One semantic equivalence class tracked by `ActiveScientist`."""
    quotient_hash: str; min_pid: int; pid_count: int; weight: Fraction; width: int; depth: int  # noqa: E702
    limits: Limits; analyzed: object; source: str = "atlas"; growth_law: str = "Unknown"; minimal_sublanguage: str = "Unknown"  # noqa: E702


def extract_irreducible_atoms(
    pool: Pool, start: int = 1, count: int = 4000, *,
    limits: Limits = _L0_LIMITS, max_width: int = 4, single_scc_only: bool = False,
) -> list[IrreducibleAtom]:
    """Extract connected, non-trivial behavioral atoms deduplicated by `quotient_hash`."""
    start_i, count_i, max_w = _check_int(start, "start", 1), _check_int(count, "count"), _check_int(max_width, "max_width", 1)
    if not isinstance(limits, Limits):
        raise TypeError("limits must be a Limits instance")
    buckets: dict[str, list[object]] = {}
    for pid in range(start_i, start_i + count_i):
        try:
            cert = pool.inspect(pid, limits=limits)
        except Exception:
            continue
        comps = cert["components"]
        if int(cert["width"]) > max_w or int(cert["op_count"]) <= 0:
            continue
        if (single_scc_only and len(comps) != 1) or not _is_scc_connected(comps):
            continue
        dom_law, comp_laws = _dominant_growth_law(comps)
        if all(law == "Zero" for law in comp_laws):
            continue
        qh, w = str(cert["quotient_hash"]), _dyadic_from_pid(pid)
        entry = buckets.get(qh)
        if entry is None:
            buckets[qh] = [pid, 1, w, cert, dom_law, comp_laws]
        else:
            entry[1], entry[2] = int(entry[1]) + 1, entry[2] + w  # type: ignore[operator]
            if pid < int(entry[0]):
                entry[0], entry[3], entry[4], entry[5] = pid, cert, dom_law, comp_laws
    atoms = [
        IrreducibleAtom(
            qh, mp := int(mp0), int(c["canonical_pid"]), int(cnt), wt, int(c["width"]), int(c["depth"]),  # type: ignore[arg-type,index]
            int(c["op_count"]), len(c["components"]), str(law), laws, _format_tag(c["minimal_sublanguage"]),  # type: ignore[arg-type,index]
            decode(mp, limits=limits), str(c["ir_hash"]),  # type: ignore[index]
        )
        for qh, (mp0, cnt, wt, c, law, laws) in buckets.items()
    ]
    atoms.sort(key=lambda a: (-a.weight, -a.pid_count, a.min_pid))
    return atoms


def compose_call_nested(
    timer_var: int, body_tree: Sequence[object], *,
    guard_var: int | None = None, counter_var: int | None = None,
) -> tuple:
    """Wrap `body_tree` inside a valid Blind `Call`, shifting blocked control collisions."""
    t_var = _check_int(timer_var, "timer_var")
    g_var = None if guard_var is None else _check_int(guard_var, "guard_var")
    c_var = None if counter_var is None else _check_int(counter_var, "counter_var")
    if g_var is not None and g_var == t_var:
        raise ValueError("guard_var must differ from timer_var")
    if c_var is not None and c_var in (t_var, g_var):
        raise ValueError("counter_var must differ from timer_var and guard_var")
    norm_body = _normalize_and_validate_tree(body_tree)
    blocked = {t_var} if c_var is None else {t_var, c_var}
    body_vars = _tree_vars(list(_iter_triples(norm_body)))
    reserved = set(body_vars) | blocked | ({g_var} if g_var is not None else set())
    mapping = {v: (_next_unused(reserved) if v in blocked else v) for v in body_vars}
    header = ((t_var,), () if g_var is None else (g_var,), () if c_var is None else (c_var,))
    return _normalize_and_validate_tree((Call(header, _remap_tree(norm_body, mapping)),))


def _select_seed_atoms(atoms: Sequence[IrreducibleAtom], limit: int = 8) -> list[IrreducibleAtom]:
    picked, seen, by_sub = [], set(), {}
    for atom in atoms:
        by_sub.setdefault(atom.minimal_sublanguage, []).append(atom)
    for sub in ("PureD0", "GuardFlowD0", "FlatL0"):
        for multi in (True, False):
            if (hit := next((c for c in by_sub.get(sub, ()) if c.min_pid not in seen and (not multi or c.op_count >= 2)), None)):
                picked.append(hit)
                seen.add(hit.min_pid)
    picked.extend(a for a in atoms if a.min_pid not in seen)
    return picked[:limit]


def build_compositional_library(
    pool: Pool, atoms: Sequence[IrreducibleAtom], *,
    max_molecules: int = 24, max_depth: int = 2, limits: Limits | None = None,
    include_sequential: bool = True, include_call_nested: bool = True,
) -> list[ComposedMolecule]:
    """Compose irreducible atoms into deeper sequential & `CALL`-nested molecules."""
    cap, md = _check_int(max_molecules, "max_molecules"), _check_int(max_depth, "max_depth")
    if cap == 0 or not atoms:
        return []
    enc_lim = _UNRESTRICTED_LIMITS if limits is None else limits
    if not isinstance(enc_lim, Limits):
        raise TypeError("limits must be Limits or None")
    s = _select_seed_atoms(atoms, limit=8)
    cands: list[tuple[str, tuple[int, ...], tuple]] = []
    if include_sequential and len(s) >= 2:
        cands.extend(("sequential", (s[i].min_pid, s[j].min_pid), compose_sequential(s[i].tree, s[j].tree)) for i in range(min(4, len(s))) for j in range(min(4, len(s))) if i != j)
        cands.extend(("pipeline", (s[k].min_pid, s[k + 1].min_pid, s[k + 2].min_pid), compose_sequential(compose_sequential(s[k].tree, s[k + 1].tree), s[k + 2].tree)) for k in range(min(2, max(0, len(s) - 2))))
    if include_call_nested and md >= 1 and (enc_lim.max_depth is None or enc_lim.max_depth >= 1):
        cands.extend(("call_nested", (a.min_pid,), compose_call_nested(0, a.tree, guard_var=1 if i % 2 else None, counter_var=2 if i % 3 == 0 else None)) for i, a in enumerate(s[:5]))
        cands.extend(("call_sequential", (s[i].min_pid, s[i + 1].min_pid), compose_call_nested(0, compose_sequential(s[i].tree, s[i + 1].tree), guard_var=1, counter_var=2)) for i in range(min(3, max(0, len(s) - 1))))
        if md >= 2 and (enc_lim.max_depth is None or enc_lim.max_depth >= 2) and len(s) >= 2:
            cands.append(("call_depth2", (s[0].min_pid, s[1].min_pid), compose_call_nested(0, compose_call_nested(0, compose_sequential(s[0].tree, s[1].tree), counter_var=1), guard_var=1, counter_var=2)))
            if len(s) >= 3:
                cands.append(("call_depth2", (s[1].min_pid, s[2].min_pid), compose_call_nested(0, compose_call_nested(0, compose_sequential(s[1].tree, s[2].tree), guard_var=1), counter_var=2)))
    rank = {"call_depth2": 0, "call_sequential": 1, "pipeline": 2, "call_nested": 3, "sequential": 4}
    seen_qh, molecules = {a.quotient_hash for a in atoms}, []
    for kind, parents, tree in sorted(cands, key=lambda x: (rank.get(x[0], 9), x[1])):
        if len(molecules) >= cap:
            break
        try:
            pid, _ = encode(tree, limits=enc_lim)
            cert = pool.inspect(pid, limits=enc_lim)
            if (qh := str(cert["quotient_hash"])) in seen_qh:
                continue
            ap = pool.analyze(pid, limits=enc_lim)
        except Exception:
            continue
        seen_qh.add(qh)
        molecules.append(ComposedMolecule(
            pid, qh, kind, parents, decode(pid, limits=enc_lim), int(cert["width"]), int(cert["depth"]),
            int(cert["op_count"]), _dominant_growth_law(cert["components"])[0],
            _format_tag(cert["minimal_sublanguage"]), _dyadic_from_pid(pid), enc_lim, ap,
        ))
    return sorted(molecules, key=lambda m: (-m.depth, -m.op_count, -m.pid))


def _generate_probe_grid(widths: Sequence[int]) -> list[tuple[int, ...]]:
    probes: list[tuple[int, ...]] = []
    for w in sorted({int(x) for x in widths if 1 <= int(x) <= 12}):
        probes.extend([
            (1,) * w, (2,) * w, tuple(range(1, w + 1)), tuple(range(w, 0, -1)),
            tuple(2 + ((3 * i + 1) % 7) for i in range(w)), tuple(1 + ((2 * i + 1) % 5) for i in range(w)),
            *(tuple(1 if j == i else 0 for j in range(w)) for i in range(w)),
        ])
        if w > 1:
            probes.extend(tuple(0 if j == i else 1 for j in range(w)) for i in range(w))
            probes.extend(tuple(0 if j == i else (j + 2) for j in range(w)) for i in range(w))
    return list(dict.fromkeys(probes))


def _sample_output(
    ap: AnalyzedProgram, init: Sequence[int], out_var: int, start: int, count: int,
) -> tuple[int, ...]:
    """Sample consecutive pass boundaries, carrying the complete state after one jump."""
    if not count:
        return ()
    state = ap.apply(init, steps=start)
    values = [state[out_var]]
    for _ in range(1, count):
        state = ap.apply(state, steps=1)
        values.append(state[out_var])
    return tuple(values)


def _match_orbit(h: Hypothesis, state: tuple[int, ...], vi: int, expected: Sequence[int], predict_n: int = 0) -> tuple[int, ...] | None:
    cur, matched, nxt = state, False, []
    try:
        for val in expected:
            cur = h.analyzed.apply(cur, steps=1)  # type: ignore[attr-defined]
            if int(cur[vi]) != val:
                return None
        matched = True
        for _ in range(predict_n):
            cur = h.analyzed.apply(cur, steps=1)  # type: ignore[attr-defined]
            nxt.append(int(cur[vi]))
    except Exception:
        return tuple(nxt) if matched else None
    return tuple(nxt)


class ActiveScientist:
    """Optimal Experiment Design engine via exact zero-float Solomonoff divergence."""

    def __init__(
        self, pool: Pool, *, atlas: SequenceAtlas | None = None, limits: Limits | None = None,
        atlas_start: int = 1, atlas_count: int = 400, include_compositional: bool = True,
        max_molecules: int = 16, initial_sequence: Sequence[int] | None = None,
        succinct_store: object | None = None,
    ) -> None:
        self.pool = pool
        self.succinct_store = succinct_store
        self.limits = (atlas.limits if atlas is not None else _L0_LIMITS) if limits is None else limits
        if not isinstance(self.limits, Limits):
            raise TypeError("limits must be Limits or None")
        self._hypotheses, self._by_qhash, self._seen_pids, self._observations = [], {}, set(), []
        self._indexed_ranges: list[tuple[int, int, tuple[int | None, int | None, int | None, int | None]]] = []
        self.algebraic_synthesis: dict[str, object] | None = None
        auto_range = None
        if atlas is None:
            atlas = SequenceAtlas(limits=self.limits)
            if atlas_count > 0:
                atlas.index_range(pool, start=atlas_start, count=atlas_count)
                auto_range = (int(atlas_start), int(atlas_start) + int(atlas_count), _limits_key(self.limits))
        self.atlas = atlas
        for c in atlas.clusters:
            pid = int(c.min_pid)
            try:
                cert = pool.inspect(pid, limits=atlas.limits)
                qh, sub, dep, law = str(cert["quotient_hash"]), _format_tag(cert["minimal_sublanguage"]), int(cert["depth"]), _dominant_growth_law(cert["components"])[0]
            except Exception:
                qh, sub, dep, law = str(c.quotient_hash), "Unknown", int(c.analyzed.depth), "Unknown"
            self._register(qh, pid, int(c.pid_count), c.weight, int(c.width), dep, atlas.limits, c.analyzed, "atlas", law, sub)
        if auto_range is not None:
            self._indexed_ranges.append(auto_range)
        if include_compositional and max_molecules > 0:
            atoms = extract_irreducible_atoms(pool, start=atlas_start, count=max(200, min(1000, atlas_count or 400)), limits=self.limits)
            for m in build_compositional_library(pool, atoms, max_molecules=max_molecules):
                self._register(m.quotient_hash, m.pid, 1, m.weight, m.width, m.depth, m.limits, m.analyzed, f"compositional:{m.kind}", m.growth_law, m.minimal_sublanguage)
        self._surviving = list(self._hypotheses)
        if initial_sequence is not None:
            self.algebraic_synthesis = self.synthesize_from_sequence(initial_sequence)

    def _is_pid_seen(self, pid: int, lim_key: tuple[int | None, int | None, int | None, int | None]) -> bool:
        return (pid, lim_key) in self._seen_pids or any(lo <= pid < hi and lk == lim_key for lo, hi, lk in self._indexed_ranges)

    def _register(
        self, qhash: str, pid: int, pid_count: int, weight: Fraction, width: int, depth: int,
        limits: Limits, analyzed: object, source: str, growth_law: str, sublang: str,
    ) -> Hypothesis:
        lim_key = _limits_key(limits)
        pkey = (pid, lim_key)
        if (idx := self._by_qhash.get(qhash)) is not None:
            h = self._hypotheses[idx]
            if not self._is_pid_seen(pid, lim_key):
                self._seen_pids.add(pkey)
                h.pid_count += pid_count
                h.weight += weight
                if pid < h.min_pid:
                    h.min_pid, h.analyzed, h.limits, h.width, h.depth = pid, analyzed, limits, width, depth
            return h
        self._seen_pids.add(pkey)
        h = Hypothesis(qhash, pid, pid_count, weight, width, depth, limits, analyzed, source, growth_law, sublang)
        self._by_qhash[qhash] = len(self._hypotheses)
        self._hypotheses.append(h)
        return h

    def add_pid(self, pid: int, *, limits: Limits | None = None, source: str = "custom") -> Hypothesis:
        """Analyze and register an explicit PID into both full and surviving pools."""
        pid_i, lim = _check_int(pid, "pid", 1), (self.limits if limits is None else limits)
        ap = self.pool.analyze(pid_i, limits=lim)
        return self._register_analyzed(pid_i, lim, ap, source, _dyadic_from_pid(pid_i))

    def _register_analyzed(
        self, pid: int, lim: Limits, ap: AnalyzedProgram, source: str, weight: Fraction,
    ) -> Hypothesis:
        cert = self.pool.inspect(pid, limits=lim)
        qh, (law, _) = str(cert["quotient_hash"]), _dominant_growth_law(cert["components"])
        existed = qh in self._by_qhash
        h = self._register(qh, pid, 1, weight, int(cert["width"]), int(cert["depth"]), lim, ap, source, law, _format_tag(cert["minimal_sublanguage"]))
        if not existed and h not in self._surviving:
            self._surviving.append(h)
        return h

    def reset(self) -> None:
        self._observations.clear()
        self._surviving = list(self._hypotheses)

    @property
    def total_hypotheses(self) -> int: return len(self._hypotheses)
    @property
    def surviving_count(self) -> int: return len(self._surviving)
    @property
    def total_weight(self) -> Fraction: return sum((h.weight for h in self._surviving), Fraction(0))
    @property
    def observations(self) -> tuple[dict[str, object], ...]: return tuple(self._observations)

    def _sorted_surviving(self) -> list[Hypothesis]:
        return sorted(self._surviving, key=lambda h: (-h.weight, -h.pid_count, h.min_pid))

    def top_hypotheses(self, limit: int = 10) -> list[dict[str, object]]:
        """Return the top surviving hypotheses ranked by exact Solomonoff posterior."""
        ranked = self._sorted_surviving()
        total_w = sum((h.weight for h in ranked), Fraction(0))
        return [
            {
                "quotient_hash": h.quotient_hash, "min_pid": h.min_pid, "pid_count": h.pid_count,
                "weight": h.weight, "posterior_fraction": (post := h.weight / total_w if total_w else Fraction(0)),
                "posterior_decimal": _fraction_to_decimal(post, 6), "width": h.width, "depth": h.depth,
                "source": h.source, "growth_law": h.growth_law, "minimal_sublanguage": h.minimal_sublanguage,
            }
            for h in ranked[: _check_int(limit, "limit")]
        ]

    def _finish_obs(self, obs: dict[str, object], before: int, kept: list[Hypothesis]) -> dict[str, object]:
        self._surviving = kept
        self._observations.append(obs)
        return {
            "observation": obs, "before_count": before, "surviving_count": len(kept),
            "eliminated_count": before - len(kept), "total_weight": self.total_weight,
            "top_hypotheses": self.top_hypotheses(limit=5),
        }

    def observe_orbit(self, seed: Sequence[int], var_index: int = 0, prefix: Sequence[int] = ()) -> dict[str, object]:
        """Strictly filter surviving hypotheses matching `var_index` orbit `prefix` from `seed`."""
        norm_seed = tuple(_check_int(v, "seed value") for v in seed)
        vi, target = _check_int(var_index, "var_index"), tuple(_check_int(v, "prefix value") for v in prefix)
        before = len(self._surviving)
        kept = [
            h for h in self._surviving
            if h.width > vi and (st := _pad_input(norm_seed, h.width)) is not None and _match_orbit(h, st, vi, target) is not None
        ]
        return self._finish_obs({"kind": "orbit", "seed": norm_seed, "var_index": vi, "prefix": target}, before, kept)

    def observe_io(self, input_vec: Sequence[int], output_vec: Sequence[int], steps: int = 1) -> dict[str, object]:
        """Strictly filter surviving hypotheses satisfying `f^steps(input_vec)[:len(output_vec)] == output_vec`."""
        inp = tuple(_check_int(v, "input value") for v in input_vec)
        exp = tuple(_check_int(v, "output value") for v in output_vec)
        st, before, kept = _check_int(steps, "steps"), len(self._surviving), []
        for h in self._surviving:
            if h.width < len(exp) or (state := _pad_input(inp, h.width)) is None:
                continue
            try:
                got = h.analyzed.apply(state, steps=st)  # type: ignore[attr-defined]
            except Exception:
                continue
            if tuple(int(v) for v in got[: len(exp)]) == exp:
                kept.append(h)
        return self._finish_obs({"kind": "io", "input": inp, "output": exp, "steps": st}, before, kept)

    def _eval_probe(self, probe: tuple[int, ...], pool_hyps: list[Hypothesis], st: int, out_w: int | None, total_w: Fraction):
        compat = [h for h in pool_hyps if h.width >= (len(probe) if out_w is None else max(len(probe), out_w))]
        if len(compat) <= 1:
            return None
        cmp_w = out_w if out_w is not None else min(h.width for h in compat)
        buckets: dict[tuple[int, ...], list[object]] = {}
        compat_w = Fraction(0)
        for h in compat:
            if (state := _pad_input(probe, h.width)) is None:
                continue
            try:
                ov = tuple(int(v) for v in h.analyzed.apply(state, steps=st)[:cmp_w])  # type: ignore[attr-defined]
            except Exception:
                continue
            compat_w += h.weight
            if (e := buckets.get(ov)) is None:
                buckets[ov] = [h.weight, 1, h.pid_count, h.min_pid]
            else:
                e[0], e[1], e[2] = e[0] + h.weight, int(e[1]) + 1, int(e[2]) + h.pid_count  # type: ignore[operator]
                if h.min_pid < int(e[3]):
                    e[3] = h.min_pid
        if len(buckets) < 2 or compat_w <= 0:
            return None
        sum_sq = sum(((info[0] / compat_w) ** 2 for info in buckets.values()), Fraction(0))  # type: ignore[operator]
        coverage = compat_w / total_w
        gini = coverage * (Fraction(1) - sum_sq)
        worst = max((info[0] / compat_w for info in buckets.values()), default=Fraction(1))  # type: ignore[operator]
        key = (gini, -worst, len(buckets), -sum(probe), tuple(-v for v in probe))
        return key, buckets, compat_w, gini, worst, coverage

    def propose_distinguishing_query(
        self, candidate_inputs: Sequence[Sequence[int]] | None = None, steps: int = 1, *,
        max_hypotheses: int | None = None, output_width: int | None = None,
    ) -> dict[str, object] | None:
        """Find input `x*` maximizing exact `Fraction` Gini-entropy posterior split."""
        st = _check_int(steps, "steps")
        out_w = None if output_width is None else _check_int(output_width, "output_width", 1)
        if len(self._surviving) <= 1 or st == 0:
            return None
        ranked = self._sorted_surviving()
        pool_hyps = ranked if max_hypotheses is None else ranked[: _check_int(max_hypotheses, "max_hypotheses")]
        total_w = sum((h.weight for h in pool_hyps), Fraction(0))
        if len(pool_hyps) <= 1 or total_w <= 0:
            return None
        probes = (
            _generate_probe_grid([h.width for h in pool_hyps]) if candidate_inputs is None
            else [t for t in (tuple(_check_int(v, "candidate input value") for v in vec) for vec in candidate_inputs) if t]
        )
        best = None
        for probe in probes:
            if (ev := self._eval_probe(probe, pool_hyps, st, out_w, total_w)) is not None and (best is None or ev[0] > best[0]):
                best = (ev[0], probe, *ev[1:])
        if best is None:
            return None
        _, probe, buckets, compat_w, gini, worst, coverage = best
        ordered = sorted(buckets.items(), key=lambda kv: (-kv[1][0], -int(kv[1][1]), int(kv[1][3]), kv[0]))  # type: ignore[operator]
        preds = [
            {
                "output": ov, "posterior_fraction": (p := info[0] / compat_w),  # type: ignore[operator]
                "posterior_decimal": _fraction_to_decimal(p, 6), "weight": info[0],
                "example_pid": int(info[3]), "cluster_count": int(info[1]), "pid_count": int(info[2]),
            }
            for ov, info in ordered
        ]
        return {
            "input": probe, "steps": st, "predictions": preds, "split_score_fraction": gini,
            "split_score_decimal": _fraction_to_decimal(gini, 6),
            "worst_case_mass_fraction": worst, "coverage_fraction": coverage,
        }

    def _fallback_atlas_sequence(self, terms: tuple[int, ...], vi: int, pt: int) -> dict[str, object] | None:
        base = [(terms[0],), (terms[0], terms[1]), (terms[0], 1), (terms[0], 0), (terms[0], terms[1], 1), (terms[0], 1, 1), (terms[0], 2, 1)]
        seeds = [s if vi == 0 else tuple((p := list(s) + [1] * max(0, vi + 1 - len(s)))[:vi] + [terms[0]] + p[vi + 1 :]) for s in base]
        matches: list[tuple[Hypothesis, tuple[int, ...], tuple[int, ...]]] = []
        for h in sorted(self._hypotheses, key=lambda x: (-x.weight, -x.pid_count, x.min_pid)):
            if h.width <= vi:
                continue
            for raw_seed in seeds:
                if (state := _pad_input(raw_seed, h.width)) is not None and state[vi] == terms[0]:
                    if (nxt := _match_orbit(h, state, vi, terms[1:], pt)) is not None:
                        matches.append((h, state, nxt))
                        break
        if not matches:
            return None
        total_w = sum((h.weight for h, _, _ in matches), Fraction(0))
        bh, bseed, bnext = matches[0]
        post = bh.weight / total_w if total_w else Fraction(0)
        return {
            "method": "active_atlas", "pid": bh.min_pid, "limits": bh.limits, "width": bh.width,
            "initial_state": bseed, "output_var": vi, "verified_prefix_len": len(terms),
            "predicted_next": bnext, "weight": bh.weight, "posterior_fraction": post,
            "posterior_decimal": _fraction_to_decimal(post, 6), "matching_hypotheses": len(matches),
        }

    def synthesize_from_sequence(
        self, seq: Sequence[int], *, max_order: int = 5, max_ops: int | None = None,
        var_index: int = 0, predict_terms: int = 5,
    ) -> dict[str, object] | None:
        """Synthesize a verified Blind machine generating `seq` (algebraic + active atlas fallback)."""
        terms = tuple(_check_int(v, "sequence term") for v in seq)
        if not terms:
            raise ValueError("seq must be non-empty")
        vi, pt = _check_int(var_index, "var_index"), _check_int(predict_terms, "predict_terms")
        if (alg := synthesize_sequence(terms, max_order=max_order, max_ops=max_ops)) is not None:
            # A PID is only meaningful in its encoding language. D0 can include CALLs.
            lim = _SYNTHESIS_LIMITS.get(alg.get("limits_mode"))
            if lim is None:
                raise ValueError("unknown synthesis limits_mode")
            pid, init = int(alg["pid"]), tuple(int(x) for x in alg["initial_state"])
            out_var = _check_int(alg["output_var"], "output_var")
            ap = self.pool.analyze(pid, limits=lim)
            if not (
                ap.width == alg["width"] == len(init) and ap.depth == alg["depth"]
                and out_var < ap.width and alg["verified_prefix_len"] == len(terms)
                and all(x >= 0 for x in init)
            ):
                raise ValueError("inconsistent synthesized sequence descriptor")
            # Predict in this PID's coordinates before committing any change to the registry.
            weight = _dyadic_from_pid(pid)
            result = {
                "method": "algebraic", "pid": pid, "limits": lim, "width": ap.width,
                "initial_state": init, "output_var": out_var, "verified_prefix_len": len(terms),
                "recurrence_coeffs": tuple(int(c) for c in (alg.get("recurrence_coeffs") or ())),
                "predicted_next": _sample_output(ap, init, out_var, len(terms), pt),
                "weight": weight, "raw": alg,
            }
            self._register_analyzed(pid, lim, ap, "algebraic_synthesis", weight)
            return result
        return None if len(terms) < 2 else self._fallback_atlas_sequence(terms, vi, pt)

    def lookup_succinct(
        self, behavioral_hash: str, *, limits: Limits | None = None, register: bool = True,
    ) -> dict[str, object] | None:
        """O(1) recall from an attached `SuccinctStore` (duck-typed `.lookup_hash(hex32)`)."""
        if self.succinct_store is None or not hasattr(self.succinct_store, "lookup_hash"):
            return None
        bhash = behavioral_hash.strip().lower()
        raw = self.succinct_store.lookup_hash(bhash)  # type: ignore[attr-defined]
        if not (pids := _extract_succinct_pids(raw)):
            return None
        lim, recalled = (_UNRESTRICTED_LIMITS if limits is None else limits), min(pids)
        if register:
            self.add_pid(recalled, limits=lim, source="succinct_store")
        res: dict[str, object] = {
            "method": "succinct_store", "behavioral_hash": bhash, "pid": recalled,
            "pids": pids, "limits": lim, "registered": bool(register),
        }
        if isinstance(raw, Mapping):
            res["succinct_entry"] = dict(raw)
        return res

    def synthesize_nonlinear(
        self, target: str | Callable[..., object], *, test_inputs: Sequence[Sequence[int]] | None = None,
        width: int | None = None, behavioral_hash: str | None = None, register: bool = True,
    ) -> dict[str, object] | None:
        """Synthesize a verified nonlinear TIPL molecule via `BidirectionalSynthesizer`."""
        synth = BidirectionalSynthesizer(self.pool, succinct_store=self.succinct_store, limits=_UNRESTRICTED_LIMITS)
        res = synth.synthesize(target, test_inputs=test_inputs, width=width, behavioral_hash=behavioral_hash)
        if res is not None and register and (pid := res.get("pid")) is not None:
            self.add_pid(int(pid), limits=_UNRESTRICTED_LIMITS, source=f"chemistry:{res['method']}")
        return res
