"""Deterministic quotient sequence search & exact zero-float algorithmic probability atlas."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from itertools import islice
from operator import index

from . import Limits, Pool, leaf_matrix_info


def _dyadic_from_pid(pid: int) -> Fraction:
    return Fraction(1, 1 << max(1, int(pid).bit_length()))


def _fraction_to_decimal(value: Fraction, decimals: int = 6) -> str:
    if value == 0:
        return f"0.{'0' * decimals}" if decimals > 0 else "0"
    scaled = (value.numerator * (10**decimals)) // value.denominator
    s = str(scaled)
    if decimals == 0:
        return s
    if len(s) <= decimals:
        return f"0.{'0' * (decimals - len(s))}{s}"
    return f"{s[:-decimals]}.{s[-decimals:]}"


def _dyadic_parts(weight: Fraction) -> tuple[int, int]:
    """Return `(mantissa, exp_shift)` for a dyadic `Fraction(m, 2**k)`."""
    return (0, 0) if weight == 0 else (weight.numerator, weight.denominator.bit_length() - 1)


def _posterior_str(weight: Fraction, total: Fraction) -> str:
    return _fraction_to_decimal(weight / total, 6) if total else "0.000000"


def _canonical_quotient_hash(ap, pid: int, limits: Limits) -> str:
    """Compute a sound semantic quotient key collapsing D0/GuardFlow/IR syntactic clones."""
    if not ap.has_calls and not ap.has_deltas and ap.width <= 16:
        if not ap.has_guards:
            h = hashlib.blake2b(digest_size=16)
            w = ap.width
            h.update(f"d0mat:{w}:".encode("ascii"))
            for col in range(w):
                basis = [1 if i == col else 0 for i in range(w)]
                h.update((",".join(map(str, ap.apply(basis, steps=1))) + ";").encode("ascii"))
            return h.hexdigest()
        try:
            info = leaf_matrix_info(pid, limits=limits)
            if info and "hash_hex" in info:
                return f"gf:{ap.width}:{info['hash_hex']}"
        except Exception:
            pass
    return f"ir:{ap.width}:{ap.ir_hash}"


def _pad_input(seed: Sequence[int], width: int) -> tuple[int, ...] | None:
    if len(seed) > width:
        return None
    vals = tuple(int(v) for v in seed)
    return vals if len(vals) == width else vals + (0,) * (width - len(vals))


class _DyadicMixin:
    weight: Fraction

    @property
    def weight_mantissa(self) -> int:
        return _dyadic_parts(self.weight)[0]

    @property
    def weight_exp_shift(self) -> int:
        return _dyadic_parts(self.weight)[1]


@dataclass
class QuotientCluster(_DyadicMixin):
    quotient_hash: str
    min_pid: int
    pid_count: int
    weight: Fraction
    width: int
    analyzed: object


@dataclass(frozen=True)
class ClusterMatch(_DyadicMixin):
    quotient_hash: str
    min_pid: int
    pid_count: int
    weight: Fraction
    posterior_decimal: str
    width: int
    predicted_next: tuple[int, ...] | None


@dataclass(frozen=True)
class NextPrediction:
    value: int
    cluster_count: int
    pid_count: int
    weight: Fraction
    posterior_decimal: str
    example_min_pid: int


@dataclass(frozen=True)
class IoPrediction:
    output: tuple[int, ...]
    cluster_count: int
    pid_count: int
    weight: Fraction
    posterior_decimal: str
    example_min_pid: int


@dataclass(frozen=True)
class OrbitSearchResult:
    total_indexed_pids: int
    total_clusters: int
    matching_clusters: int
    matching_pids: int
    matching_weight: Fraction
    matches: tuple[ClusterMatch, ...]
    next_predictions: tuple[NextPrediction, ...]


@dataclass(frozen=True)
class IoSearchResult:
    total_indexed_pids: int
    total_clusters: int
    matching_clusters: int
    matching_pids: int
    matching_weight: Fraction
    matches: tuple[ClusterMatch, ...]
    probe_predictions: tuple[IoPrediction, ...]


def _orbit_rows(clusters):
    for c in clusters:
        den = c.weight.denominator
        # Public cluster objects can also contain user-supplied fractions.
        shift = den.bit_length() - 1 if den & (den - 1) == 0 and c.width == c.analyzed.width else 65
        yield c.analyzed, (c.min_pid, c.pid_count, c.weight.numerator, shift)


def _orbit_batch_ctypes(first, rows, seed, var_index, prefixes, limit):
    import ctypes
    import json
    from ._bridge import _take_json

    pool = first._pool
    lib = pool._nat.lib
    if not hasattr(lib, "blind_orbit_new_json") or not pool._ptr:
        return None
    # Fixed scratch space, independent of atlas size. The native handle owns
    # only query-local state. All program IDs must refer to the same pool.
    buf = (ctypes.c_uint64 * (5 * 64))()
    handle = lib.blind_orbit_new_json(json.dumps((seed, var_index, prefixes, limit)).encode("ascii"))
    if not handle:
        return None
    discard = True
    try:
        n = 0
        for program, (pid, count, weight, shift) in rows:
            if (program._pool is not pool or shift > 64
                    or not 0 < pid < 2**64 or not 0 < count < 2**64 or not 0 < weight < 2**64):
                return None
            buf[n:n + 5] = program.program_id, pid, count, weight, shift
            n += 5
            if n == len(buf):
                if lib.blind_pool_orbit_push(pool._require_ptr(), handle, buf, 64):
                    return None
                n = 0
        if n and lib.blind_pool_orbit_push(pool._require_ptr(), handle, buf, n // 5):
            return None
        discard = False
    finally:
        reply = lib.blind_orbit_finish_json(handle, discard)
    return _take_json(pool._nat, reply)["results"]


def _weight(parts):
    return Fraction(parts[0], 1 << parts[1])


def _aggregate_buckets(items: Sequence[tuple[QuotientCluster, object]]) -> dict[object, list]:
    buckets: dict[object, list] = {}
    for c, key in items:
        if key is None:
            continue
        entry = buckets.get(key)
        if entry is None:
            buckets[key] = [1, c.pid_count, c.weight, c.min_pid]
        else:
            entry[0] += 1
            entry[1] += c.pid_count
            entry[2] += c.weight
            if c.min_pid < entry[3]:
                entry[3] = c.min_pid
    return buckets


def _build_matches(
    matched: Sequence[tuple[QuotientCluster, tuple[int, ...] | None]],
    total_w: Fraction,
    max_results: int,
) -> tuple[ClusterMatch, ...]:
    cap = len(matched) if max_results <= 0 else min(max_results, len(matched))
    return tuple(
        ClusterMatch(
            quotient_hash=c.quotient_hash,
            min_pid=c.min_pid,
            pid_count=c.pid_count,
            weight=c.weight,
            posterior_decimal=_posterior_str(c.weight, total_w),
            width=c.width,
            predicted_next=pred,
        )
        for c, pred in matched[:cap]
    )


class SequenceAtlas:
    """Exact zero-float quotient sequence atlas backed by `blind_tipl.Pool` (PyO3 or ctypes)."""

    def __init__(self, limits: Limits | None = None) -> None:
        self.limits = Limits() if limits is None else limits
        self._clusters: list[QuotientCluster] = []
        self._by_hash: dict[str, int] = {}
        self.total_pids: int = 0
        self.total_weight: Fraction = Fraction(0)

    @property
    def cluster_count(self) -> int:
        return len(self._clusters)

    @property
    def clusters(self) -> tuple[QuotientCluster, ...]:
        return tuple(self._clusters)

    def index_pid(self, pool: Pool, pid: int) -> None:
        pid = int(pid)
        ap = pool.analyze(pid, limits=self.limits)
        qhash = _canonical_quotient_hash(ap, pid, self.limits)
        w = _dyadic_from_pid(pid)
        self.total_pids += 1
        self.total_weight += w
        idx = self._by_hash.get(qhash)
        if idx is not None:
            c = self._clusters[idx]
            c.pid_count += 1
            c.weight += w
            if pid < c.min_pid:
                c.min_pid = pid
                c.analyzed = ap
        else:
            self._by_hash[qhash] = len(self._clusters)
            self._clusters.append(
                QuotientCluster(qhash, pid, 1, w, ap.width, ap)
            )

    def index_range(self, pool: Pool, start: int = 1, count: int = 500) -> int:
        ok = 0
        for pid in range(int(start), int(start) + int(count)):
            try:
                self.index_pid(pool, pid)
                ok += 1
            except Exception:
                pass
        return ok

    def query_orbit(
        self,
        seed: Sequence[int],
        *,
        var_index: int = 0,
        prefix: Sequence[int] = (),
        max_results: int = 10,
    ) -> OrbitSearchResult:
        """Match clusters whose `var_index` orbit at steps `1..=len(prefix)` equals `prefix`."""
        matched: list[tuple[QuotientCluster, int]] = []
        total_w = Fraction(0)
        total_p = 0
        target = tuple(int(v) for v in prefix)

        for c in self._clusters:
            if c.width <= var_index:
                continue
            state = _pad_input(seed, c.width)
            if state is None:
                continue
            ok = True
            for expected in target:
                try:
                    nxt = c.analyzed.apply(state, steps=1)
                except Exception:
                    ok = False
                    break
                if nxt[var_index] != expected:
                    ok = False
                    break
                state = nxt
            if not ok:
                continue
            try:
                next_val = int(c.analyzed.apply(state, steps=1)[var_index])
            except Exception:
                continue
            total_w += c.weight
            total_p += c.pid_count
            matched.append((c, next_val))

        matched.sort(key=lambda item: (-item[0].weight, -item[0].pid_count, item[0].min_pid))
        preds = [
            NextPrediction(val, info[0], info[1], info[2], _posterior_str(info[2], total_w), info[3])
            for val, info in _aggregate_buckets(matched).items()
        ]
        preds.sort(key=lambda p: (-p.weight, -p.pid_count, p.value))
        return OrbitSearchResult(
            self.total_pids,
            len(self._clusters),
            len(matched),
            total_p,
            total_w,
            _build_matches([(c, (v,)) for c, v in matched], total_w, max_results),
            tuple(preds),
        )

    def query_orbit_batch(
        self,
        seed: Sequence[int],
        prefixes: Sequence[Sequence[int]],
        *,
        var_index: int = 0,
        max_results: int = 10,
    ) -> list[OrbitSearchResult]:
        """Run ordered prefix queries on one seed, sharing each matching trajectory."""
        from . import _core_mod

        seed = tuple(map(int, seed))
        targets = (tuple(map(int, p)) for p in prefixes)
        var_index, max_results = index(var_index), index(max_results)
        results = []
        first = self._clusters[0].analyzed if self._clusters else None
        bounded = (
            0 < max_results <= 32 and max_results < len(self._clusters)
            and 0 <= var_index < 2**32 and all(0 <= v < 2**64 for v in seed)
        )
        while group := list(islice(targets, 32)):
            rows = None
            if bounded and len(group) > 1 and all(0 <= v < 2**64 for p in group for v in p):
                args = _orbit_rows(self._clusters), seed, var_index, group, max_results
                if _core_mod is None:
                    rows = _orbit_batch_ctypes(first, *args)
                elif hasattr(first, "_query_orbit_batch"):
                    try:
                        rows = first._query_orbit_batch(*args)
                    except OverflowError:
                        # Python fractions and PIDs may exceed the native fast path.
                        pass
            if rows is None:
                results.extend(self.query_orbit(seed, var_index=var_index, prefix=p,
                                                max_results=max_results) for p in group)
                continue
            for count, pids, parts, matches, predictions in rows:
                total = _weight(parts)
                ranked = [(self._clusters[i], (int.from_bytes(v, "little"),)) for i, v in matches]
                preds = []
                for value, n, npids, weight, pid in predictions:
                    w = _weight(weight)
                    preds.append(NextPrediction(int.from_bytes(value, "little"), n, npids, w,
                                                _posterior_str(w, total), pid))
                results.append(OrbitSearchResult(
                    self.total_pids, len(self._clusters), count, pids, total,
                    _build_matches(ranked, total, max_results), tuple(preds),
                ))
        return results

    def query_io(
        self,
        pairs: Sequence[tuple[Sequence[int], Sequence[int]]],
        *,
        steps: int = 1,
        probe_input: Sequence[int] | None = None,
        max_results: int = 10,
    ) -> IoSearchResult:
        """Match clusters satisfying all `(input, expected_output)` pairs at `steps`."""
        norm_pairs = [(tuple(int(x) for x in i), tuple(int(y) for y in o)) for i, o in pairs]
        out_len = max((len(o) for _, o in norm_pairs), default=len(probe_input) if probe_input else 0)
        matched: list[tuple[QuotientCluster, tuple[int, ...] | None]] = []
        total_w = Fraction(0)
        total_p = 0

        for c in self._clusters:
            ok = True
            for inp, exp in norm_pairs:
                state = None if c.width < len(exp) else _pad_input(inp, c.width)
                if state is None:
                    ok = False
                    break
                try:
                    got = c.analyzed.apply(state, steps=steps)
                except Exception:
                    ok = False
                    break
                if tuple(got[: len(exp)]) != exp:
                    ok = False
                    break
            if not ok:
                continue
            probe_out: tuple[int, ...] | None = None
            if probe_input is not None:
                pstate = _pad_input(probe_input, c.width)
                if pstate is None:
                    continue
                try:
                    pgot = c.analyzed.apply(pstate, steps=steps)
                except Exception:
                    continue
                sl = out_len if 0 < out_len <= len(pgot) else len(pgot)
                probe_out = tuple(int(v) for v in pgot[:sl])
            total_w += c.weight
            total_p += c.pid_count
            matched.append((c, probe_out))

        matched.sort(key=lambda item: (-item[0].weight, -item[0].pid_count, item[0].min_pid))
        preds = [
            IoPrediction(out, info[0], info[1], info[2], _posterior_str(info[2], total_w), info[3])
            for out, info in _aggregate_buckets(matched).items()
        ]
        preds.sort(key=lambda p: (-p.weight, -p.pid_count, p.output))
        return IoSearchResult(
            self.total_pids,
            len(self._clusters),
            len(matched),
            total_p,
            total_w,
            _build_matches(matched, total_w, max_results),
            tuple(preds),
        )


def search_sequence(
    *,
    start: int = 1,
    count: int = 500,
    limits: Limits | None = None,
    seed: Sequence[int] | None = None,
    var_index: int = 0,
    prefix: Sequence[int] = (),
    io_pairs: Sequence[tuple[Sequence[int], Sequence[int]]] | None = None,
    steps: int = 1,
    probe_input: Sequence[int] | None = None,
    max_results: int = 10,
    pool: Pool | None = None,
) -> OrbitSearchResult | IoSearchResult:
    """One-shot wrapper indexing `[start, start + count)` and running orbit or I/O search."""
    atlas = SequenceAtlas(limits=limits)

    def _run(p: Pool) -> OrbitSearchResult | IoSearchResult:
        atlas.index_range(p, start=start, count=count)
        if io_pairs is not None:
            return atlas.query_io(io_pairs, steps=steps, probe_input=probe_input, max_results=max_results)
        return atlas.query_orbit(
            (1, 1) if seed is None else seed,
            var_index=var_index,
            prefix=prefix,
            max_results=max_results,
        )

    if pool is not None:
        return _run(pool)
    with Pool() as owned:
        return _run(owned)
