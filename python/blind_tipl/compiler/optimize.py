"""Size optimization for the selected results of a closed `.xd` expression."""

from __future__ import annotations

from functools import lru_cache
from itertools import product

from .codec import Call, encode, remap_tree

_ZERO, _ONE, _POSITIVE, _UNKNOWN = range(4)
_POSITIVE_VALUES = (_ONE, _POSITIVE)


def _rows(tree):
    stack = [iter(tree)]
    while stack:
        node = next(stack[-1], None)
        if node is None:
            stack.pop()
        elif isinstance(node, Call):
            yield node.header
            stack.append(iter(node.body))
        else:
            yield node


@lru_cache(maxsize=128)
def _small_encoding(tree):
    pid, indices = encode(tree)
    return pid, tuple(indices.items())


def _encoding(tree):
    if type(tree) is not tuple or len(tree) > 64:
        return encode(tree)
    operands = 0
    for count, row in enumerate(_rows(tree), 1):
        if count > 64 or type(row) is not tuple:
            return encode(tree)
        for role in row:
            if type(role) is not tuple:
                return encode(tree)
            operands += len(role)
            if operands > 512 or any(type(v) is not int or v.bit_length() > 32 for v in role):
                return encode(tree)
    try:
        pid, indices = _small_encoding(tree)
    except TypeError:
        return encode(tree)
    return pid, dict(indices)


def _footprint(tree):
    used, written = set(), set()
    for sources, guards, targets in _rows(tree):
        written.update(sources)
        written.update(targets)
        used.update(guards)
    used.update(written)
    return used, written


def _live_rows(tree, outputs):
    live, kept = set(outputs), []
    for node in reversed(tree):
        if isinstance(node, Call):
            used, written = _footprint((node,))
            if not live.isdisjoint(written):
                sources, guards, targets = node.header
                retained = tuple(v for v in targets if v in live)
                if not retained:
                    used.difference_update(targets)
                kept.append(Call((sources, guards, retained), node.body))
                live.update(used)
            continue
        sources, guards, targets = node
        retained = tuple(v for v in targets if v in live)
        if retained or not live.isdisjoint(sources):
            kept.append((sources, guards, retained))
            if len(sources) == 1 and not guards:
                live.discard(sources[0])
            if retained or guards or len(sources) == 2:
                live.update(sources)
                live.update(guards)
    kept.reverse()
    return tuple(kept)


def _specialize(tree, seeds):
    state = {v: _ONE if value == 1 else _POSITIVE for v, value in seeds.items()}
    kept, stack = [], [iter(tree)]
    while stack:
        node = next(stack[-1], None)
        if node is None:
            stack.pop()
            continue
        sources, guards, targets = node.header if isinstance(node, Call) else node
        amounts = tuple(state.get(v, _ZERO) for v in sources)
        if _ZERO in amounts or any(state.get(v, _ZERO) == _ZERO for v in guards):
            continue
        needed = tuple(v for v in guards if state.get(v, _ZERO) not in _POSITIVE_VALUES)
        if isinstance(node, Call):
            if amounts == (_ONE,) and not needed:
                stack.append(iter(((sources, (), targets),)))
                stack.append(iter(node.body))
                continue
            _, written = _footprint(node.body)
            needed = tuple(v for v in guards if v in needed or v in written)
            kept.append(Call((sources, needed, targets), node.body))
            for v in written.union(sources, targets):
                state[v] = _UNKNOWN
            continue

        kept.append((sources, needed, targets))
        amount = (
            _UNKNOWN
            if needed or _UNKNOWN in amounts
            else _ONE if _ONE in amounts else _POSITIVE
        )
        for v in targets:
            before = state.get(v, _ZERO)
            state[v] = (
                amount
                if before == _ZERO
                else _POSITIVE if before in _POSITIVE_VALUES else _UNKNOWN
            )
        for v in sources:
            state[v] = (
                _ZERO
                if not needed and (len(sources) == 1 or state[v] == _ONE and amount == _ONE)
                else _UNKNOWN
            )
    return tuple(kept)


def _coalesce(tree, seeds, outputs):
    first, last = {}, {}
    for cut, node in enumerate(tree):
        for sources, guards, targets in _rows((node,)):
            for v in sources + guards + targets:
                first.setdefault(v, cut)
                last[v] = cut

    aliases, kept = {}, []
    observable = set(outputs)
    for cut, node in enumerate(tree):
        if not isinstance(node, Call):
            sources, guards, targets = node
            if len(sources) == len(targets) == 1 and not guards:
                source, target = sources[0], targets[0]
                if (
                    source not in observable
                    and last[source] == first[target] == cut
                    and target not in seeds
                ):
                    aliases[target] = aliases.get(source, source)
                    continue
        kept.append(node)
    if not aliases:
        return tree, outputs
    labels = {v: aliases.get(v, v) for v in first}
    return remap_tree(kept, labels), tuple(aliases.get(v, v) for v in outputs)


def _materialize_outputs(tree, seeds, outputs):
    used, _ = _footprint(tree)
    missing = tuple(dict.fromkeys(v for v in outputs if v not in used))
    if missing:
        zero = max(used | set(missing) | seeds.keys()) + 1
        tree += tuple(((v, zero) if v in seeds else (v,), (), ()) for v in missing)
        used.update(missing)
    return tree, {v: seeds[v] for v in seeds.keys() & used}, outputs


def _alpha_minimum(tree, seeds, outputs, encoded):
    best = tree, seeds, outputs
    if len(tree) > 64:
        return best, encoded
    seen, pairs = set(), []
    together = {}
    for count, row in enumerate(_rows(tree), 1):
        if count > 64:
            return best, encoded
        for role in row:
            fresh = []
            for v in role:
                if v not in seen:
                    fresh.append(v)
                elif (partner := together.get(v)) is not None and partner not in role:
                    del together[v], together[partner]
            if len(fresh) == 2:
                pairs.append(fresh)
                if len(pairs) > 4:
                    return best, encoded
                a, b = fresh
                together[a], together[b] = b, a
            seen.update(fresh)
    pairs = [(a, b) for a, b in pairs if a not in together]
    if not pairs:
        return best, encoded
    labels = dict(zip(seen, seen))
    for flags in product((False, True), repeat=len(pairs)):
        if not any(flags):
            continue
        for (a, b), swap in zip(pairs, flags):
            labels[a], labels[b] = (b, a) if swap else (a, b)
        candidate = remap_tree(tree, labels)
        rank = _encoding(candidate)
        if rank[0] < encoded[0]:
            encoded = rank
            best = (
                candidate,
                {labels[v]: value for v, value in seeds.items()},
                tuple(labels[v] for v in outputs),
            )
    return best, encoded


def _swap_neighbors(tree):
    if not 1 < len(tree) <= 8 or any(isinstance(node, Call) for node in tree):
        return
    for cut, (left, right) in enumerate(zip(tree, tree[1:])):
        left_reads = set(left[0] + left[1])
        right_reads = set(right[0] + right[1])
        if left_reads.isdisjoint(right[0] + right[2]) and right_reads.isdisjoint(
            left[0] + left[2]
        ):
            yield tree[:cut] + (right, left) + tree[cut + 2 :]


def _same_root(tree, candidate):
    if tree is candidate:
        return True
    if len(tree) != len(candidate):
        return False
    for left, right in zip(tree, candidate):
        if left is right:
            continue
        if isinstance(left, Call):
            if (
                not isinstance(right, Call)
                or left.body is not right.body
                or left.header != right.header
            ):
                return False
        elif left != right:
            return False
    return True


def minimize(tree, constants, outputs):
    seeds = dict(constants)
    live = _live_rows(tree, outputs)
    specialized = _specialize(tree, seeds)
    groups = [live]
    if not _same_root(tree, specialized):
        specialized = _live_rows(specialized, outputs)
        if not _same_root(live, specialized):
            groups.append(specialized)
    best = tree, seeds, outputs
    encoded = _encoding(tree)
    ranked = [tree]
    for rows in groups:
        moved, result = _coalesce(rows, seeds, outputs)
        variants = [(rows, outputs)]
        if moved is not rows:
            variants.append((moved, result))
        for variant, result in variants:
            if result is outputs and _same_root(variant, tree):
                continue
            candidate = _materialize_outputs(variant, seeds, result)
            rows_only = candidate[0]
            for previous in ranked:
                if _same_root(rows_only, previous):
                    break
            else:
                ranked.append(rows_only)
                rank = _encoding(rows_only)
                if rank[0] < encoded[0]:
                    encoded, best = rank, candidate
    rows, values, result = best
    for variant in _swap_neighbors(rows):
        rank = _encoding(variant)
        if rank[0] < encoded[0]:
            encoded, best = rank, (variant, values, result)
    (tree, seeds, outputs), encoded = _alpha_minimum(*best, encoded)
    return tree, seeds.items(), outputs, encoded
