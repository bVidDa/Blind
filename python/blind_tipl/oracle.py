"""Minimal pure-Python reference oracle (<260 LOC) for differential verification only.

Never used in production paths. Provides independent `pid-tree-v1` codec reference
and exact step-by-step literal execution of ASTs with `STOP` semantics.
"""

from __future__ import annotations

from bisect import bisect_left, insort
from functools import lru_cache

from . import Call, Limits

SHAPES = tuple((s, c, a) for a in range(3) for c in range(3) for s in (1, 2))
CALL_SHAPES = ((1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1))
_SHAPE_IDS = {s: i for i, s in enumerate(SHAPES)}
_CALL_IDS = {s: 18 + i for i, s in enumerate(CALL_SHAPES)}


@lru_cache(maxsize=128)
def _alphabet(capacity, deltas, calls):
    out = tuple(
        i
        for i, sh in enumerate(SHAPES)
        if (deltas or sh[0] == 1) and (capacity is None or sum(sh) <= capacity)
    )
    if calls:
        out += tuple(
            18 + i
            for i, sh in enumerate(CALL_SHAPES)
            if capacity is None or capacity >= 2 + sh[2]
        )
    return out


def _select(rank, blocked, previous):
    for var in previous:
        if var - bisect_left(blocked, var) > rank:
            break
        rank += 1
    lo, hi = 0, len(blocked)
    while lo < hi:
        mid = (lo + hi) // 2
        if blocked[mid] - mid <= rank:
            lo = mid + 1
        else:
            hi = mid
    return rank + lo


def _read_roles(cursor, shape, total, blocked, maximum):
    avail, prev, groups = total - len(blocked), [], []
    for count in shape:
        old, start, rem, fresh = [], 0, count, 0
        while rem:
            if maximum is None:
                if start == avail:
                    fresh = rem
                    break
                cursor, choice = divmod(cursor, avail - start + 1)
                if choice == 0:
                    fresh = rem
                    break
                start += choice
                old.append(_select(start - 1, blocked, prev))
            else:
                budget = maximum - total
                can_fresh = budget >= rem
                last = avail - start - max(0, rem - 1 - budget)
                cursor, choice = divmod(cursor, last + can_fresh)
                if can_fresh and choice == 0:
                    fresh = rem
                    break
                start += choice + (not can_fresh)
                old.append(_select(start - 1, blocked, prev))
            rem -= 1
        groups.append(tuple(old) + tuple(range(total, total + fresh)))
        total += fresh
        avail -= len(old)
        if old:
            prev.extend(old)
            prev.sort()
    return cursor, tuple(groups), total


def oracle_decode(pid: int, limits: Limits | None = None) -> tuple:
    lim = Limits() if limits is None else limits
    cursor, total, deltas, children = pid, 0, 0, 0
    blocked, stack, bodies, headers, first = [], [], [[]], [], False
    while cursor or first:
        cap = None if lim.max_variables is None else lim.max_variables - len(blocked)
        calls = (lim.max_depth is None or len(stack) < lim.max_depth) and (
            lim.max_children is None or children < lim.max_children
        )
        alpha = _alphabet(cap, lim.max_deltas is None or deltas < lim.max_deltas, calls)
        radix = len(alpha) + bool(stack and not first)
        cursor, choice = divmod(cursor - (not first), radix)
        if choice == len(alpha):
            for v in stack.pop():
                blocked.pop(bisect_left(blocked, v))
            cursor += 1
            first = False
            child = Call(headers.pop(), tuple(bodies.pop()))
            bodies[-1].append(child)
            continue
        sid = alpha[choice]
        shape = SHAPES[sid] if sid < 18 else CALL_SHAPES[sid - 18]
        cursor, row, total = _read_roles(cursor, shape, total, blocked, lim.max_variables)
        if sid < 18:
            deltas += sid & 1
            first = False
            bodies[-1].append(row)
        else:
            controls = row[0] + row[2]
            for v in controls:
                insort(blocked, v)
            stack.append(controls)
            headers.append(row)
            bodies.append([])
            children += 1
            first = True
    while headers:
        child = Call(headers.pop(), tuple(bodies.pop()))
        bodies[-1].append(child)
    return tuple(bodies[0])


def tree_width(tree) -> int:
    hi = -1
    stack = [iter(tree)]
    while stack:
        node = next(stack[-1], None)
        if node is None:
            stack.pop()
        elif isinstance(node, Call):
            for role in node.header:
                for v in role:
                    hi = max(hi, v)
            stack.append(iter(node.body))
        else:
            for role in node:
                for v in role:
                    hi = max(hi, v)
    return hi + 1


def _exec_pass_literal(tree, state: list[int]) -> None:
    stack = [(tree, 0, None)]
    while stack:
        body, idx, call_ctx = stack[-1]
        if idx == len(body):
            if call_ctx is not None:
                timer, guard, counter, budget, done = call_ctx
                done += 1
                if done < budget and (guard is None or state[guard] > 0):
                    stack[-1] = (body, 0, (timer, guard, counter, budget, done))
                    continue
                state[timer] -= done
                if counter is not None:
                    state[counter] += done
            stack.pop()
            continue
        node = body[idx]
        stack[-1] = (body, idx + 1, call_ctx)
        if isinstance(node, Call):
            timer = node.header[0][0]
            guard = node.header[1][0] if node.header[1] else None
            counter = node.header[2][0] if node.header[2] else None
            budget = state[timer]
            if budget > 0 and (guard is None or state[guard] > 0):
                stack.append((node.body, 0, (timer, guard, counter, budget, 0)))
        else:
            sources, guards, targets = node
            if all(state[g] > 0 for g in guards):
                amt = state[sources[0]] if len(sources) == 1 else min(state[sources[0]], state[sources[1]])
                for s in sources:
                    state[s] -= amt
                for d in targets:
                    state[d] += amt


def oracle_evaluate(tree, values, steps: int = 1, stop_variable: int | None = None):
    state = list(values)
    if stop_variable is not None and state[stop_variable] == 0:
        return tuple(state), 0, 0, True
    for t in range(1, steps + 1):
        _exec_pass_literal(tree, state)
        if stop_variable is not None and state[stop_variable] == 0:
            return tuple(state), t, t, True
    return tuple(state), steps, None, False
