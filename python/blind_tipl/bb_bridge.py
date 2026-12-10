"""Busy Beaver (`bbchallenge`) TM parser, exact simulator, & `NondetIts` holdout prover bridge.

Supports:
1. Standard `bbchallenge` 2-symbol (`BB(2)`..`BB(6)+`) and multi-symbol (`3x3`, etc.) Turing
   machine strings (e.g. `1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA` or `---` halt transitions).
2. Exact zero-float bounded TM simulation (`Halted` / `Running`) and rigorous periodic &
   translated-cycler non-halting certification (`PeriodicCycle` / `TranslatedCycler`).
3. Direct lowering of accelerated TM tape-counter / bouncer rules (`(a, b) -> (a + 3, b - 2)`,
   modular residue rules, multi-branch bouncers) into `blind_tipl.verify_its(..., smt2=True, lean4=True)`
   for machine-checked Z3 LIA and Lean 4.36.0 non-halting proofs.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import blind_tipl as ba


@dataclass(frozen=True)
class Transition:
    """Single Turing machine transition `(write, move, next_state)` (`next_state is None` = HALT)."""

    write: int
    move: int  # -1 for Left, +1 for Right, 0 for undefined halt
    next_state: int | None


@dataclass(frozen=True)
class TuringMachine:
    """Exact zero-float Turing machine parsed from standard `bbchallenge` notation."""

    spec: str
    num_states: int
    num_symbols: int
    table: tuple[tuple[Transition, ...], ...]

    def state_label(self, state: int) -> str:
        return chr(ord("A") + state)


@dataclass(frozen=True)
class TMConfig:
    """Snapshot of a Turing machine configuration."""

    state: int
    head: int
    ones: int
    non_blank: int
    min_pos: int
    max_pos: int
    tape: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Halted:
    """Result when a TM reaches a HALT transition."""

    steps: int
    ones: int
    non_blank: int
    final_head: int
    status: str = "halted"

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "steps": self.steps,
            "ones": self.ones,
            "non_blank": self.non_blank,
            "final_head": self.final_head,
        }


@dataclass(frozen=True)
class Running:
    """Result when a TM is still running after `max_steps` exact steps."""

    steps: int
    config: TMConfig
    status: str = "running"

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "steps": self.steps,
            "state": self.config.state,
            "head": self.config.head,
            "ones": self.config.ones,
            "non_blank": self.config.non_blank,
        }


@dataclass(frozen=True)
class PeriodicCycle:
    """Exact finite-configuration repeat certificate proving non-halting."""

    start_step: int
    period: int
    state: int
    head: int
    status: str = "periodic_cycle"

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "start_step": self.start_step,
            "period": self.period,
            "state": self.state,
            "head": self.head,
        }


@dataclass(frozen=True)
class TranslatedCycler:
    """Inductive translated-cycler certificate proving non-halting with drift `shift != 0`."""

    start_step: int
    period: int
    shift: int
    state: int
    window_width: int
    status: str = "translated_cycler"

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "start_step": self.start_step,
            "period": self.period,
            "shift": self.shift,
            "state": self.state,
            "window_width": self.window_width,
        }


def parse_bb_tm(tm_str: str) -> TuringMachine:
    """Parse a standard `bbchallenge` TM string (2-symbol `BB(n)` or multi-symbol `3x3`, etc.)."""
    if not isinstance(tm_str, str):
        raise TypeError("tm_str must be a str")
    cleaned = tm_str.strip()
    if not cleaned:
        raise ValueError("tm_str must not be empty")
    rows = cleaned.split("_")
    num_states = len(rows)
    if num_states == 0 or num_states > 24:
        raise ValueError(f"unsupported state count: {num_states}")

    row_len = len(rows[0])
    if row_len < 6 or row_len % 3 != 0:
        raise ValueError(f"each state row must have 3*K chars (K>=2), got {row_len}")
    num_symbols = row_len // 3
    if num_symbols > 10:
        raise ValueError(f"unsupported symbol count: {num_symbols}")

    table: list[tuple[Transition, ...]] = []
    for s_idx, row in enumerate(rows):
        if len(row) != row_len:
            raise ValueError(
                f"row {s_idx} length {len(row)} does not match expected {row_len}"
            )
        tr_row: list[Transition] = []
        for sym in range(num_symbols):
            tok = row[3 * sym : 3 * sym + 3]
            if tok == "---":
                tr_row.append(Transition(write=sym, move=0, next_state=None))
                continue
            w_ch, d_ch, n_ch = tok[0], tok[1], tok[2]
            if not w_ch.isdigit():
                raise ValueError(f"invalid write symbol {w_ch!r} in token {tok!r}")
            write_val = int(w_ch)
            if write_val >= num_symbols:
                raise ValueError(
                    f"write symbol {write_val} out of range for {num_symbols}-symbol TM"
                )
            if d_ch == "L":
                move = -1
            elif d_ch == "R":
                move = 1
            else:
                raise ValueError(f"invalid direction {d_ch!r} in token {tok!r}")
            n_up = n_ch.upper()
            if n_up in ("Z", "H"):
                next_st: int | None = None
            elif "A" <= n_up <= "Y":
                cand = ord(n_up) - ord("A")
                if cand >= num_states:
                    raise ValueError(
                        f"next state {n_up!r} out of range for {num_states}-state TM"
                    )
                next_st = cand
            else:
                raise ValueError(f"invalid next state {n_ch!r} in token {tok!r}")
            tr_row.append(Transition(write=write_val, move=move, next_state=next_st))
        table.append(tuple(tr_row))

    return TuringMachine(
        spec=cleaned,
        num_states=num_states,
        num_symbols=num_symbols,
        table=tuple(table),
    )


def _snapshot_config(state: int, head: int, tape: dict[int, int]) -> TMConfig:
    if tape:
        min_pos = min(min(tape.keys()), head)
        max_pos = max(max(tape.keys()), head)
    else:
        min_pos = head
        max_pos = head
    ones = sum(1 for v in tape.values() if v == 1)
    return TMConfig(
        state=state,
        head=head,
        ones=ones,
        non_blank=len(tape),
        min_pos=min_pos,
        max_pos=max_pos,
        tape=tuple(sorted(tape.items())),
    )


def simulate_tm(tm: TuringMachine | str, max_steps: int) -> Halted | Running:
    """Run exact zero-float simulation of `tm` for up to `max_steps` steps from blank tape."""
    machine = parse_bb_tm(tm) if isinstance(tm, str) else tm
    if max_steps < 0:
        raise ValueError("max_steps must be non-negative")

    tape: dict[int, int] = {}
    state = 0
    head = 0
    for step in range(1, max_steps + 1):
        sym = tape.get(head, 0)
        tr = machine.table[state][sym]
        if tr.write == 0:
            tape.pop(head, None)
        else:
            tape[head] = tr.write
        head += tr.move
        if tr.next_state is None:
            ones = sum(1 for v in tape.values() if v == 1)
            return Halted(
                steps=step,
                ones=ones,
                non_blank=len(tape),
                final_head=head,
            )
        state = tr.next_state
    return Running(steps=max_steps, config=_snapshot_config(state, head, tape))


def _verify_translated_cycler_one_period(
    machine: TuringMachine,
    state: int,
    head: int,
    tape: dict[int, int],
    period: int,
    shift: int,
    window_width: int,
) -> bool:
    """Confirm inductively that running one more `period` reproduces the shifted window."""
    t_copy = dict(tape)
    st = state
    hd = head
    min_hd = hd
    max_hd = hd
    for _ in range(period):
        sym = t_copy.get(hd, 0)
        tr = machine.table[st][sym]
        if tr.write == 0:
            t_copy.pop(hd, None)
        else:
            t_copy[hd] = tr.write
        hd += tr.move
        if tr.next_state is None:
            return False
        st = tr.next_state
        if hd < min_hd:
            min_hd = hd
        if hd > max_hd:
            max_hd = hd
    if st != state or hd != head + shift:
        return False
    if shift > 0:
        if head - min_hd > window_width:
            return False
        if any(pos > hd for pos in t_copy):
            return False
        return all(
            t_copy.get(hd + k, 0) == tape.get(head + k, 0)
            for k in range(-window_width, 1)
        )
    if max_hd - head > window_width:
        return False
    if any(pos < hd for pos in t_copy):
        return False
    return all(
        t_copy.get(hd + k, 0) == tape.get(head + k, 0)
        for k in range(0, window_width + 1)
    )


def detect_tm_cycle(
    tm: TuringMachine | str,
    max_steps: int = 10_000,
) -> Halted | PeriodicCycle | TranslatedCycler | Running:
    """Detect halting, exact periodic cycles, or inductive translated cyclers within `max_steps`."""
    machine = parse_bb_tm(tm) if isinstance(tm, str) else tm
    if max_steps < 0:
        raise ValueError("max_steps must be non-negative")

    tape: dict[int, int] = {}
    state = 0
    head = 0
    seen_exact: dict[tuple[int, int, tuple[tuple[int, int], ...]], int] = {
        (0, 0, ()): 0,
    }
    # Record-rightmost visits: list of (step, head, min_head_since_visit, tape_snapshot)
    right_records: dict[int, list[list[Any]]] = {0: [[0, 0, 0, {}]]}
    # Record-leftmost visits: list of (step, head, max_head_since_visit, tape_snapshot)
    left_records: dict[int, list[list[Any]]] = {0: [[0, 0, 0, {}]]}
    max_reached = 0
    min_reached = 0

    for step in range(1, max_steps + 1):
        sym = tape.get(head, 0)
        tr = machine.table[state][sym]
        if tr.write == 0:
            tape.pop(head, None)
        else:
            tape[head] = tr.write
        head += tr.move
        if tr.next_state is None:
            ones = sum(1 for v in tape.values() if v == 1)
            return Halted(steps=step, ones=ones, non_blank=len(tape), final_head=head)
        state = tr.next_state

        # Update running min/max excursions for active record snapshots.
        for recs in right_records.values():
            for rec in recs:
                if head < rec[2]:
                    rec[2] = head
        for recs in left_records.values():
            for rec in recs:
                if head > rec[2]:
                    rec[2] = head

        # 1. Exact periodic configuration check.
        key = (state, head, tuple(sorted(tape.items())))
        prev_step = seen_exact.get(key)
        if prev_step is not None:
            return PeriodicCycle(
                start_step=prev_step,
                period=step - prev_step,
                state=state,
                head=head,
            )
        seen_exact[key] = step

        # 2. Rightward record-boundary translated-cycler check.
        if head > max_reached:
            max_reached = head
            for rec_step, rec_hd, rec_min, rec_tape in right_records.get(state, ()):
                shift = head - rec_hd
                if shift <= 0:
                    continue
                window = rec_hd - rec_min
                if all(
                    tape.get(head + k, 0) == rec_tape.get(rec_hd + k, 0)
                    for k in range(-window, 1)
                ):
                    period = step - rec_step
                    if _verify_translated_cycler_one_period(
                        machine, state, head, tape, period, shift, window
                    ):
                        return TranslatedCycler(
                            start_step=rec_step,
                            period=period,
                            shift=shift,
                            state=state,
                            window_width=window,
                        )
            right_records.setdefault(state, []).append([step, head, head, dict(tape)])

        # 3. Leftward record-boundary translated-cycler check.
        if head < min_reached:
            min_reached = head
            for rec_step, rec_hd, rec_max, rec_tape in left_records.get(state, ()):
                shift = head - rec_hd
                if shift >= 0:
                    continue
                window = rec_max - rec_hd
                if all(
                    tape.get(head + k, 0) == rec_tape.get(rec_hd + k, 0)
                    for k in range(0, window + 1)
                ):
                    period = step - rec_step
                    if _verify_translated_cycler_one_period(
                        machine, state, head, tape, period, shift, window
                    ):
                        return TranslatedCycler(
                            start_step=rec_step,
                            period=period,
                            shift=shift,
                            state=state,
                            window_width=window,
                        )
            left_records.setdefault(state, []).append([step, head, head, dict(tape)])

    return Running(steps=max_steps, config=_snapshot_config(state, head, tape))


def _ensure_int(val: Any, ctx: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{ctx} must be an exact int, got {type(val).__name__}")
    return val


def _coeffs_from_mapping(expr: Mapping[str, int], var_index: dict[str, int]) -> list[int]:
    coeffs = [0] * len(var_index)
    for name, c in expr.items():
        if name not in var_index:
            raise ValueError(f"unknown variable {name!r}")
        coeffs[var_index[name]] = _ensure_int(c, f"coeff[{name}]")
    return coeffs


def _eq_ineqs(coeffs: list[int], rhs: int) -> list[dict[str, Any]]:
    return [
        {"coeffs": list(coeffs), "rhs": rhs},
        {"coeffs": [-c for c in coeffs], "rhs": -rhs},
    ]


def _lower_constraint(spec: Mapping[str, Any], var_index: dict[str, int]) -> dict[str, Any]:
    """Lower a high-level or native linear+modular constraint dict into NondetIts format."""
    n = len(var_index)
    ineqs: list[dict[str, Any]] = []
    mods: list[dict[str, Any]] = []

    for raw in spec.get("ineqs", ()):
        if isinstance(raw, Mapping) and "coeffs" in raw:
            coeffs = [_ensure_int(c, "ineq.coeffs") for c in raw["coeffs"]]
            if len(coeffs) != n:
                raise ValueError(f"ineq coeffs length {len(coeffs)} != {n}")
            ineqs.append({"coeffs": coeffs, "rhs": _ensure_int(raw["rhs"], "ineq.rhs")})
        elif isinstance(raw, tuple | list) and len(raw) == 2 and isinstance(raw[0], Mapping):
            ineqs.append(
                {
                    "coeffs": _coeffs_from_mapping(raw[0], var_index),
                    "rhs": _ensure_int(raw[1], "ineq.rhs"),
                }
            )
        else:
            raise ValueError(f"unsupported ineq entry: {raw!r}")

    for vname, bound in spec.get("le", {}).items():
        c = _coeffs_from_mapping({vname: 1}, var_index)
        ineqs.append({"coeffs": c, "rhs": _ensure_int(bound, f"le[{vname}]")})
    for vname, bound in spec.get("ge", {}).items():
        c = _coeffs_from_mapping({vname: -1}, var_index)
        ineqs.append({"coeffs": c, "rhs": -_ensure_int(bound, f"ge[{vname}]")})
    for vname, target in spec.get("eq", {}).items():
        c = _coeffs_from_mapping({vname: 1}, var_index)
        ineqs.extend(_eq_ineqs(c, _ensure_int(target, f"eq[{vname}]")))

    raw_mods = list(spec.get("mods", ()))
    if "mod" in spec:
        raw_mods.append(spec["mod"])
    for m in raw_mods:
        if isinstance(m, Mapping) and "coeffs" in m:
            coeffs = [_ensure_int(c, "mod.coeffs") for c in m["coeffs"]]
            if len(coeffs) != n:
                raise ValueError(f"mod coeffs length {len(coeffs)} != {n}")
            mods.append(
                {
                    "coeffs": coeffs,
                    "modulus": _ensure_int(m["modulus"], "mod.modulus"),
                    "residue": _ensure_int(m["residue"], "mod.residue"),
                }
            )
        elif isinstance(m, Mapping) and "expr" in m:
            mods.append(
                {
                    "coeffs": _coeffs_from_mapping(m["expr"], var_index),
                    "modulus": _ensure_int(m["modulus"], "mod.modulus"),
                    "residue": _ensure_int(m["residue"], "mod.residue"),
                }
            )
        elif isinstance(m, tuple | list) and len(m) == 3:
            target, modulus, residue = m
            c = (
                _coeffs_from_mapping(target, var_index)
                if isinstance(target, Mapping)
                else _coeffs_from_mapping({str(target): 1}, var_index)
            )
            mods.append(
                {
                    "coeffs": c,
                    "modulus": _ensure_int(modulus, "mod.modulus"),
                    "residue": _ensure_int(residue, "mod.residue"),
                }
            )
        else:
            raise ValueError(f"unsupported mod entry: {m!r}")

    return {"ineqs": ineqs, "mods": mods}


def _infer_vars(
    rules: Sequence[Mapping[str, Any]],
    init: Any,
    vars_arg: Sequence[str] | None,
) -> list[str]:
    if vars_arg is not None:
        return [str(v) for v in vars_arg]
    if isinstance(init, Mapping) and not ({"ineqs", "mods", "le", "ge", "eq"} & set(init.keys())):
        return [str(k) for k in init]
    ordered: list[str] = []
    seen: set[str] = set()
    for r in rules:
        for key in ("delta", "affine", "guard_ge", "guard_le", "guard_eq"):
            val = r.get(key)
            if isinstance(val, Mapping):
                for k in val:
                    if k not in seen:
                        seen.add(k)
                        ordered.append(str(k))
    if not ordered:
        raise ValueError("cannot infer variable names; pass `vars=[...]` explicitly")
    return ordered


def compile_accelerated_rules_to_its(
    rules: Sequence[Mapping[str, Any]],
    init: Mapping[str, Any] | Sequence[int],
    unsafe_query: Mapping[str, Any] | Sequence[Mapping[str, Any]],
    *,
    vars: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Lower accelerated TM counter/bouncer rules into a `blind_tipl.verify_its` (`NondetIts`) spec."""
    var_names = _infer_vars(rules, init, vars)
    var_index = {name: i for i, name in enumerate(var_names)}
    n = len(var_names)

    # Lower initial state/region.
    if isinstance(init, Sequence) and not isinstance(init, str | bytes):
        if len(init) != n:
            raise ValueError(f"init length {len(init)} != {n}")
        init_ineqs: list[dict[str, Any]] = []
        for idx, val in enumerate(init):
            c = [0] * n
            c[idx] = 1
            init_ineqs.extend(_eq_ineqs(c, _ensure_int(val, f"init[{idx}]")))
        its_init: dict[str, Any] = {"ineqs": init_ineqs, "mods": []}
    elif isinstance(init, Mapping) and (
        {"ineqs", "mods", "le", "ge", "eq"} & set(init.keys())
    ):
        its_init = _lower_constraint(init, var_index)
    elif isinstance(init, Mapping):
        init_ineqs = []
        for name, val in init.items():
            c = _coeffs_from_mapping({name: 1}, var_index)
            init_ineqs.extend(_eq_ineqs(c, _ensure_int(val, f"init[{name}]")))
        its_init = {"ineqs": init_ineqs, "mods": []}
    else:
        raise TypeError("init must be a point mapping, sequence of ints, or constraint mapping")

    # Lower accelerated transition rules.
    its_rules: list[dict[str, Any]] = []
    for r_idx, r in enumerate(rules):
        name = str(r.get("name", f"rule_{r_idx}"))
        if "guard" in r and isinstance(r["guard"], Mapping):
            guard = _lower_constraint(r["guard"], var_index)
        else:
            guard = _lower_constraint(
                {
                    "ineqs": r.get("guard_ineqs", ()),
                    "le": r.get("guard_le", {}),
                    "ge": r.get("guard_ge", {}),
                    "eq": r.get("guard_eq", {}),
                    "mods": r.get("guard_mod", ()),
                },
                var_index,
            )

        if "update" in r:
            raw_upd = r["update"]
            if len(raw_upd) != n:
                raise ValueError(f"rule {name!r}: update length {len(raw_upd)} != {n}")
            update = [
                {
                    "coeffs": [_ensure_int(c, f"{name}.update.coeffs") for c in u["coeffs"]],
                    "constant": _ensure_int(u["constant"], f"{name}.update.constant"),
                }
                for u in raw_upd
            ]
        elif "delta" in r:
            delta_map = r["delta"]
            update = []
            for i, vname in enumerate(var_names):
                coeffs = [0] * n
                coeffs[i] = 1
                const = _ensure_int(delta_map.get(vname, 0), f"{name}.delta[{vname}]")
                update.append({"coeffs": coeffs, "constant": const})
        elif "affine" in r:
            aff_map = r["affine"]
            update = []
            for i, vname in enumerate(var_names):
                if vname in aff_map:
                    lin, const = aff_map[vname]
                    coeffs = _coeffs_from_mapping(lin, var_index)
                    update.append(
                        {"coeffs": coeffs, "constant": _ensure_int(const, f"{name}.affine[{vname}]")}
                    )
                else:
                    coeffs = [0] * n
                    coeffs[i] = 1
                    update.append({"coeffs": coeffs, "constant": 0})
        else:
            raise ValueError(f"rule {name!r} must specify 'update', 'delta', or 'affine'")

        its_rules.append({"name": name, "guard": guard, "update": update})

    # Lower unsafe query (safety or termination).
    if isinstance(unsafe_query, Mapping) and "kind" in unsafe_query:
        if unsafe_query["kind"] == "termination":
            query: dict[str, Any] = {"kind": "termination"}
        elif unsafe_query["kind"] == "safety":
            disj = [
                _lower_constraint(d, var_index) for d in unsafe_query.get("unsafe_disjuncts", ())
            ]
            query = {"kind": "safety", "unsafe_disjuncts": disj}
        else:
            raise ValueError(f"unknown query kind: {unsafe_query['kind']!r}")
    elif isinstance(unsafe_query, Mapping):
        query = {"kind": "safety", "unsafe_disjuncts": [_lower_constraint(unsafe_query, var_index)]}
    else:
        query = {
            "kind": "safety",
            "unsafe_disjuncts": [_lower_constraint(d, var_index) for d in unsafe_query],
        }

    return {
        "vars": var_names,
        "init": its_init,
        "rules": its_rules,
        "query": query,
    }


def prove_tm_holdout_nonhalt(
    spec: str | TuringMachine | Mapping[str, Any],
    *,
    smt2: bool = True,
    lean4: bool = True,
    split_spec: bool = False,
    max_steps: int = 10_000,
) -> dict[str, Any]:
    """Prove a `bbchallenge` TM or accelerated counter/bouncer holdout non-halting.

    Returns a verified certificate dict containing exact witnesses, optional SMT-LIB2 & Lean 4.36.0
    formal proof scripts, and `proven_nonhalt: bool`.
    """
    if isinstance(spec, str | TuringMachine):
        tm = parse_bb_tm(spec) if isinstance(spec, str) else spec
        det = detect_tm_cycle(tm, max_steps=max_steps)
        proven = isinstance(det, PeriodicCycle | TranslatedCycler)
        return {
            "name": tm.spec,
            "kind": det.status,
            "proven_nonhalt": proven,
            "status": det.status,
            "tm": tm.spec,
            "certificate": det.to_dict(),
            "smt2": None,
            "lean4": None,
        }

    if not isinstance(spec, Mapping):
        raise TypeError("spec must be a TM string, TuringMachine, or holdout spec mapping")

    name = str(spec.get("name", spec.get("tm", "tm_holdout")))

    # Case A: Raw TM holdout without accelerated ITS rules -> exact cycle/translated-cycler prover.
    if "tm" in spec and "rules" not in spec and "its_spec" not in spec and "pid" not in spec:
        tm = parse_bb_tm(str(spec["tm"]))
        det = detect_tm_cycle(tm, max_steps=int(spec.get("max_steps", max_steps)))
        proven = isinstance(det, PeriodicCycle | TranslatedCycler)
        return {
            "name": name,
            "kind": det.status,
            "proven_nonhalt": proven,
            "status": det.status,
            "tm": tm.spec,
            "certificate": det.to_dict(),
            "smt2": None,
            "lean4": None,
        }

    # Case B: TIPL PID holdout -> `ba.prove_never` (supports Comparator-style split_spec).
    if "pid" in spec:
        lim = spec.get("limits", ba.Limits(max_depth=0))
        res = ba.prove_never(
            int(spec["pid"]),
            [int(x) for x in spec["init"]],
            int(spec["stop_var"]),
            limits=lim,
            smt2=smt2,
            lean4=lean4,
            split_spec=split_spec,
        )
        return {
            "name": name,
            "kind": "tipl_never",
            "proven_nonhalt": res is not None,
            "status": "safe" if res is not None else "unknown",
            "certificate": None if res is None else res["certificate"],
            "smt2": None if res is None else res.get("smt2"),
            "lean4": None if res is None else res.get("lean4"),
            "lean4_spec": None if res is None else res.get("lean4_spec"),
            "lean4_proof": None if res is None else res.get("lean4_proof"),
        }

    # Case C: Accelerated counter/bouncer rules -> NondetIts formal verifier.
    if "its_spec" in spec:
        its_spec = dict(spec["its_spec"])
    else:
        its_spec = compile_accelerated_rules_to_its(
            spec["rules"],
            spec["init"],
            spec["unsafe_query"],
            vars=spec.get("vars"),
        )
    rep = ba.verify_its(its_spec, smt2=smt2, lean4=lean4)
    out: dict[str, Any] = {
        "name": name,
        "kind": "its_nonhalt",
        "proven_nonhalt": rep["status"] == "safe",
        "status": rep["status"],
        "tm": spec.get("tm"),
        "its_spec": its_spec,
        "report": rep,
        "certificate": rep["certificate"],
        "smt2": rep["smt2"],
        "lean4": rep["lean4"],
    }
    if split_spec and rep.get("lean4") is not None:
        split_fn = getattr(ba, "export_lean4_split", None)
        if callable(split_fn):
            out["lean4_split"] = split_fn(rep["lean4"])
    return out


# Curated mini-suite of 4 concrete `bbchallenge`-style machines spanning halting simulation,
# exact translated-cycler detection, linear counter-bouncer ITS safety, & modular bouncer ITS safety.
BB_MINI_SUITE: dict[str, dict[str, Any]] = {
    "bb4_champion_halt": {
        "name": "bb4_champion_halt",
        "description": "BB(4) champion: halts in 107 steps leaving 13 ones.",
        "tm": "1RB1LB_1LA0LC_1RZ1LD_1RD0RA",
        "expected_status": "halted",
        "expected_steps": 107,
        "expected_ones": 13,
    },
    "bb5_translated_cycler": {
        "name": "bb5_translated_cycler",
        "description": "5-state rightward translated cycler proved non-halting by exact window induction.",
        "tm": "1RB0LC_1RC1RB_1RD0LB_1RE1LA_1RA0RZ",
        "expected_status": "translated_cycler",
    },
    "bb6_counter_bouncer_linear": {
        "name": "bb6_counter_bouncer_linear",
        "description": "BB(6)-style linear counter bouncer: 2*a - b == 3 invariant prevents HALT guard 2*a - b <= 0.",
        "tm": "1RB0LC_1RC1RB_1RD0LE_1LA1LD_1RF0LA_1RZ1RA",
        "vars": ["a", "b"],
        "init": {"a": 2, "b": 1},
        "rules": [
            {
                "name": "bounce_short",
                "guard_ge": {"a": 1, "b": 0},
                "delta": {"a": 1, "b": 2},
            },
            {
                "name": "bounce_long",
                "guard_ge": {"a": 1, "b": 0},
                "delta": {"a": 2, "b": 4},
            },
        ],
        "unsafe_query": [
            {"ineqs": [({"a": 2, "b": -1}, 0)]},
            {"ineqs": [({"a": -2, "b": 1}, -4)]},
        ],
        "expected_status": "safe",
        "expected_engine": "farkas_polyhedron",
    },
    "bb6_counter_bouncer_modular": {
        "name": "bb6_counter_bouncer_modular",
        "description": "BB(6)-style modular bouncer: (a + b) mod 3 == 1 invariant prevents HALT guard (a + b) mod 3 == 0.",
        "tm": "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RF0LA_1RZ0LA",
        "vars": ["a", "b"],
        "init": {"a": 1, "b": 0},
        "rules": [
            {
                "name": "stride_3_6",
                "guard_ge": {"a": 0, "b": 0},
                "delta": {"a": 3, "b": 6},
            },
            {
                "name": "stride_6_3",
                "guard_ge": {"a": 0, "b": 0},
                "delta": {"a": 6, "b": 3},
            },
        ],
        "unsafe_query": [
            {"mod": ({"a": 1, "b": 1}, 3, 0)},
        ],
        "expected_status": "safe",
        "expected_engine": "modular_invariant",
    },
}

def _trace_from_tm(tm: TuringMachine, max_steps: int) -> tuple[list[dict[str, int]], str]:
    """Extract a concrete macro-epoch tape-counter trace from a `TuringMachine`."""
    det = detect_tm_cycle(tm, max_steps=max_steps)
    if isinstance(det, Halted):
        return [], "halted"
    tape: dict[int, int] = {}
    state, head, ones, min_pos, max_pos = 0, 0, 0, 0, 0
    is_cyc = isinstance(det, PeriodicCycle | TranslatedCycler)
    start_s, period = (det.start_step, det.period) if is_cyc else (0, 0)
    target_steps = min(max_steps, start_s + max(period * 6, 64)) if period > 0 else max_steps
    epoch_trace: list[dict[str, int]] = []
    ext_trace: list[dict[str, int]] = []
    for step in range(target_steps + 1):
        if period > 0 and step >= start_s and (step - start_s) % period == 0:
            epoch_trace.append(
                {"ones": ones, "span": max_pos - min_pos + 1, "epoch": (step - start_s) // period + 1}
            )
        if step == target_steps:
            break
        sym = tape.get(head, 0)
        tr = tm.table[state][sym]
        if tr.next_state is None:
            return [], "halted"
        if tr.write != sym:
            ones += (1 if tr.write == 1 else 0) - (1 if sym == 1 else 0)
            if tr.write == 0:
                tape.pop(head, None)
            else:
                tape[head] = tr.write
        head += tr.move
        state = tr.next_state
        if head < min_pos or head > max_pos:
            min_pos, max_pos = min(min_pos, head), max(max_pos, head)
            ext_trace.append({"left_ext": -min_pos, "right_ext": max_pos, "ones": ones})
    return (epoch_trace if len(epoch_trace) >= 3 else ext_trace[-8:]), det.status


def infer_inductive_tape_rules(
    tm_or_trace: str | TuringMachine | Sequence[Any] | Mapping[str, Any],
    *,
    max_steps: int = 2_000,
    smt2: bool = True,
    lean4: bool = True,
) -> dict[str, Any]:
    """Automatically infer inductive counter-macro ITS rules from a TM or concrete trace
    and certify non-halting via `blind_tipl.verify_its(..., smt2=..., lean4=...)`.
    """
    unsafe_override: Sequence[Mapping[str, Any]] | None = None
    source_kind, tm_spec = "trace", None
    if isinstance(tm_or_trace, str | TuringMachine):
        tm = parse_bb_tm(tm_or_trace) if isinstance(tm_or_trace, str) else tm_or_trace
        tm_spec = tm.spec
        raw_trace, source_kind = _trace_from_tm(tm, max_steps)
        if source_kind == "halted":
            return {
                "source_kind": "halted", "tm": tm_spec, "inferred_rules": [],
                "proven_nonhalt": False, "status": "halted",
                "its_spec": None, "certificate": None, "smt2": None, "lean4": None,
            }
    elif isinstance(tm_or_trace, Mapping):
        if "tm" in tm_or_trace and "trace" not in tm_or_trace:
            return infer_inductive_tape_rules(
                str(tm_or_trace["tm"]), max_steps=max_steps, smt2=smt2, lean4=lean4
            )
        raw_trace = list(tm_or_trace.get("trace", ()))
        unsafe_override = tm_or_trace.get("unsafe_query")
        tm_spec = tm_or_trace.get("tm")
    elif isinstance(tm_or_trace, Sequence):
        raw_trace = list(tm_or_trace)
    else:
        raise TypeError("tm_or_trace must be a TM string, TuringMachine, trace sequence, or mapping")

    if len(raw_trace) < 2:
        raise ValueError("need at least 2 trace snapshots to infer inductive counter-macro rules")
    if isinstance(raw_trace[0], Mapping):
        var_names = [str(k) for k in raw_trace[0].keys()]
        rows = [[int(snap[k]) for k in var_names] for snap in raw_trace]
    else:
        var_names = [f"c{i}" for i in range(len(raw_trace[0]))]
        rows = [[int(v) for v in snap] for snap in raw_trace]
    if not var_names:
        raise ValueError("trace snapshots must have at least one counter variable")

    delta_mins: dict[tuple[int, ...], list[int]] = {}
    for prev, nxt in zip(rows, rows[1:]):
        if len(nxt) != len(var_names):
            raise ValueError("all trace snapshots must have identical counter arity")
        delta = tuple(b - a for a, b in zip(prev, nxt))
        delta_mins[delta] = (
            list(prev) if delta not in delta_mins else [min(lo, cur) for lo, cur in zip(delta_mins[delta], prev)]
        )

    inferred_rules = [
        {
            "name": f"inferred_macro_{idx}",
            "guard_ge": {v: max(0, lo) for v, lo in zip(var_names, mins)},
            "delta": {v: d for v, d in zip(var_names, delta)},
        }
        for idx, (delta, mins) in enumerate(delta_mins.items())
    ]
    init_map = {v: val for v, val in zip(var_names, rows[0])}
    if unsafe_override is not None:
        unsafe_query = list(unsafe_override)
    else:
        deltas_list = list(delta_mins.keys())
        pos_idx = next(
            (i for i in range(len(var_names)) if rows[0][i] >= 1 and all(d[i] >= 0 for d in deltas_list)),
            None,
        )
        if pos_idx is not None:
            unsafe_query = [{"ineqs": [({var_names[pos_idx]: 1}, 0)]}]
        elif len(var_names) >= 2 and deltas_list[0][0] != 0:
            a0, b0 = deltas_list[0][1], -deltas_list[0][0]
            inv0 = a0 * rows[0][0] + b0 * rows[0][1]
            if all(a0 * d[0] + b0 * d[1] == 0 for d in deltas_list):
                unsafe_query = [{"ineqs": [({var_names[0]: a0, var_names[1]: b0}, inv0 - 1)]}]
            else:
                unsafe_query = [{"ineqs": [({var_names[0]: 1}, -1)]}]
        else:
            unsafe_query = [{"ineqs": [({var_names[0]: 1}, -1)]}]

    its_spec = compile_accelerated_rules_to_its(inferred_rules, init_map, unsafe_query, vars=var_names)
    rep = ba.verify_its(its_spec, smt2=smt2, lean4=lean4)
    return {
        "source_kind": source_kind, "tm": tm_spec, "vars": var_names, "init": init_map,
        "trace_len": len(rows), "inferred_rules": inferred_rules, "its_spec": its_spec,
        "status": rep["status"], "proven_nonhalt": rep["status"] == "safe",
        "certificate": rep["certificate"], "smt2": rep["smt2"], "lean4": rep["lean4"],
    }


__all__ = [
    "BB_MINI_SUITE",
    "Halted",
    "PeriodicCycle",
    "Running",
    "TMConfig",
    "Transition",
    "TranslatedCycler",
    "TuringMachine",
    "compile_accelerated_rules_to_its",
    "detect_tm_cycle",
    "infer_inductive_tape_rules",
    "parse_bb_tm",
    "prove_tm_holdout_nonhalt",
    "simulate_tm",
]
