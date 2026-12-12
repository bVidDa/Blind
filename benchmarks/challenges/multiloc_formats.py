"""Pure-Python multi-location `.ari` (TermCOMP CFG) and `.smt2` (CHC-COMP) parsers (Wave 54B).

Converts multi-rule TermCOMP `.ari` Integer Transition Systems and multi-predicate CHC-COMP
`.smt2` (`LIA-Lin`) Horn clauses into exact zero-float `MultiLocSpec` JSON dicts for
`blind_its::verify_multiloc_its`.
"""

from __future__ import annotations

from pathlib import Path
import re
from typing import Any

_SEXP_RE = re.compile(r"\s*(?:(;[^\n]*)|(\()|(\))|(\|[^|]*\|)|(\"[^\"]*\")|([^\s()\";|]+))")
Lin = tuple[list[int], int]
Conj = tuple[list[dict[str, Any]], list[dict[str, Any]]]


def parse_sexp_all(text: str) -> list[Any]:
    """Parse all top-level S-expressions from `text`, skipping `;` line comments."""
    tokens = [
        m.group(2) or m.group(3) or m.group(4) or m.group(5) or m.group(6)
        for m in _SEXP_RE.finditer(text)
        if m.group(1) is None
    ]
    out: list[Any] = []
    idx, ntok = 0, len(tokens)

    def _read() -> Any:
        nonlocal idx
        tok = tokens[idx]
        idx += 1
        if tok != "(":
            return tok
        lst: list[Any] = []
        while idx < ntok and tokens[idx] != ")":
            lst.append(_read())
        idx += int(idx < ntok and tokens[idx] == ")")
        return lst

    while idx < ntok:
        if tokens[idx] == ")":
            idx += 1
        else:
            out.append(_read())
    return out


def _as_int(expr: Any) -> int | None:
    if isinstance(expr, str):
        try:
            return int(expr)
        except ValueError:
            return None
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "-":
        v = _as_int(expr[1])
        return -v if v is not None else None
    return None


def _lin_add(a: Lin, b: Lin, s: int = 1) -> Lin:
    return ([x + s * y for x, y in zip(a[0], b[0], strict=True)], a[1] + s * b[1])


def _lin_scale(a: Lin, k: int) -> Lin:
    return ([x * k for x in a[0]], a[1] * k)


def _parse_lin(expr: Any, env: dict[str, Lin], n: int) -> Lin | None:
    if (atom := _as_int(expr)) is not None:
        return ([0] * n, atom)
    if isinstance(expr, str):
        return env.get(expr)
    if not isinstance(expr, list) or not expr:
        return None
    op = expr[0]
    if op == "+":
        acc: Lin = ([0] * n, 0)
        for arg in expr[1:]:
            if (sub := _parse_lin(arg, env, n)) is None:
                return None
            acc = _lin_add(acc, sub, 1)
        return acc
    if op == "-" and len(expr) >= 2:
        if (acc_first := _parse_lin(expr[1], env, n)) is None:
            return None
        if len(expr) == 2:
            return _lin_scale(acc_first, -1)
        for arg in expr[2:]:
            if (sub := _parse_lin(arg, env, n)) is None:
                return None
            acc_first = _lin_add(acc_first, sub, -1)
        return acc_first
    if op == "*" and len(expr) == 3:
        for c_e, v_e in ((expr[1], expr[2]), (expr[2], expr[1])):
            if (c := _as_int(c_e)) is not None and (sub := _parse_lin(v_e, env, n)) is not None:
                return _lin_scale(sub, c)
    return None


def _parse_mod_eq(lhs: Any, rhs: Any, env: dict[str, Lin], n: int) -> dict[str, Any] | None:
    for a, b in ((lhs, rhs), (rhs, lhs)):
        if isinstance(a, list) and len(a) == 3 and a[0] == "mod":
            m, r, lin = _as_int(a[2]), _as_int(b), _parse_lin(a[1], env, n)
            if m is not None and m >= 2 and r is not None and lin is not None:
                return {"coeffs": lin[0], "modulus": m, "residue": (r - lin[1]) % m}
    return None


def _parse_dnf(expr: Any, env: dict[str, Lin], n: int) -> list[Conj]:
    """Parse a LIA Boolean guard into DNF branches of `(ineqs, mods)`."""
    if expr is None or expr == "true":
        return [([], [])]
    if expr == "false":
        return [([{"coeffs": [0] * n, "rhs": -1}], [])]
    if not isinstance(expr, list) or not expr:
        raise ValueError(f"Unsupported guard expression: {expr!r}")
    op = expr[0]
    if op == "and":
        branches: list[Conj] = [([], [])]
        for sub in expr[1:]:
            sub_dnf = _parse_dnf(sub, env, n)
            branches = [(i1 + i2, m1 + m2) for (i1, m1) in branches for (i2, m2) in sub_dnf]
        return branches
    if op == "or":
        return [b for sub in expr[1:] for b in _parse_dnf(sub, env, n)]
    if op == "not" and len(expr) == 2:
        inner = expr[1]
        if inner in ("true", "false"):
            return _parse_dnf("false" if inner == "true" else "true", env, n)
        flip = {"<=": ">", "<": ">=", ">=": "<", ">": "<="}
        if isinstance(inner, list) and len(inner) == 3 and inner[0] in flip:
            return _parse_dnf([flip[inner[0]], inner[1], inner[2]], env, n)
        raise ValueError(f"Unsupported negated guard: {expr!r}")
    if op == "=" and len(expr) == 3:
        if (mg := _parse_mod_eq(expr[1], expr[2], env, n)) is not None:
            return [([], [mg])]
        a, b = _parse_lin(expr[1], env, n), _parse_lin(expr[2], env, n)
        if a is None or b is None:
            raise ValueError(f"Non-linear equality: {expr!r}")
        d = _lin_add(a, b, -1)
        return [([{"coeffs": d[0], "rhs": -d[1]}, {"coeffs": [-c for c in d[0]], "rhs": d[1]}], [])]
    if op in ("<=", "<", ">=", ">") and len(expr) == 3:
        a, b = _parse_lin(expr[1], env, n), _parse_lin(expr[2], env, n)
        if a is None or b is None:
            raise ValueError(f"Non-linear inequality: {expr!r}")
        d = _lin_add(a, b, -1) if op in ("<=", "<") else _lin_add(b, a, -1)
        return [([{"coeffs": d[0], "rhs": -d[1] - int(op in ("<", ">"))}], [])]
    raise ValueError(f"Unsupported guard operator: {expr!r}")


def _unit_env(names: list[str], n: int) -> dict[str, Lin]:
    return {name: ([1 if j == i else 0 for j in range(n)], 0) for i, name in enumerate(names)}


def _id_update(n: int) -> list[dict[str, Any]]:
    return [{"coeffs": [1 if j == i else 0 for j in range(n)], "constant": 0} for i in range(n)]


def _mk_rule(name: str, fl: int, tl: int, conj: Conj, upd: list[dict[str, Any]]) -> dict[str, Any]:
    return {"name": name, "from_loc": fl, "to_loc": tl, "guard": {"ineqs": conj[0], "mods": conj[1]}, "mod_guards": [], "update": upd}


def _mk_spec(n_locs: int, n_vars: int, init_loc: int, init_c: Conj, rules: list[dict[str, Any]], mode: dict[str, Any]) -> dict[str, Any]:
    return {"its": {"num_locs": n_locs, "num_vars": n_vars, "init_loc": init_loc, "init_constraints": {"ineqs": init_c[0], "mods": init_c[1]}, "rules": rules}, "mode": mode}


def parse_ari_to_multiloc_spec(
    text: str,
    *,
    bad_loc: str | int | None = None,
    bad_guard_smt: str | None = None,
    init_constraints_smt: str | None = None,
    var_names: list[str] | None = None,
) -> dict[str, Any]:
    """Parse a multi-location TermCOMP `.ari` CFG into a `MultiLocSpec` JSON dict."""
    loc_order: list[str] = []
    entrypoint: str | None = None
    raw_rules: list[tuple[str, str, list[str], list[Any], Any]] = []

    def _reg(name: str) -> int:
        if name not in loc_order:
            loc_order.append(name)
        return loc_order.index(name)

    for form in parse_sexp_all(text):
        if not isinstance(form, list) or not form:
            continue
        if form[0] == "fun" and len(form) >= 2:
            _reg(str(form[1]))
        elif form[0] == "entrypoint" and len(form) >= 2:
            entrypoint = str(form[1])
            _reg(entrypoint)
        elif form[0] == "rule" and len(form) >= 3:
            lhs, rhs = form[1], form[2]
            guard = form[4] if len(form) >= 5 and form[3] == ":guard" else None
            if isinstance(lhs, list) and isinstance(rhs, list) and lhs and rhs:
                _reg(str(lhs[0]))
                _reg(str(rhs[0]))
                raw_rules.append((str(lhs[0]), str(rhs[0]), [str(v) for v in lhs[1:]], list(rhs[1:]), guard))

    if not loc_order or not raw_rules:
        raise ValueError("No multi-location rules found in .ari input")
    num_vars = max(max(len(lv), len(re_)) for _, _, lv, re_, _ in raw_rules)
    if num_vars == 0:
        raise ValueError("TermCOMP .ari locations must carry at least 1 integer variable")

    init_loc = _reg(entrypoint) if entrypoint is not None else next(
        (loc_order.index(p) for p in ("start", "init", "entry", "l0", "f0") if p in loc_order),
        loc_order.index(raw_rules[0][0]),
    )
    rules: list[dict[str, Any]] = []
    for ridx, (f_loc, t_loc, lvars, rexprs, guard) in enumerate(raw_rules):
        env, upd = _unit_env(lvars, num_vars), _id_update(num_vars)
        for j, re_expr in enumerate(rexprs):
            if (lin := _parse_lin(re_expr, env, num_vars)) is None:
                raise ValueError(f"Non-linear RHS update in rule {ridx}: {re_expr!r}")
            upd[j] = {"coeffs": lin[0], "constant": lin[1]}
        for bi, conj in enumerate(_parse_dnf(guard, env, num_vars)):
            rules.append(_mk_rule(f"{f_loc}_to_{t_loc}_{ridx}" + (f"_{bi}" if bi else ""), loc_order.index(f_loc), loc_order.index(t_loc), conj, upd))

    cvars = list(var_names) if var_names is not None else list(raw_rules[0][2])
    cvars.extend(f"x{k}" for k in range(len(cvars), num_vars))
    cenv = _unit_env(cvars, num_vars)
    init_c: Conj = _parse_dnf(s[0], cenv, num_vars)[0] if init_constraints_smt and (s := parse_sexp_all(init_constraints_smt)) else ([], [])
    mode: dict[str, Any] = {"kind": "termination"}
    if bad_loc is not None:
        b_idx = loc_order.index(bad_loc) if isinstance(bad_loc, str) else int(bad_loc)
        bc: Conj = _parse_dnf(s[0], cenv, num_vars)[0] if bad_guard_smt and (s := parse_sexp_all(bad_guard_smt)) else ([], [])
        mode = {"kind": "safety", "bad_loc": b_idx, "bad_guard": {"ineqs": bc[0], "mods": bc[1]}, "bad_mod_guards": []}
    return _mk_spec(len(loc_order), num_vars, init_loc, init_c, rules, mode)


def _split_conj(expr: Any) -> list[Any]:
    if isinstance(expr, list) and expr and expr[0] == "and":
        return [c for sub in expr[1:] for c in _split_conj(sub)]
    return [] if expr == "true" else [expr]


def _bind_and_resolve(
    args: list[Any], arith: list[Any], n: int
) -> tuple[dict[str, Lin], list[dict[str, Any]], list[Any]]:
    env: dict[str, Lin] = {}
    extra: list[dict[str, Any]] = []
    for i, arg in enumerate(args):
        unit = [1 if j == i else 0 for j in range(n)]
        if (atom := _as_int(arg)) is not None:
            extra.extend([{"coeffs": unit, "rhs": atom}, {"coeffs": [-c for c in unit], "rhs": -atom}])
        elif isinstance(arg, str):
            if arg in env:
                pc, pk = env[arg]
                d = [u - p for u, p in zip(unit, pc, strict=True)]
                extra.extend([{"coeffs": d, "rhs": pk}, {"coeffs": [-x for x in d], "rhs": -pk}])
            else:
                env[arg] = (unit, 0)
        else:
            raise ValueError(f"Unsupported CHC predicate argument: {arg!r}")
    rem, changed = list(arith), True
    while changed:
        changed, nxt = False, []
        for c in rem:
            if isinstance(c, list) and len(c) == 3 and c[0] == "=":
                lhs, rhs = c[1], c[2]
                if isinstance(lhs, str) and _as_int(lhs) is None and lhs not in env and (lin := _parse_lin(rhs, env, n)):
                    env[lhs], changed = lin, True
                    continue
                if isinstance(rhs, str) and _as_int(rhs) is None and rhs not in env and (lin := _parse_lin(lhs, env, n)):
                    env[rhs], changed = lin, True
                    continue
            nxt.append(c)
        rem = nxt
    return env, extra, rem


def parse_chc_to_multiloc_spec(text: str) -> dict[str, Any]:
    """Parse a multi-predicate CHC-COMP `.smt2` (`LIA-Lin`) file into a `MultiLocSpec` JSON dict."""
    sexps = parse_sexp_all(text)
    preds: dict[str, int] = {}
    pred_order: list[str] = []
    for form in sexps:
        if isinstance(form, list) and len(form) >= 3 and (
            (form[0] == "declare-fun" and len(form) >= 4 and form[3] == "Bool") or form[0] == "declare-rel"
        ):
            name = str(form[1])
            preds[name] = len(form[2]) if isinstance(form[2], list) else 0
            if name not in pred_order:
                pred_order.append(name)

    if not pred_order or max(preds.values()) == 0:
        raise ValueError("No Bool Int-arity predicates declared in CHC .smt2 input")
    num_vars = max(preds.values())
    loc_of = {name: i for i, name in enumerate(pred_order)}
    init_loc, bad_loc = None, None
    init_c: Conj = ([], [])
    bad_c: Conj = ([], [])
    rules: list[dict[str, Any]] = []

    for form in sexps:
        if not isinstance(form, list) or len(form) < 2 or form[0] != "assert":
            continue
        body = form[1][2] if isinstance(form[1], list) and len(form[1]) >= 3 and form[1][0] == "forall" else form[1]
        if isinstance(body, list) and len(body) == 2 and body[0] == "not":
            ant, cons = body[1], "false"
        elif isinstance(body, list) and len(body) == 3 and body[0] == "=>":
            ant, cons = body[1], body[2]
        else:
            continue

        conj = _split_conj(ant)
        ant_preds = [(c[0], c[1:]) for c in conj if isinstance(c, list) and c and isinstance(c[0], str) and c[0] in preds]
        arith = [c for c in conj if not (isinstance(c, list) and c and isinstance(c[0], str) and c[0] in preds)]
        cons_p = (cons[0], cons[1:]) if isinstance(cons, list) and cons and isinstance(cons[0], str) and cons[0] in preds else None

        if not ant_preds and cons_p is not None:
            init_loc = loc_of[cons_p[0]]
            env, extra, rem = _bind_and_resolve(cons_p[1], arith, num_vars)
            ineqs, mods = _parse_dnf(["and", *rem] if rem else "true", env, num_vars)[0]
            init_c = (extra + ineqs, mods)
        elif len(ant_preds) == 1 and cons_p is not None:
            (fn, fa), (tn, ta) = ant_preds[0], cons_p
            env, extra, rem = _bind_and_resolve(fa, arith, num_vars)
            upd = _id_update(num_vars)
            for j, targ in enumerate(ta):
                if (lin := _parse_lin(targ, env, num_vars)) is None:
                    raise ValueError(f"Non-linear CHC transition update: {targ!r}")
                upd[j] = {"coeffs": lin[0], "constant": lin[1]}
            for bi, (ineqs, mods) in enumerate(_parse_dnf(["and", *rem] if rem else "true", env, num_vars)):
                rules.append(_mk_rule(f"{fn}_to_{tn}_{len(rules)}_{bi}", loc_of[fn], loc_of[tn], (extra + ineqs, mods), upd))
        elif len(ant_preds) == 1 and cons == "false":
            bad_loc = loc_of[ant_preds[0][0]]
            env, extra, rem = _bind_and_resolve(ant_preds[0][1], arith, num_vars)
            ineqs, mods = _parse_dnf(["and", *rem] if rem else "true", env, num_vars)[0]
            bad_c = (extra + ineqs, mods)

    mode: dict[str, Any] = {"kind": "safety", "bad_loc": bad_loc, "bad_guard": {"ineqs": bad_c[0], "mods": bad_c[1]}, "bad_mod_guards": []} if bad_loc is not None else {"kind": "termination"}
    return _mk_spec(len(pred_order), num_vars, 0 if init_loc is None else init_loc, init_c, rules, mode)


def parse_multiloc_file(path: str | Path) -> dict[str, Any]:
    """Dispatch `.ari` or `.smt2` multi-location files into a `MultiLocSpec` JSON dict."""
    p = Path(path)
    ext = p.suffix.lower()
    if ext == ".ari":
        return parse_ari_to_multiloc_spec(p.read_text(encoding="utf-8"))
    if ext == ".smt2":
        return parse_chc_to_multiloc_spec(p.read_text(encoding="utf-8"))
    raise ValueError(f"Unsupported multi-location benchmark extension: {ext!r}")
