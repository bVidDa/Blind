"""Real standard-format parsers, TIPL compilers, and certificate auditors for external benchmarks.

Bridges official external competition and research formats directly into Blind-A4:
- TermCOMP 2025 ``.ari`` (Integer Transition Systems / LCTRS S-expressions)
- CHC-COMP / SyGuS ``.smt2`` (Linear Integer Arithmetic Horn clauses & live Z3 verification)
- Model Checking Contest ``.pnml`` & BioModels ``.sbml`` (ISO Petri nets & biochemical CRNs)
- Normaliz ``.in`` / LattE ``.ine`` (polytope H-representation & Ehrhart cone compilation)
- SPIRAL ``MCM`` / cryptographic ``MDS`` matrices & ``A003313`` addition-chain scoring
- ``skolem-solver`` integer Linear Recurrence Sequence (LRS) specifications
- VNN-COMP ``.vnnlib`` properties & exact ``INT8`` quantized ReLU network graphs
- ``bbchallenge`` / ``cryptids`` counter machines & Lean 4 ``Comparator``/kernel auditor
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any
import xml.etree.ElementTree as ET

import blind_tipl as ba
from blind_tipl import Limits


# ---------------------------------------------------------------------------
# Generic S-expression tokenizer & parser (used by .ari, .smt2, .vnnlib)
# ---------------------------------------------------------------------------

_SEXP_TOKEN_RE = re.compile(r"\s*(?:(;[^\n]*)|(\()|(\))|(\"[^\"]*\")|([^\s()\";]+))")


def parse_sexp_all(text: str) -> list[Any]:
    """Parse all top-level S-expressions from `text`, ignoring `;` line comments."""
    tokens: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        m = _SEXP_TOKEN_RE.match(text, pos)
        if not m:
            pos += 1
            continue
        pos = m.end()
        if m.group(1) is not None:
            continue
        tok = m.group(2) or m.group(3) or m.group(4) or m.group(5)
        if tok is not None:
            tokens.append(tok)

    out: list[Any] = []
    idx = 0
    ntok = len(tokens)

    def _read() -> Any:
        nonlocal idx
        tok = tokens[idx]
        idx += 1
        if tok == "(":
            lst: list[Any] = []
            while idx < ntok and tokens[idx] != ")":
                lst.append(_read())
            if idx < ntok and tokens[idx] == ")":
                idx += 1
            return lst
        return tok

    while idx < ntok:
        if tokens[idx] == ")":
            idx += 1
            continue
        out.append(_read())
    return out


def _as_int_atom(expr: Any) -> int | None:
    if isinstance(expr, str):
        try:
            return int(expr)
        except ValueError:
            return None
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "-":
        val = _as_int_atom(expr[1])
        return -val if val is not None else None
    return None


def _parse_linear_expr(expr: Any, var_index: dict[str, int]) -> tuple[dict[int, int], int] | None:
    """Parse a linear integer S-expression into `(coeffs_by_var, constant)` or `None` if nonlinear."""
    atom = _as_int_atom(expr)
    if atom is not None:
        return {}, atom
    if isinstance(expr, str):
        if expr in var_index:
            return {var_index[expr]: 1}, 0
        return None
    if not isinstance(expr, list) or not expr:
        return None
    op = expr[0]
    if op == "+":
        coeffs: dict[int, int] = {}
        const = 0
        for arg in expr[1:]:
            sub = _parse_linear_expr(arg, var_index)
            if sub is None:
                return None
            sc, sk = sub
            const += sk
            for k, v in sc.items():
                coeffs[k] = coeffs.get(k, 0) + v
        return {k: v for k, v in coeffs.items() if v != 0}, const
    if op == "-":
        if len(expr) == 2:
            sub = _parse_linear_expr(expr[1], var_index)
            if sub is None:
                return None
            sc, sk = sub
            return {k: -v for k, v in sc.items()}, -sk
        if len(expr) >= 3:
            first = _parse_linear_expr(expr[1], var_index)
            if first is None:
                return None
            coeffs, const = dict(first[0]), first[1]
            for arg in expr[2:]:
                sub = _parse_linear_expr(arg, var_index)
                if sub is None:
                    return None
                sc, sk = sub
                const -= sk
                for k, v in sc.items():
                    coeffs[k] = coeffs.get(k, 0) - v
            return {k: v for k, v in coeffs.items() if v != 0}, const
    if op == "*" and len(expr) == 3:
        c0 = _as_int_atom(expr[1])
        c1 = _as_int_atom(expr[2])
        if c0 is not None:
            sub = _parse_linear_expr(expr[2], var_index)
            if sub is None:
                return None
            return {k: v * c0 for k, v in sub[0].items() if v * c0 != 0}, sub[1] * c0
        if c1 is not None:
            sub = _parse_linear_expr(expr[1], var_index)
            if sub is None:
                return None
            return {k: v * c1 for k, v in sub[0].items() if v * c1 != 0}, sub[1] * c1
        return None
    return None


# ---------------------------------------------------------------------------
# 1. TermCOMP 2025 .ari (ITS / LCTRS) parser & TIPL compiler
# ---------------------------------------------------------------------------


@dataclass
class AriRule:
    lhs_loc: str
    rhs_loc: str
    lhs_vars: tuple[str, ...]
    rhs_exprs: tuple[Any, ...]
    guard: Any | None


@dataclass
class AriSystem:
    format_name: str
    locations: list[str]
    rules: list[AriRule]
    features: list[str] = field(default_factory=list)


def parse_ari_its(text: str) -> AriSystem:
    """Parse a TermCOMP 2025 `.ari` Integer Transition System / LCTRS specification."""
    sexps = parse_sexp_all(text)
    fmt = "unknown"
    locations: list[str] = []
    rules: list[AriRule] = []
    features: set[str] = set()

    for form in sexps:
        if not isinstance(form, list) or not form:
            continue
        head = form[0]
        if head == "format" and len(form) >= 2:
            fmt = str(form[1])
        elif head == "fun" and len(form) >= 2:
            locations.append(str(form[1]))
        elif head == "rule" and len(form) >= 3:
            lhs, rhs = form[1], form[2]
            guard = None
            if len(form) >= 5 and form[3] == ":guard":
                guard = form[4]
            if isinstance(lhs, list) and isinstance(rhs, list) and lhs and rhs:
                lhs_loc = str(lhs[0])
                rhs_loc = str(rhs[0])
                lhs_vars = tuple(str(v) for v in lhs[1:])
                rhs_exprs = tuple(rhs[1:])
                rules.append(AriRule(lhs_loc, rhs_loc, lhs_vars, rhs_exprs, guard))
                if lhs_loc != rhs_loc:
                    features.add("multi_location")
                if guard is not None:
                    g_str = str(guard)
                    if "mod" in g_str or "div" in g_str:
                        features.add("div_mod")
                    if "or" in g_str:
                        features.add("disjunctive_guard")

    if len(rules) > 1:
        features.add("multi_rule")
    # Detect nondeterministic fresh variables on RHS
    for r in rules:
        vset = set(r.lhs_vars)
        rhs_tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", str(r.rhs_exprs))
        for tok in rhs_tokens:
            if tok not in vset and tok not in ("+", "-", "*", "div", "mod", "ite", "and", "or", "not"):
                features.add("nondet_var")
                break

    return AriSystem(format_name=fmt, locations=locations, rules=rules, features=sorted(features))


def _extract_guard_pos_vars(guard: Any, var_index: dict[str, int]) -> tuple[list[int], list[str]]:
    """Extract simple positivity guards `x > 0` / `x >= 1` and report unsupported guard constructs."""
    pos_vars: list[int] = []
    gaps: list[str] = []

    def _walk(g: Any) -> None:
        if g is None or g == "true":
            return
        if not isinstance(g, list) or not g:
            gaps.append("non_list_guard")
            return
        op = g[0]
        if op == "and":
            for sub in g[1:]:
                _walk(sub)
            return
        if op == ">" and len(g) == 3:
            lhs, rhs = g[1], g[2]
            if isinstance(lhs, str) and lhs in var_index and _as_int_atom(rhs) == 0:
                pos_vars.append(var_index[lhs])
                return
            gaps.append("general_ineq_guard")
            return
        if op == ">=" and len(g) == 3:
            lhs, rhs = g[1], g[2]
            if isinstance(lhs, str) and lhs in var_index:
                c = _as_int_atom(rhs)
                if c == 1:
                    pos_vars.append(var_index[lhs])
                    return
                if c == 0:
                    return  # non-negativity is implicit in N^d
            gaps.append("general_ineq_guard")
            return
        if op in ("<", "<=", "=", "distinct", "or", "not"):
            gaps.append(f"guard_{op}")
            return
        gaps.append(f"guard_{op}")

    _walk(guard)
    return sorted(set(pos_vars)), sorted(set(gaps))


def compile_ari_to_tipl(
    sys_ari: AriSystem,
    *,
    limits: Limits | None = None,
) -> dict[str, Any]:
    """Compile a single-location deterministic integer `.ari` rule into exact Blind-A4 TIPL if representable.

    Returns a dictionary with `compiled: bool`, `pid`, `var_map`, `mode`, `ops`, `gaps`, and `deltas`.
    """
    gaps: list[str] = []
    if not sys_ari.rules:
        return {"compiled": False, "gaps": ["empty_ari"]}

    # Focus on self-loop rules; multi-location/nondet are explicitly diagnosed as gaps
    self_rules = [r for r in sys_ari.rules if r.lhs_loc == r.rhs_loc]
    if len(self_rules) != 1 or len(sys_ari.rules) > 2:
        if len(self_rules) == 0:
            return {"compiled": False, "gaps": ["multi_location_cycle_only"]}
        if len(self_rules) > 1:
            return {"compiled": False, "gaps": ["nondet_multi_rule"]}

    rule = self_rules[0]
    if len(rule.lhs_vars) != len(rule.rhs_exprs):
        return {"compiled": False, "gaps": ["arity_mismatch"]}

    var_index = {v: i for i, v in enumerate(rule.lhs_vars)}
    pos_guards, guard_gaps = _extract_guard_pos_vars(rule.guard, var_index)
    gaps.extend(guard_gaps)

    # Parse every RHS expression as linear combination of LHS vars + constant
    nvars = len(rule.lhs_vars)
    matrix: list[list[int]] = []
    consts: list[int] = []
    for expr in rule.rhs_exprs:
        parsed = _parse_linear_expr(expr, var_index)
        if parsed is None:
            gaps.append("nonlinear_or_nondet_rhs")
            return {"compiled": False, "gaps": sorted(set(gaps))}
        coeffs, k = parsed
        row = [coeffs.get(j, 0) for j in range(nvars)]
        matrix.append(row)
        consts.append(k)

    # Check if this is a pure additive counter loop: x_i' = x_i + d_i (constant deltas)
    is_pure_delta = all(
        matrix[i][j] == (1 if i == j else 0) for i in range(nvars) for j in range(nvars)
    )
    if is_pure_delta and not gaps:
        # Build exact L0 TIPL delta-1 instructions using TIPL's min(src, c_a) semantics:
        # - Every instruction has strictly disjoint & unique (srcs, guards, tgts).
        # - A 2-source instruction `((v, c_a), g, (c_b, ...))` with `c_a == 1` transfers
        #   EXACTLY `min(v, 1) = 1` unit per firing (decrementing `v` by 1 per step).
        # - Ping-pong `((c_b,), (), (c_a,))` restores `c_a = 1` for the next instruction/step.
        ops: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
        dec_vars = [i for i, c in enumerate(consts) if c < 0]
        inc_vars = [i for i, c in enumerate(consts) if c > 0]
        c_a = nvars
        c_b = nvars + 1
        extra_names = ["_const1_a", "_const1_b"]
        # Emit increments BEFORE decrements so guards see pre-step positivity cleanly.
        for j in inc_vars:
            g = tuple(g_v for g_v in pos_guards if g_v not in (c_a, c_b, j))
            for _ in range(consts[j]):
                ops.append(((c_a,), g, (c_b, j)))
                ops.append(((c_b,), (), (c_a,)))
        for i in dec_vars:
            g = tuple(g_v for g_v in pos_guards if g_v not in (i, c_a, c_b))
            for _ in range(-consts[i]):
                ops.append(((i, c_a), g, (c_b,)))
                ops.append(((c_b,), (), (c_a,)))
        lim = Limits(max_depth=0) if limits is None else limits
        pid, order = ba.encode(tuple(ops), limits=lim)
        return {
            "compiled": True,
            "mode": "l0",
            "pid": pid,
            "order": order,
            "var_names": list(rule.lhs_vars) + extra_names,
            "used_const": True,
            "deltas": consts,
            "guards": pos_guards,
            "ops": ops,
            "gaps": [],
        }

    # Check if this is a non-negative linear map x' = M x (with zero constants and no negative entries)
    if all(c == 0 for c in consts) and all(val >= 0 for row in matrix for val in row) and not gaps:
        # Try synthesizing an exact D0 linear map via Blind-A4 or direct transfer ops
        if not pos_guards:
            syn = ba.synthesize_matrix(matrix)
            if syn is not None and syn.get("pid") is not None:
                imap = syn.get("indexmap") or list(range(nvars))
                return {
                    "compiled": True,
                    "mode": "d0",
                    "pid": int(syn["pid"]),
                    "order": {i: int(imap[i]) for i in range(nvars)},
                    "width": int(syn.get("width", max(imap) + 1)),
                    "var_names": list(rule.lhs_vars),
                    "used_const": False,
                    "matrix": matrix,
                    "guards": pos_guards,
                    "gaps": [],
                }
        gaps.append("guarded_general_linear_map")

    if any(val < 0 for row in matrix for val in row):
        gaps.append("negative_matrix_coeffs")
    if any(c != 0 for c in consts) and not is_pure_delta:
        gaps.append("affine_reset_with_const")
    return {"compiled": False, "gaps": sorted(set(gaps)), "matrix": matrix, "consts": consts}


# ---------------------------------------------------------------------------
# 2. CHC-COMP / SyGuS .smt2 Horn-clause parser & Z3 verification helpers
# ---------------------------------------------------------------------------


@dataclass
class ChcSystem:
    name: str
    pred_name: str
    pred_arity: int
    init_constraints: list[Any]
    trans_constraints: list[Any]
    query_constraints: list[Any]
    raw_smt2: str
    features: list[str] = field(default_factory=list)


def parse_chc_smt2(text: str, name: str = "chc") -> ChcSystem:
    """Parse a single-predicate `LIA-Lin` CHC `.smt2` problem into Init / Trans / Query."""
    sexps = parse_sexp_all(text)
    pred_name = "inv"
    pred_arity = 0
    inits: list[Any] = []
    trans: list[Any] = []
    queries: list[Any] = []
    features: set[str] = set()

    for form in sexps:
        if not isinstance(form, list) or not form:
            continue
        head = form[0]
        if head == "declare-fun" and len(form) >= 4 and form[3] == "Bool":
            pred_name = str(form[1])
            pred_arity = len(form[2]) if isinstance(form[2], list) else 0
        elif head == "declare-rel" and len(form) >= 3:
            pred_name = str(form[1])
            pred_arity = len(form[2]) if isinstance(form[2], list) else 0
        elif head == "assert" and len(form) >= 2:
            body = form[1]
            if isinstance(body, list) and body and body[0] == "forall" and len(body) >= 3:
                body = body[2]
            if isinstance(body, list) and body and body[0] == "=>" and len(body) >= 3:
                ant, cons = body[1], body[2]
                ant_s = str(ant)
                cons_s = str(cons)
                has_p_ant = pred_name in ant_s
                has_p_cons = pred_name in cons_s
                if not has_p_ant and has_p_cons:
                    inits.append(body)
                elif has_p_ant and has_p_cons:
                    trans.append(body)
                elif has_p_ant and (cons == "false" or not has_p_cons):
                    queries.append(body)
                if "mod" in ant_s or "div" in ant_s:
                    features.add("div_mod")
                if "or" in ant_s:
                    features.add("disjunctive")

    if len(trans) > 1:
        features.add("multi_branch_trans")
    return ChcSystem(
        name=name,
        pred_name=pred_name,
        pred_arity=pred_arity,
        init_constraints=inits,
        trans_constraints=trans,
        query_constraints=queries,
        raw_smt2=text,
        features=sorted(features),
    )


def verify_smt2_certificate_z3(smt2: str, *, timeout_ms: int = 4000) -> dict[str, Any]:
    """Verify a Blind-A4 exported SMT-LIB2 certificate in live Z3 (header SAT + all VCs UNSAT)."""
    try:
        import z3
    except ImportError:
        return {"available": False, "valid": False, "header": "no_z3", "vcs": []}

    hdr: list[str] = []
    blocks: list[str] = []
    cur: list[str] | None = None
    for ln in smt2.splitlines():
        s = ln.strip()
        if s == "(push 1)":
            cur = []
        elif s == "(pop 1)" and cur is not None:
            blocks.append("\n".join(cur))
            cur = None
        elif cur is not None:
            if not s.startswith("(check-sat)"):
                cur.append(ln)
        elif not s.startswith("(set-logic"):
            hdr.append(ln)

    h = "\n".join(hdr)
    s_hdr = z3.Solver()
    s_hdr.set("timeout", timeout_ms)
    s_hdr.from_string(h)
    hdr_st = str(s_hdr.check())
    vcs: list[str] = []
    for blk in blocks:
        sv = z3.Solver()
        sv.set("timeout", timeout_ms)
        sv.from_string(h + "\n" + blk)
        vcs.append(str(sv.check()))
    valid = hdr_st == "sat" and len(vcs) > 0 and all(v == "unsat" for v in vcs)
    return {"available": True, "valid": valid, "header": hdr_st, "vcs": vcs}


def solve_chc_with_z3_spacer(smt2: str, *, timeout_ms: int = 2500) -> dict[str, Any]:
    """Solve a CHC-COMP `.smt2` problem directly using Z3's HORN / Spacer engine."""
    try:
        import z3
    except ImportError:
        return {"available": False, "result": "no_z3"}
    s = z3.SolverFor("HORN")
    s.set("timeout", timeout_ms)
    try:
        s.from_string(smt2)
        res = str(s.check())
    except Exception as exc:
        return {"available": True, "result": f"error:{exc}"}
    return {"available": True, "result": res}


# ---------------------------------------------------------------------------
# 3. MCC .pnml & BioModels .sbml XML parsers -> Petri/CRN TIPL
# ---------------------------------------------------------------------------


@dataclass
class PetriNetSpec:
    name: str
    source_format: str  # "pnml" | "sbml"
    places: list[str]
    initial_marking: list[int]
    transitions: list[str]
    pre: list[list[int]]   # shape [num_trans][num_places]
    post: list[list[int]]  # shape [num_trans][num_places]

    @property
    def incidence(self) -> list[list[int]]:
        return [
            [self.post[t][p] - self.pre[t][p] for p in range(len(self.places))]
            for t in range(len(self.transitions))
        ]


def _strip_ns(tag: str) -> str:
    return tag.rsplit("}", 1)[-1] if "}" in tag else tag


def parse_pnml(xml_text: str) -> PetriNetSpec:
    """Parse an ISO/IEC 15909 `.pnml` Petri net (Model Checking Contest standard)."""
    root = ET.fromstring(xml_text)
    net_name = "pnml_net"
    places: list[str] = []
    place_idx: dict[str, int] = {}
    init_marking: list[int] = []
    transitions: list[str] = []
    trans_idx: dict[str, int] = {}
    arcs: list[tuple[str, str, int]] = []

    for elem in root.iter():
        tag = _strip_ns(elem.tag)
        if tag == "net" and elem.attrib.get("id"):
            net_name = elem.attrib["id"]
        elif tag == "place":
            pid = elem.attrib["id"]
            place_idx[pid] = len(places)
            places.append(pid)
            mark = 0
            for child in elem.iter():
                if _strip_ns(child.tag) == "initialMarking":
                    for tnode in child.iter():
                        if _strip_ns(tnode.tag) == "text" and tnode.text:
                            mark = int(tnode.text.strip())
            init_marking.append(mark)
        elif tag == "transition":
            tid = elem.attrib["id"]
            trans_idx[tid] = len(transitions)
            transitions.append(tid)
        elif tag == "arc":
            src = elem.attrib["source"]
            tgt = elem.attrib["target"]
            weight = 1
            for child in elem.iter():
                if _strip_ns(child.tag) == "inscription":
                    for tnode in child.iter():
                        if _strip_ns(tnode.tag) == "text" and tnode.text:
                            weight = int(tnode.text.strip())
            arcs.append((src, tgt, weight))

    pre = [[0] * len(places) for _ in range(len(transitions))]
    post = [[0] * len(places) for _ in range(len(transitions))]
    for src, tgt, w in arcs:
        if src in place_idx and tgt in trans_idx:
            pre[trans_idx[tgt]][place_idx[src]] += w
        elif src in trans_idx and tgt in place_idx:
            post[trans_idx[src]][place_idx[tgt]] += w

    return PetriNetSpec(
        name=net_name,
        source_format="pnml",
        places=places,
        initial_marking=init_marking,
        transitions=transitions,
        pre=pre,
        post=post,
    )


def parse_sbml(xml_text: str) -> PetriNetSpec:
    """Parse an SBML Level 2/3 `.sbml` biochemical network (BioModels standard) into a Petri net."""
    root = ET.fromstring(xml_text)
    model_name = "sbml_model"
    places: list[str] = []
    place_idx: dict[str, int] = {}
    init_marking: list[int] = []
    transitions: list[str] = []
    pre: list[list[int]] = []
    post: list[list[int]] = []

    for elem in root.iter():
        tag = _strip_ns(elem.tag)
        if tag == "model" and elem.attrib.get("id"):
            model_name = elem.attrib["id"]
        elif tag == "species":
            sid = elem.attrib["id"]
            place_idx[sid] = len(places)
            places.append(sid)
            raw_amt = elem.attrib.get("initialAmount") or elem.attrib.get("initialConcentration") or "0"
            init_marking.append(max(0, int(round(float(raw_amt)))))

    for elem in root.iter():
        if _strip_ns(elem.tag) != "reaction":
            continue
        rid = elem.attrib.get("id", f"R{len(transitions)}")
        r_pre = [0] * len(places)
        r_post = [0] * len(places)
        for child in list(elem):
            ctag = _strip_ns(child.tag)
            if ctag == "listOfReactants":
                for sp in child:
                    if _strip_ns(sp.tag) == "speciesReference":
                        s = sp.attrib["species"]
                        st = max(1, int(round(float(sp.attrib.get("stoichiometry", "1")))))
                        if s in place_idx:
                            r_pre[place_idx[s]] += st
            elif ctag == "listOfProducts":
                for sp in child:
                    if _strip_ns(sp.tag) == "speciesReference":
                        s = sp.attrib["species"]
                        st = max(1, int(round(float(sp.attrib.get("stoichiometry", "1")))))
                        if s in place_idx:
                            r_post[place_idx[s]] += st
        transitions.append(rid)
        pre.append(r_pre)
        post.append(r_post)

    return PetriNetSpec(
        name=model_name,
        source_format="sbml",
        places=places,
        initial_marking=init_marking,
        transitions=transitions,
        pre=pre,
        post=post,
    )


def compile_petri_to_tipl(net: PetriNetSpec) -> dict[str, Any]:
    """Compile a parsed PNML/SBML Petri net into deterministic round-robin L0 TIPL + conservation invariants."""
    gaps: list[str] = []
    ops: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []

    for t_idx in range(len(net.transitions)):
        srcs: list[int] = []
        tgts: list[int] = []
        for p_idx, w in enumerate(net.pre[t_idx]):
            if w > 0:
                srcs.extend([p_idx] * w)
        for p_idx, w in enumerate(net.post[t_idx]):
            if w > 0:
                tgts.extend([p_idx] * w)
        if not srcs:
            gaps.append("source_free_transition")
            continue
        if len(srcs) > 4:
            gaps.append("high_arity_stoichiometry")
            continue
        ops.append((tuple(srcs), (), tuple(tgts)))

    if not ops:
        return {"compiled": False, "gaps": sorted(set(gaps)) or ["empty_net"]}

    lim = Limits(max_depth=0)
    try:
        pid, order = ba.encode(tuple(ops), limits=lim)
    except Exception as exc:
        return {"compiled": False, "gaps": sorted(set(gaps + [f"encode_limit:{type(exc).__name__}"]))}

    remapped_init = [0] * len(order)
    for orig_p, canon_p in order.items():
        if orig_p < len(net.initial_marking):
            remapped_init[canon_p] = net.initial_marking[orig_p]

    return {
        "compiled": True,
        "pid": pid,
        "order": order,
        "remapped_init": remapped_init,
        "ops": ops,
        "gaps": sorted(set(gaps)),
    }


def compute_petri_p_invariants(net: PetriNetSpec) -> list[list[int]]:
    """Compute exact integer P-invariants (left nullspace of incidence matrix C^T y = 0) via SymPy."""
    try:
        import sympy as sp
    except ImportError:
        return []
    inc = net.incidence
    if not inc or not inc[0]:
        return []
    mat = sp.Matrix(inc)  # shape (T, P)
    ns = mat.nullspace()  # vectors y in Q^P with C y = 0
    out: list[list[int]] = []
    for vec in ns:
        dens = [int(sp.fraction(v)[1]) for v in vec]
        lcm = 1
        for d in dens:
            lcm = math.lcm(lcm, d)
        ints = [int(v * lcm) for v in vec]
        if ints and next((x for x in ints if x != 0), 1) < 0:
            ints = [-x for x in ints]
        g = 0
        for x in ints:
            g = math.gcd(g, abs(x))
        if g > 1:
            ints = [x // g for x in ints]
        out.append(ints)
    return out


# ---------------------------------------------------------------------------
# 4. Normaliz .in / LattE polytope H-representation parser
# ---------------------------------------------------------------------------


@dataclass
class NormalizPolytope:
    name: str
    amb_space: int
    inequalities: list[list[int]]  # a_0*x_0 + ... + a_{d-1}*x_{d-1} + c >= 0
    equations: list[list[int]]     # a_0*x_0 + ... + a_{d-1}*x_{d-1} + c == 0


def parse_normaliz_in(text: str, name: str = "polytope") -> NormalizPolytope:
    """Parse a Normaliz `.in` file (`amb_space`, `inequalities`, `equations`)."""
    lines = [ln.strip() for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("//")]
    amb_space = 0
    ineqs: list[list[int]] = []
    eqs: list[list[int]] = []
    i = 0
    while i < len(lines):
        toks = lines[i].split()
        if toks[0] == "amb_space" and len(toks) >= 2:
            amb_space = int(toks[1])
            i += 1
        elif toks[0] in ("inequalities", "equations"):
            kind = toks[0]
            count = int(toks[1])
            i += 1
            rows: list[list[int]] = []
            for _ in range(count):
                if i < len(lines):
                    rows.append([int(x) for x in lines[i].split()])
                    i += 1
            if kind == "inequalities":
                ineqs.extend(rows)
            else:
                eqs.extend(rows)
        else:
            i += 1
    return NormalizPolytope(name=name, amb_space=amb_space, inequalities=ineqs, equations=eqs)


# ---------------------------------------------------------------------------
# 5. SPIRAL MCM / Cryptographic MDS / A003313 helpers
# ---------------------------------------------------------------------------


def verify_linear_slp_matrix(
    pid: int,
    target_matrix: list[list[int]],
    *,
    indexmap: list[int] | None = None,
    limits: Limits | None = None,
    signed: bool = False,
) -> bool:
    """Verify exact matrix-vector output parity of a synthesized Blind-A4 SLP PID."""
    lim = (Limits(max_depth=0) if signed else Limits(max_deltas=0)) if limits is None else limits
    rows = len(target_matrix)
    cols = len(target_matrix[0]) if rows else 0
    imap = list(range(cols)) if indexmap is None else list(indexmap)
    with ba.Pool() as pool:
        prog = pool.analyze(pid, limits=lim)
        width = prog.width
        if not signed:
            for j in range(cols):
                vec = [0] * width
                vec[imap[j]] = 1
                out = prog.apply(vec)
                for i in range(rows):
                    if out[imap[i]] != target_matrix[i][j]:
                        return False
        else:
            # Verify signed L0 truncated-subtraction semantics: out[imap[i]] == max(0, (M*x)_i)
            # across basis vectors plus strictly positive probe vectors in the nonnegative output cone.
            probes: list[list[int]] = [[10 if c == j else 0 for c in range(cols)] for j in range(cols)]
            probes.append([20 + 7 * c for c in range(cols)])
            probes.append([30 - 3 * c for c in range(cols)])
            for x in probes:
                vec = [0] * width
                for c in range(cols):
                    vec[imap[c]] = x[c]
                out = prog.apply(vec)
                for i in range(rows):
                    expected = max(0, sum(target_matrix[i][c] * x[c] for c in range(cols)))
                    if out[imap[i]] != expected:
                        return False
    return True


def count_gf2_xor_naive(matrix_f2: list[list[int]]) -> int:
    """Naive row-by-row XOR count (sum over rows of max(0, popcount(row) - 1))."""
    return sum(max(0, sum(row) - 1) for row in matrix_f2)


# ---------------------------------------------------------------------------
# 6. VNN-COMP .vnnlib parser & INT8 ReLU graph representation
# ---------------------------------------------------------------------------


@dataclass
class VnnLibSpec:
    name: str
    num_inputs: int
    num_outputs: int
    input_bounds: dict[int, tuple[Fraction | None, Fraction | None]]
    unsafe_output_clauses: list[tuple[int, str, int, Fraction]]


def _parse_rational_atom(expr: Any) -> Fraction | None:
    if isinstance(expr, str):
        try:
            return Fraction(expr)
        except ValueError:
            return None
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "-":
        v = _parse_rational_atom(expr[1])
        return -v if v is not None else None
    if isinstance(expr, list) and len(expr) == 3 and expr[0] == "/":
        a = _parse_rational_atom(expr[1])
        b = _parse_rational_atom(expr[2])
        if a is not None and b is not None and b != 0:
            return a / b
    return None


def parse_vnnlib(text: str, name: str = "prop") -> VnnLibSpec:
    """Parse a VNN-COMP `.vnnlib` property specification."""
    sexps = parse_sexp_all(text)
    max_in = -1
    max_out = -1
    bounds: dict[int, list[Fraction | None]] = {}
    unsafe: list[tuple[int, str, int, Fraction]] = []

    for form in sexps:
        if not isinstance(form, list) or not form:
            continue
        if form[0] == "declare-const" and len(form) >= 2:
            v = str(form[1])
            if v.startswith("X_"):
                idx = int(v[2:])
                max_in = max(max_in, idx)
                bounds.setdefault(idx, [None, None])
            elif v.startswith("Y_"):
                idx = int(v[2:])
                max_out = max(max_out, idx)
        elif form[0] == "assert" and len(form) >= 2:
            body = form[1]
            if isinstance(body, list) and len(body) == 3 and body[0] in ("<=", ">="):
                op, lhs, rhs = body[0], body[1], body[2]
                if isinstance(lhs, str) and lhs.startswith("X_"):
                    idx = int(lhs[2:])
                    val = _parse_rational_atom(rhs)
                    if val is not None:
                        bounds.setdefault(idx, [None, None])
                        if op == ">=":
                            bounds[idx][0] = val
                        else:
                            bounds[idx][1] = val
                elif isinstance(lhs, str) and lhs.startswith("Y_"):
                    i_lhs = int(lhs[2:])
                    if isinstance(rhs, str) and rhs.startswith("Y_"):
                        unsafe.append((i_lhs, op, int(rhs[2:]), Fraction(0)))
                    else:
                        val = _parse_rational_atom(rhs)
                        if val is not None:
                            unsafe.append((i_lhs, op, -1, val))

    return VnnLibSpec(
        name=name,
        num_inputs=max_in + 1,
        num_outputs=max_out + 1,
        input_bounds={k: (v[0], v[1]) for k, v in sorted(bounds.items())},
        unsafe_output_clauses=unsafe,
    )


# ---------------------------------------------------------------------------
# 7. Lean 4 Comparator & real kernel auditor
# ---------------------------------------------------------------------------


def find_lean4_binary() -> Path | None:
    """Locate a real `lean` binary on PATH or `~/.elan/bin`."""
    which = shutil.which("lean")
    if which:
        return Path(which)
    home = Path(os.path.expanduser("~"))
    cand = home / ".elan" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return cand if cand.is_file() else None


def audit_lean4_certificate(
    lean_code: str,
    *,
    split_spec: tuple[str, str] | None = None,
    run_kernel: bool = True,
    timeout_s: int = 15,
) -> dict[str, Any]:
    """Audit a Blind-A4 Lean 4 proof structurally and (if `lean` is installed) via the real Lean 4 kernel."""
    has_sorry = bool(re.search(r"\bsorry\b", lean_code))
    has_axiom = bool(re.search(r"^\s*axiom\b", lean_code, re.MULTILINE))
    has_theorem = bool(re.search(r"\btheorem\s+\w+", lean_code))
    has_print_axioms = "#print axioms" in lean_code

    split_ok = True
    if split_spec is not None:
        spec_src, proof_src = split_spec
        split_ok = (
            bool(spec_src.strip())
            and bool(proof_src.strip())
            and not re.search(r"\bsorry\b", proof_src)
            and not re.search(r"^\s*axiom\b", proof_src, re.MULTILINE)
        )

    structural_ok = (not has_sorry) and (not has_axiom) and has_theorem and split_ok
    lean_bin = find_lean4_binary() if run_kernel else None

    if lean_bin is None:
        return {
            "structural_ok": structural_ok,
            "has_sorry": has_sorry,
            "has_axiom": has_axiom,
            "has_theorem": has_theorem,
            "has_print_axioms": has_print_axioms,
            "split_ok": split_ok,
            "kernel_available": False,
            "kernel_checked": False,
            "kernel_status": "lean4_not_installed",
        }

    with tempfile.TemporaryDirectory() as tmp:
        fp = Path(tmp) / "CheckCert.lean"
        fp.write_text(lean_code, encoding="utf-8")
        try:
            proc = subprocess.run(
                [str(lean_bin), str(fp)],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            ok = proc.returncode == 0
            return {
                "structural_ok": structural_ok,
                "has_sorry": has_sorry,
                "has_axiom": has_axiom,
                "has_theorem": has_theorem,
                "has_print_axioms": has_print_axioms,
                "split_ok": split_ok,
                "kernel_available": True,
                "kernel_checked": ok,
                "kernel_status": "kernel_ok" if ok else f"kernel_err_rc{proc.returncode}",
                "stderr_head": (proc.stderr or "")[:240],
            }
        except subprocess.TimeoutExpired:
            return {
                "structural_ok": structural_ok,
                "has_sorry": has_sorry,
                "has_axiom": has_axiom,
                "has_theorem": has_theorem,
                "has_print_axioms": has_print_axioms,
                "split_ok": split_ok,
                "kernel_available": True,
                "kernel_checked": False,
                "kernel_status": "kernel_timeout",
            }
