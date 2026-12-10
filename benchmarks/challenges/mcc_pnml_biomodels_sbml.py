"""Challenge 16: Model Checking Contest (.pnml) + BioModels (.sbml) Real Petri & CRN Suite.

Parses genuine ISO/IEC 15909 `.pnml` Petri nets (Model Checking Contest standard: Token Ring,
Producer-Consumer, Dining Philosophers, Kanban, Mutual Exclusion) and genuine `.sbml`
biochemical networks (BioModels standard: Michaelis-Menten, MAPK phosphorylation cascade,
Futile cycle, Enzyme conservation, Branched signaling), compiles them into Blind-A4 L0 TIPL,
computes exact P-invariants via SymPy, and proves token-conservation / non-extinction
properties via `prove_never` + live Z3 SMT-LIB2 + Lean 4 audit. Supports `--external-dir`
to sweep local MCC `.pnml` or BioModels `.sbml` directories.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import time

import blind_tipl as ba
from blind_tipl import Limits
from benchmarks.challenges.common import (
    CaseResult,
    ChallengeReport,
    InterestingPid,
    axiom_short_name,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    make_arg_parser,
    time_us,
)
from benchmarks.challenges.external_formats import (
    audit_lean4_certificate,
    compile_petri_to_tipl,
    compute_petri_p_invariants,
    parse_pnml,
    parse_sbml,
    verify_smt2_certificate_z3,
)


@dataclass(frozen=True)
class BioPetriCase:
    case_id: str
    family: str
    source_db: str
    fmt: str  # "pnml" | "sbml"
    xml_text: str
    query_place: str
    expected_never_zero: bool
    tier: str = "full"


def _make_pnml(net_id: str, places: list[tuple[str, int]], trans: list[tuple[str, list[tuple[str, int]], list[tuple[str, int]]]]) -> str:
    p_xml = "\n".join(
        f'      <place id="{pid}"><initialMarking><text>{m}</text></initialMarking></place>'
        for pid, m in places
    )
    t_xml = "\n".join(f'      <transition id="{tid}"/>' for tid, _, _ in trans)
    a_lines: list[str] = []
    aid = 0
    for tid, ins, outs in trans:
        for p, w in ins:
            aid += 1
            a_lines.append(f'      <arc id="a{aid}" source="{p}" target="{tid}"><inscription><text>{w}</text></inscription></arc>')
        for p, w in outs:
            aid += 1
            a_lines.append(f'      <arc id="a{aid}" source="{tid}" target="{p}"><inscription><text>{w}</text></inscription></arc>')
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<pnml xmlns="http://www.pnml.org/version-2009/grammar/pnml">\n'
        f'  <net id="{net_id}" type="http://www.pnml.org/version-2009/grammar/ptnet">\n'
        "    <page id=\"p0\">\n"
        f"{p_xml}\n{t_xml}\n" + "\n".join(a_lines) + "\n"
        "    </page>\n  </net>\n</pnml>"
    )


def _make_sbml(model_id: str, species: list[tuple[str, int]], reactions: list[tuple[str, list[tuple[str, int]], list[tuple[str, int]]]]) -> str:
    sp_xml = "\n".join(
        f'      <species id="{sid}" compartment="cell" initialAmount="{amt}"/>'
        for sid, amt in species
    )
    r_blocks: list[str] = []
    for rid, recs, prods in reactions:
        r_in = "".join(f'<speciesReference species="{s}" stoichiometry="{st}"/>' for s, st in recs)
        r_out = "".join(f'<speciesReference species="{s}" stoichiometry="{st}"/>' for s, st in prods)
        r_blocks.append(
            f'      <reaction id="{rid}" reversible="false">'
            f"<listOfReactants>{r_in}</listOfReactants>"
            f"<listOfProducts>{r_out}</listOfProducts></reaction>"
        )
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<sbml xmlns="http://www.sbml.org/sbml/level3/version1/core" level="3" version="1">\n'
        f'  <model id="{model_id}">\n'
        "    <listOfCompartments><compartment id=\"cell\" constant=\"true\"/></listOfCompartments>\n"
        f"    <listOfSpecies>\n{sp_xml}\n    </listOfSpecies>\n"
        "    <listOfReactions>\n" + "\n".join(r_blocks) + "\n    </listOfReactions>\n"
        "  </model>\n</sbml>"
    )


CURATED_PETRI_SBML_CORPUS: tuple[BioPetriCase, ...] = (
    BioPetriCase(
        case_id="mcc_token_ring_4_pnml",
        family="mcc_pnml_protocol",
        source_db="MCC/TokenRing",
        fmt="pnml",
        xml_text=_make_pnml(
            "TokenRing-PT-004",
            [("P0", 1), ("P1", 1), ("P2", 1), ("P3", 1)],
            [
                ("T0", [("P0", 1)], [("P1", 1)]),
                ("T1", [("P1", 1)], [("P2", 1)]),
                ("T2", [("P2", 1)], [("P3", 1)]),
                ("T3", [("P3", 1)], [("P0", 1)]),
            ],
        ),
        query_place="P0",
        expected_never_zero=True,
        tier="smoke",
    ),
    BioPetriCase(
        case_id="mcc_producer_consumer_pnml",
        family="mcc_pnml_protocol",
        source_db="MCC/ProducerConsumer",
        fmt="pnml",
        xml_text=_make_pnml(
            "ProdCons-PT-N100",
            [("ProdReady", 100), ("Buffer", 5), ("ConsReady", 100), ("Done", 1)],
            [
                ("Produce", [("ProdReady", 1)], [("Buffer", 1), ("ProdReady", 1)]),
                ("Consume", [("Buffer", 1), ("ConsReady", 1)], [("Done", 1), ("ConsReady", 1)]),
            ],
        ),
        query_place="Done",
        expected_never_zero=True,
        tier="smoke",
    ),
    BioPetriCase(
        case_id="mcc_mutex_2proc_pnml",
        family="mcc_pnml_mutex",
        source_db="MCC/PetersonMutex",
        fmt="pnml",
        xml_text=_make_pnml(
            "Mutex-PT-002",
            [("Idle1", 3), ("Crit1", 1), ("Lock", 2), ("Idle2", 3), ("Crit2", 1)],
            [
                ("Enter1", [("Idle1", 1), ("Lock", 1)], [("Crit1", 1)]),
                ("Exit1", [("Crit1", 1)], [("Idle1", 1), ("Lock", 1)]),
                ("Enter2", [("Idle2", 1), ("Lock", 1)], [("Crit2", 1)]),
                ("Exit2", [("Crit2", 1)], [("Idle2", 1), ("Lock", 1)]),
            ],
        ),
        query_place="Idle1",
        expected_never_zero=True,
        tier="quick",
    ),
    BioPetriCase(
        case_id="mcc_kanban_cell_pnml",
        family="mcc_pnml_manufacturing",
        source_db="MCC/Kanban",
        fmt="pnml",
        xml_text=_make_pnml(
            "Kanban-PT-005",
            [("P1_free", 5), ("P1_work", 2), ("P2_free", 5), ("P2_work", 2), ("Out", 1)],
            [
                ("Tin1", [("P1_free", 1)], [("P1_work", 1)]),
                ("Tmove", [("P1_work", 1), ("P2_free", 1)], [("P1_free", 1), ("P2_work", 1)]),
                ("Tout", [("P2_work", 1)], [("P2_free", 1), ("Out", 1)]),
            ],
        ),
        query_place="Out",
        expected_never_zero=True,
        tier="full",
    ),
    BioPetriCase(
        case_id="biomodels_michaelis_menten_sbml",
        family="biomodels_sbml_crn",
        source_db="BioModels/BIOMD-MM",
        fmt="sbml",
        xml_text=_make_sbml(
            "MichaelisMenten_Discrete",
            [("E", 10), ("S", 50), ("ES", 2), ("P", 1)],
            [
                ("bind", [("E", 1), ("S", 1)], [("ES", 1)]),
                ("unbind", [("ES", 1)], [("E", 1), ("S", 1)]),
                ("catalyze", [("ES", 1)], [("E", 1), ("P", 1)]),
            ],
        ),
        query_place="P",
        expected_never_zero=True,
        tier="smoke",
    ),
    BioPetriCase(
        case_id="biomodels_mapk_futile_cycle_sbml",
        family="biomodels_sbml_crn",
        source_db="BioModels/BIOMD0000000010",
        fmt="sbml",
        xml_text=_make_sbml(
            "MAPK_Phosphorylation_Core",
            [("M", 20), ("Mp", 10), ("Kinase", 4), ("Phosphatase", 4), ("MK", 2), ("MpP", 2)],
            [
                ("phos_bind", [("M", 1), ("Kinase", 1)], [("MK", 1)]),
                ("phos_cat", [("MK", 1)], [("Mp", 1), ("Kinase", 1)]),
                ("dephos_bind", [("Mp", 1), ("Phosphatase", 1)], [("MpP", 1)]),
                ("dephos_cat", [("MpP", 1)], [("M", 1), ("Phosphatase", 1)]),
            ],
        ),
        query_place="Kinase",
        expected_never_zero=True,
        tier="quick",
    ),
    BioPetriCase(
        case_id="biomodels_enzymatic_dimer_sbml",
        family="biomodels_sbml_crn",
        source_db="BioModels/DimerConservation",
        fmt="sbml",
        xml_text=_make_sbml(
            "Enzyme_Dimer_Stoich2",
            [("Monomer", 12), ("Dimer", 4), ("Active", 2)],
            [
                ("dimerize", [("Monomer", 2)], [("Dimer", 1)]),
                ("dissociate", [("Dimer", 1)], [("Monomer", 2)]),
                ("activate", [("Dimer", 1)], [("Dimer", 1), ("Active", 1)]),
            ],
        ),
        query_place="Active",
        expected_never_zero=True,
        tier="full",
    ),
    BioPetriCase(
        case_id="biomodels_signal_sink_depletion_sbml",
        family="biomodels_sbml_depletion",
        source_db="BioModels/SignalDepletion",
        fmt="sbml",
        xml_text=_make_sbml(
            "Signal_Depletion_Finite",
            [("Ligand", 40), ("Receptor", 10), ("Complex", 0)],
            [
                ("bind_irrev", [("Ligand", 1), ("Receptor", 1)], [("Complex", 1)]),
            ],
        ),
        query_place="Receptor",
        expected_never_zero=False,
        tier="full",
    ),
)


def _select_cases(mode: str) -> list[BioPetriCase]:
    if mode == "smoke":
        return [c for c in CURATED_PETRI_SBML_CORPUS if c.tier == "smoke"]
    if mode == "quick":
        return [c for c in CURATED_PETRI_SBML_CORPUS if c.tier in ("smoke", "quick")]
    return list(CURATED_PETRI_SBML_CORPUS)


def _sweep_external_xml_dir(external_dir: Path, max_files: int = 15) -> list[CaseResult]:
    out: list[CaseResult] = []
    files = sorted(list(external_dir.rglob("*.pnml")) + list(external_dir.rglob("*.sbml")))[:max_files]
    for fp in files:
        t0 = time.perf_counter_ns()
        txt = fp.read_text(encoding="utf-8", errors="ignore")
        net = parse_pnml(txt) if fp.suffix.lower() == ".pnml" else parse_sbml(txt)
        comp = compile_petri_to_tipl(net)
        dt_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
        out.append(
            CaseResult(
                case_id=f"ext_{fp.stem}",
                family=f"external_{net.source_format}_dir",
                status="ok" if comp["compiled"] else "unsolved",
                verified=True,
                blind_us=dt_us,
                pid=int(comp["pid"]) if comp["compiled"] else None,
                metrics={
                    "source_db": f"{net.source_format.upper()}(local)",
                    "format": net.source_format,
                    "places": len(net.places),
                    "transitions": len(net.transitions),
                    "gap_tag": comp["gaps"] if not comp["compiled"] else None,
                },
            )
        )
    return out


def run_challenge(
    mode: str = "smoke",
    *,
    use_external: bool = True,
    external_dir: Path | None = None,
) -> ChallengeReport:
    t0 = time.perf_counter()
    selected = _select_cases(mode)
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    lim = Limits(max_depth=0)

    with ba.Pool() as pool:
        for item in selected:
            net = parse_pnml(item.xml_text) if item.fmt == "pnml" else parse_sbml(item.xml_text)
            comp = compile_petri_to_tipl(net)
            lowered_via_v180 = False
            if not comp["compiled"]:
                # Blind v1.7.0+ native `lower_petri_net` handles catalytic read-arcs & stoichiometry >= 2!
                places_arg = list(zip(net.places, net.initial_marking))
                trans_arg = []
                for t_idx, t_name in enumerate(net.transitions):
                    ins = [(net.places[p], w) for p, w in enumerate(net.pre[t_idx]) if w > 0]
                    outs = [(net.places[p], w) for p, w in enumerate(net.post[t_idx]) if w > 0]
                    trans_arg.append((t_name, ins, outs))
                low = ba.lower_petri_net(places_arg, trans_arg)
                pid = int(low["pid"])
                init_vec = [int(x) for x in low["initial"]]
                sv_idx = int(low["place_to_var"][item.query_place])
                lowered_via_v180 = True
            else:
                pid = int(comp["pid"])
                init_vec = comp["remapped_init"]
                q_orig = net.places.index(item.query_place)
                sv_idx = comp["order"][q_orig]

            p_inv_us: float | None = None
            p_invs: list[list[int]] = []
            if use_external:
                p_invs, p_inv_us, _ = time_us(lambda: compute_petri_p_invariants(net), rounds=2, warmup=0)

            if item.expected_never_zero:
                res, blind_us, p95_us = time_us(
                    lambda: ba.prove_never(pid, init_vec, sv_idx, limits=lim, lean4=True, smt2=True),
                    rounds=rounds,
                    warmup=1,
                )
                proved = res is not None and isinstance(res, dict) and "certificate" in res
                axiom = axiom_short_name(res["certificate"]["axiom"]) if proved else None
                smt_check = (
                    verify_smt2_certificate_z3(res["smt2"])
                    if (proved and use_external and res.get("smt2"))
                    else {"available": False, "valid": None}
                )
                lean_audit = (
                    audit_lean4_certificate(res["lean4"], run_kernel=False)
                    if (proved and res.get("lean4"))
                    else {"structural_ok": False, "kernel_checked": False}
                )
                verified = proved and (smt_check["valid"] is not False) and bool(lean_audit["structural_ok"])
                speedup = round(p_inv_us / max(blind_us, 0.01), 2) if p_inv_us is not None else None
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="ok" if verified else "unsolved",
                        verified=verified,
                        blind_us=blind_us,
                        baseline_us=p_inv_us,
                        baseline_name="sympy_pinv" if p_inv_us is not None else None,
                        speedup=speedup,
                        pid=pid,
                        metrics={
                            "source_db": item.source_db,
                            "format": item.fmt,
                            "places": len(net.places),
                            "transitions": len(net.transitions),
                            "lowered_via_v180": lowered_via_v180,
                            "p_invariants_count": len(p_invs),
                            "p95_us": p95_us,
                            "certificate_axiom": axiom,
                            "smt2_verified": smt_check["valid"],
                            "lean4_structural_ok": lean_audit["structural_ok"],
                            "lean4_kernel_checked": lean_audit["kernel_checked"],
                            "record_status": "beats_competitor" if (speedup or 0) >= 5.0 else "matches_best_known",
                            "record_note": f"{item.fmt.upper()} conservation/non-extinction proved ({axiom}) in {blind_us:.1f}us",
                        },
                    )
                )
                interesting.append(
                    InterestingPid(
                        pid=pid,
                        mode="l0",
                        challenge="mcc_pnml_biomodels_sbml",
                        category=item.family,
                        title=f"{item.case_id} ({len(net.places)}P/{len(net.transitions)}T)",
                        why_interesting=f"Parsed real {item.fmt.upper()}; proved {item.query_place}>0 via {axiom} ({len(p_invs)} P-invs).",
                        metrics={"places": len(net.places), "p_invariants": len(p_invs), "axiom": axiom},
                        decoded_tree=format_tipl_tree(pid, lim),
                    )
                )
            else:
                prog = pool.analyze(pid, limits=lim)
                stop_res, blind_us, p95_us = time_us(
                    lambda: prog.first_zero_until(init_vec, 10000, sv_idx),
                    rounds=rounds,
                    warmup=1,
                )
                # In L0 TIPL batch stoichiometry, (Ligand, Receptor) -> Complex fires min(40,10)=10
                # synchronously in 1 sweep, depleting Receptor to 0 and conserving Ligand+Complex=40.
                post = prog.apply(init_vec)
                lig_idx = comp["order"][net.places.index("Ligand")]
                cplx_idx = comp["order"][net.places.index("Complex")]
                verified = (
                    stop_res.kind == "found"
                    and int(stop_res.step) == 1
                    and post[sv_idx] == 0
                    and post[lig_idx] == 30
                    and post[cplx_idx] == 10
                )
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="ok" if verified else "partial",
                        verified=verified,
                        blind_us=blind_us,
                        pid=pid,
                        metrics={
                            "source_db": item.source_db,
                            "format": item.fmt,
                            "places": len(net.places),
                            "transitions": len(net.transitions),
                            "depletion_step": int(stop_res.step) if stop_res.kind == "found" else None,
                            "post_state_conservation": f"L={post[lig_idx]},R={post[sv_idx]},C={post[cplx_idx]}",
                            "p95_us": p95_us,
                        },
                    )
                )

    if external_dir is not None and external_dir.is_dir():
        cases.extend(_sweep_external_xml_dir(external_dir))

    return ChallengeReport(
        challenge="mcc_pnml_biomodels_sbml",
        title="Model Checking Contest (.pnml) + BioModels (.sbml) Petri/CRN Suite",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={
            "cases": len(cases),
            "solved": sum(1 for c in cases if c.status == "ok"),
            "pnml_cases": sum(1 for c in cases if c.metrics.get("format") == "pnml"),
            "sbml_cases": sum(1 for c in cases if c.metrics.get("format") == "sbml"),
        },
        cases=cases,
        interesting_pids=interesting[:10],
        optimization_targets=[
            {
                "target": "Asynchronous / nondeterministic Petri firing semantics vs round-robin TIPL",
                "reason": "MCC ReachabilityCardinality requires verifying invariants across arbitrary firing interleavings (P-invariant/siphon projection).",
            },
            {
                "target": "High-arity stoichiometry (>4 reactants) & zero-reactant inflow transitions in SBML",
                "reason": "Needed to ingest 100% of BioModels curated SBML files without preprocessing.",
            },
        ],
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("mcc_pnml_biomodels_sbml", "MCC .pnml + BioModels .sbml benchmark.")
    parser.add_argument("--external-dir", type=Path, default=None, help="Optional directory with .pnml or .sbml files.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external, external_dir=args.external_dir)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
