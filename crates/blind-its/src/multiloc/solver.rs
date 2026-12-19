//! Zero-float multi-location CFG solver (`verify_multiloc_its`).
//!
//! Combines:
//! 1. Exact bounded BFS counterexample search (safety traces & concrete termination lassos)
//! 2. Per-location Octagon invariant synthesis (`PerLocOctagon`)
//! 3. Per-location Karr + Farkas Polyhedron invariant synthesis (`PerLocFarkasPolyhedron`)
//! 4. Per-location exact modular residue-set synthesis (`PerLocModular`)
//! 5. Per-location termination synthesis (`FinitePathTermination` + `PerLocRanking`)
//!
//! Every accepted certificate is independently checked by [`verify_multiloc_cert`].

use std::collections::{HashSet, VecDeque};

use crate::solver::{is_unsat, rule_ext_premises};
use crate::solver_search::find_feasible_points;
use crate::{ItsLinExpr, ItsLinIneq};

use super::export::{export_multiloc_lean4, export_multiloc_smt2};
use super::octagon::discover_per_loc_octagon;
use super::polyhedron::discover_per_loc_polyhedron;
use super::ranking::discover_multiloc_termination;
use super::verify::{expr_mod_guard, verify_multiloc_cert};
use super::{
    MultiLocCert, MultiLocIts, MultiLocMode, MultiLocReport, MultiLocSafetyQuery, MultiLocSpec,
    MultiLocVerdict,
};

const MAX_BFS_DEPTH: usize = 24;
const MAX_BFS_STATES: usize = 4096;

type BfsNode = (usize, Vec<i128>, Vec<(usize, Vec<i128>)>, Vec<String>);

/// Verify a [`MultiLocSpec`] (Safety or Termination) using exact zero-float engines,
/// optionally exporting pure-`LIA` SMT-LIB2 and standalone Lean 4.37.0 proof scripts.
#[must_use]
pub fn verify_multiloc_its(
    spec: &MultiLocSpec,
    want_smt2: bool,
    want_lean4: bool,
) -> MultiLocReport {
    if spec.validate().is_err() {
        return MultiLocReport {
            verdict: MultiLocVerdict::Unknown,
            smt2: None,
            lean4: None,
        };
    }

    let verdict = match &spec.mode {
        MultiLocMode::Safety(query) => solve_multiloc_safety(spec, query),
        MultiLocMode::Termination => solve_multiloc_termination(spec),
    };

    let (smt2, lean4) = match &verdict {
        MultiLocVerdict::Safe(cert) | MultiLocVerdict::Terminating(cert) => {
            if !verify_multiloc_cert(spec, cert) {
                return MultiLocReport {
                    verdict: MultiLocVerdict::Unknown,
                    smt2: None,
                    lean4: None,
                };
            }
            (
                want_smt2
                    .then(|| export_multiloc_smt2(spec, cert))
                    .flatten(),
                want_lean4
                    .then(|| export_multiloc_lean4(spec, cert))
                    .flatten(),
            )
        }
        MultiLocVerdict::Counterexample { .. } | MultiLocVerdict::Unknown => (None, None),
    };

    MultiLocReport {
        verdict,
        smt2,
        lean4,
    }
}

fn solve_multiloc_safety(spec: &MultiLocSpec, query: &MultiLocSafetyQuery) -> MultiLocVerdict {
    let its = &spec.its;
    let n = its.num_vars;

    // Fast path: unsatisfiable init_constraints -> vacuously safe.
    if is_unsat(
        n,
        &[],
        &its.init_constraints.ineqs,
        &its.init_constraints.mods,
    ) {
        let cert = MultiLocCert::PerLocOctagon {
            per_loc_bounds: vec![vec![ItsLinIneq::new(vec![0; n], -1)]; its.num_locs],
        };
        if verify_multiloc_cert(spec, &cert) {
            return MultiLocVerdict::Safe(cert);
        }
    }

    // Fast path: bad_loc is syntactically unreachable from init_loc.
    let reach = its.reachable_locs();
    if !reach[query.bad_loc] {
        let per_loc_bounds: Vec<Vec<ItsLinIneq>> = (0..its.num_locs)
            .map(|loc| {
                if reach[loc] {
                    Vec::new()
                } else {
                    vec![ItsLinIneq::new(vec![0; n], -1)]
                }
            })
            .collect();
        let cert = MultiLocCert::PerLocOctagon { per_loc_bounds };
        if verify_multiloc_cert(spec, &cert) {
            return MultiLocVerdict::Safe(cert);
        }
    }

    // Step 1: Fast exact counterexample search (0-step, 1-step symbolic + bounded BFS).
    if let Some(cex) = find_safety_counterexample(its, query) {
        return cex;
    }

    // Step 2: If bad_guard involves modular constraints, try PerLocModular first.
    if !query.all_mods().is_empty() {
        if let Some(cert) = discover_per_loc_modular(spec, query) {
            if verify_multiloc_cert(spec, &cert) {
                return MultiLocVerdict::Safe(cert);
            }
        }
    }

    // Step 3: Per-location Octagon invariant synthesis.
    if let Some(cert) = discover_per_loc_octagon(spec, query) {
        if verify_multiloc_cert(spec, &cert) {
            return MultiLocVerdict::Safe(cert);
        }
    }

    // Step 4: Per-location Karr + Farkas Polyhedron invariant synthesis.
    if let Some(cert) = discover_per_loc_polyhedron(spec, query) {
        if verify_multiloc_cert(spec, &cert) {
            return MultiLocVerdict::Safe(cert);
        }
    }

    // Step 5: Fallback PerLocModular (e.g. parity / congruence refutes a pure-LIA bad_guard).
    if let Some(cert) = discover_per_loc_modular(spec, query) {
        if verify_multiloc_cert(spec, &cert) {
            return MultiLocVerdict::Safe(cert);
        }
    }

    MultiLocVerdict::Unknown
}

fn solve_multiloc_termination(spec: &MultiLocSpec) -> MultiLocVerdict {
    if let Some(cex) = find_termination_lasso(&spec.its) {
        return cex;
    }
    if let Some(cert) = discover_multiloc_termination(spec) {
        if verify_multiloc_cert(spec, &cert) {
            return MultiLocVerdict::Terminating(cert);
        }
    }
    MultiLocVerdict::Unknown
}

// ============================================================================
// Exact Bounded BFS Counterexample & Lasso Finder
// ============================================================================

fn find_safety_counterexample(
    its: &MultiLocIts,
    query: &MultiLocSafetyQuery,
) -> Option<MultiLocVerdict> {
    let n = its.num_vars;
    let bad_full = query.full_bad_guard();

    if its.init_loc == query.bad_loc {
        let mut combined = its.init_constraints.clone();
        combined.ineqs.extend(bad_full.ineqs.iter().cloned());
        combined.mods.extend(bad_full.mods.iter().cloned());
        if let Some(pt) = find_feasible_points(n, &combined, 1).into_iter().next() {
            if its.init_constraints.holds(&pt) == Some(true) && bad_full.holds(&pt) == Some(true) {
                return Some(MultiLocVerdict::Counterexample {
                    trace: vec![(its.init_loc, pt)],
                    rule_names: Vec::new(),
                });
            }
        }
    }

    for (rj, rule) in its.rules.iter().enumerate() {
        if rule.from_loc != its.init_loc
            || rule.to_loc != query.bad_loc
            || !rule.div_witnesses.is_empty()
        {
            continue;
        }
        if let Some(bad_back) = bad_full.compose_update(&rule.update) {
            let mut combined = its.init_constraints.clone();
            let fg = rule.full_guard();
            combined.ineqs.extend(fg.ineqs);
            combined.mods.extend(fg.mods);
            combined.ineqs.extend(bad_back.ineqs);
            combined.mods.extend(bad_back.mods);
            if let Some(pt) = find_feasible_points(n, &combined, 1).into_iter().next() {
                if its.init_constraints.holds(&pt) == Some(true)
                    && rule.full_guard().holds(&pt) == Some(true)
                {
                    if let Some(next) = rule.apply(&pt) {
                        if bad_full.holds(&next) == Some(true) {
                            return Some(MultiLocVerdict::Counterexample {
                                trace: vec![(its.init_loc, pt), (query.bad_loc, next)],
                                rule_names: vec![rule.label(rj)],
                            });
                        }
                    }
                }
            }
        }
    }

    let starts = find_feasible_points(n, &its.init_constraints, 12);
    let mut visited: HashSet<(usize, Vec<i128>)> = HashSet::new();
    let mut queue: VecDeque<BfsNode> = VecDeque::new();

    for st in starts {
        if visited.insert((its.init_loc, st.clone())) {
            let trace = vec![(its.init_loc, st.clone())];
            queue.push_back((its.init_loc, st, trace, Vec::new()));
        }
    }

    let mut explored = 0usize;
    while let Some((loc, state, trace, names)) = queue.pop_front() {
        explored += 1;
        if explored > MAX_BFS_STATES {
            break;
        }
        if loc == query.bad_loc && bad_full.holds(&state) == Some(true) {
            return Some(MultiLocVerdict::Counterexample {
                trace,
                rule_names: names,
            });
        }
        if names.len() >= MAX_BFS_DEPTH {
            continue;
        }
        for (rj, rule) in its.rules.iter().enumerate() {
            if rule.from_loc != loc || rule.full_guard().holds(&state) != Some(true) {
                continue;
            }
            let Some(next) = rule.apply(&state) else {
                continue;
            };
            if visited.insert((rule.to_loc, next.clone())) {
                let mut next_trace = trace.clone();
                next_trace.push((rule.to_loc, next.clone()));
                let mut next_names = names.clone();
                next_names.push(rule.label(rj));
                queue.push_back((rule.to_loc, next, next_trace, next_names));
            }
        }
    }
    None
}

fn find_termination_lasso(its: &MultiLocIts) -> Option<MultiLocVerdict> {
    let n = its.num_vars;
    let starts = find_feasible_points(n, &its.init_constraints, 8);
    let mut queue: VecDeque<BfsNode> = VecDeque::new();
    let mut visited: HashSet<(usize, Vec<i128>)> = HashSet::new();

    for st in starts {
        if visited.insert((its.init_loc, st.clone())) {
            let trace = vec![(its.init_loc, st.clone())];
            queue.push_back((its.init_loc, st, trace, Vec::new()));
        }
    }

    let mut explored = 0usize;
    while let Some((loc, state, trace, names)) = queue.pop_front() {
        explored += 1;
        if explored > 512 {
            break;
        }
        if names.len() >= 16 {
            continue;
        }
        for (rj, rule) in its.rules.iter().enumerate() {
            if rule.from_loc != loc || rule.full_guard().holds(&state) != Some(true) {
                continue;
            }
            let Some(next) = rule.apply(&state) else {
                continue;
            };
            let key = (rule.to_loc, next.clone());
            if trace.contains(&key) {
                let mut next_trace = trace;
                next_trace.push(key);
                let mut next_names = names;
                next_names.push(rule.label(rj));
                return Some(MultiLocVerdict::Counterexample {
                    trace: next_trace,
                    rule_names: next_names,
                });
            }
            if visited.insert(key.clone()) {
                let mut next_trace = trace.clone();
                next_trace.push(key);
                let mut next_names = names.clone();
                next_names.push(rule.label(rj));
                queue.push_back((rule.to_loc, next, next_trace, next_names));
            }
        }
    }
    None
}

// ============================================================================
// Engine 3: Per-Location Modular Residue-Set (`PerLocModular`)
// ============================================================================

const MAX_MOD_CANDIDATES: usize = 128;

fn discover_per_loc_modular(
    spec: &MultiLocSpec,
    query: &MultiLocSafetyQuery,
) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;

    let mut candidates: Vec<(i64, Vec<i64>)> = Vec::new();
    let mut push_cand = |m: i64, coeffs: Vec<i64>| {
        if candidates.len() < MAX_MOD_CANDIDATES
            && (2..=64).contains(&m)
            && coeffs.len() == n
            && coeffs.iter().any(|&c| c.rem_euclid(m) != 0)
            && !candidates.iter().any(|(cm, cc)| *cm == m && *cc == coeffs)
        {
            candidates.push((m, coeffs));
        }
    };

    for mg in query.all_mods() {
        push_cand(mg.modulus, mg.coeffs);
    }
    for mg in &its.init_constraints.mods {
        push_cand(mg.modulus, mg.coeffs.clone());
    }
    for rule in &its.rules {
        for mg in rule.all_mods() {
            push_cand(mg.modulus, mg.coeffs);
        }
    }
    if n <= 12 {
        // Prioritize variables appearing in `bad_guard`, then rule guards/updates, then remaining.
        let mut var_order: Vec<usize> = Vec::with_capacity(n);
        let mut add_var = |v: usize| {
            if v < n && !var_order.contains(&v) {
                var_order.push(v);
            }
        };
        for iq in &query.bad_guard.ineqs {
            for (v, &c) in iq.coeffs.iter().enumerate() {
                if c != 0 {
                    add_var(v);
                }
            }
        }
        for rule in &its.rules {
            for iq in &rule.guard.ineqs {
                for (v, &c) in iq.coeffs.iter().enumerate() {
                    if c != 0 {
                        add_var(v);
                    }
                }
            }
            for (v, upd) in rule.update.iter().enumerate() {
                if upd.constant != 0 || upd.coeffs.get(v).copied().unwrap_or(0) != 1 {
                    add_var(v);
                }
            }
        }
        for v in 0..n {
            add_var(v);
        }

        for m in [2i64, 3, 4, 6] {
            for &v in &var_order {
                let mut c = vec![0i64; n];
                c[v] = 1;
                push_cand(m, c);
            }
            for iq in &query.bad_guard.ineqs {
                push_cand(m, iq.coeffs.clone());
            }
            if n <= 8 {
                for (ai, &i) in var_order.iter().enumerate() {
                    for &j in var_order.iter().skip(ai + 1) {
                        let mut c1 = vec![0i64; n];
                        c1[i] = 1;
                        c1[j] = 1;
                        push_cand(m, c1);
                        let mut c2 = vec![0i64; n];
                        c2[i] = 1;
                        c2[j] = -1;
                        push_cand(m, c2);
                    }
                }
            }
        }
    }

    for (modulus, base_coeffs) in candidates {
        let uniform_exprs = vec![ItsLinExpr::new(base_coeffs.clone(), 0); l];
        if let Some(cert) = run_modular_fixpoint(spec, modulus, uniform_exprs) {
            return Some(cert);
        }
        if let Some(pb_exprs) = build_pullback_mod_exprs(its, query.bad_loc, &base_coeffs) {
            if let Some(cert) = run_modular_fixpoint(spec, modulus, pb_exprs) {
                return Some(cert);
            }
        }
    }
    None
}

fn build_pullback_mod_exprs(
    its: &MultiLocIts,
    bad_loc: usize,
    bad_coeffs: &[i64],
) -> Option<Vec<ItsLinExpr>> {
    let l = its.num_locs;
    let mut exprs: Vec<Option<ItsLinExpr>> = vec![None; l];
    exprs[bad_loc] = Some(ItsLinExpr::new(bad_coeffs.to_vec(), 0));
    let mut queue = VecDeque::new();
    queue.push_back(bad_loc);
    let mut any_diff = false;

    while let Some(v) = queue.pop_front() {
        let Some(ref ev) = exprs[v].clone() else {
            continue;
        };
        for rule in &its.rules {
            if rule.to_loc == v && exprs[rule.from_loc].is_none() && rule.div_witnesses.is_empty() {
                if let Some(pb) = ev.compose_update(&rule.update) {
                    let stripped = ItsLinExpr::new(pb.coeffs, 0);
                    if stripped.coeffs != bad_coeffs {
                        any_diff = true;
                    }
                    exprs[rule.from_loc] = Some(stripped);
                    queue.push_back(rule.from_loc);
                }
            }
        }
    }
    if !any_diff {
        return None;
    }
    let fallback = ItsLinExpr::new(bad_coeffs.to_vec(), 0);
    Some(
        exprs
            .into_iter()
            .map(|e| e.unwrap_or_else(|| fallback.clone()))
            .collect(),
    )
}

fn run_modular_fixpoint(
    spec: &MultiLocSpec,
    modulus: i64,
    per_loc_expr: Vec<ItsLinExpr>,
) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;
    let mut per_loc_residues: Vec<Vec<i64>> = vec![Vec::new(); l];

    for r in 0..modulus {
        let mg = expr_mod_guard(&per_loc_expr[its.init_loc], modulus, r)?;
        let mut mods = its.init_constraints.mods.clone();
        mods.push(mg);
        if !is_unsat(n, &[], &its.init_constraints.ineqs, &mods) {
            per_loc_residues[its.init_loc].push(r);
        }
    }

    loop {
        let mut changed = false;
        for rule in &its.rules {
            let u = rule.from_loc;
            let v = rule.to_loc;
            if per_loc_residues[u].is_empty() {
                continue;
            }
            let next_expr = per_loc_expr[v].compose_update(&rule.update)?;
            let base_mods = rule.all_mods();
            let u_res = per_loc_residues[u].clone();
            for r_in in u_res {
                let in_mg = expr_mod_guard(&per_loc_expr[u], modulus, r_in)?;
                let mut prem_mods = base_mods.clone();
                prem_mods.push(in_mg);
                let (ext_dim, ext_eqs, ext_ineqs, ext_mods) =
                    rule_ext_premises(n, &[], &rule.guard.ineqs, &prem_mods, &rule.div_witnesses)?;
                if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
                    continue;
                }
                let mut test_mods = ext_mods;
                for r_out in 0..modulus {
                    if per_loc_residues[v].contains(&r_out) {
                        continue;
                    }
                    let out_mg = expr_mod_guard(&next_expr, modulus, r_out)?;
                    test_mods.push(out_mg);
                    let unsat = is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &test_mods);
                    test_mods.pop();
                    if !unsat {
                        per_loc_residues[v].push(r_out);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    for res in &mut per_loc_residues {
        res.sort_unstable();
        res.dedup();
    }
    let cert = MultiLocCert::PerLocModular {
        modulus,
        per_loc_expr,
        per_loc_residues,
    };
    verify_multiloc_cert(spec, &cert).then_some(cert)
}
