//! Independent zero-float micro-verifier for [`MultiLocCert`].
//!
//! Every `Safe` or `Terminating` certificate produced by [`super::verify_multiloc_its`]
//! MUST pass [`verify_multiloc_cert`] before being returned. Tampered or incomplete
//! certificates are unconditionally rejected.

use crate::solver::{entails_ineq, entails_mod, is_unsat};
use crate::{validate_conjunction, ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard};

use super::{
    compute_scc_ranks, dag_potential, reachable_dag_depths, MultiLocCert, MultiLocIts,
    MultiLocMode, MultiLocSpec,
};

const MAX_SYMBOLIC_FINITE_STEPS: usize = 4;
const MAX_SYMBOLIC_PATHS: usize = 256;

/// Verified structural classification of a [`MultiLocCert::PerLocRanking`] certificate,
/// shared between the micro-verifier and the SMT2 / Lean 4 proof exporters.
#[derive(Clone, Debug)]
pub(crate) struct RankingAnalysis {
    pub reachable: Vec<bool>,
    pub scc_rank: Vec<usize>,
    /// Strictly decreasing potential on non-strict intra-SCC edges (`phi[to] < phi[from]`).
    pub phi: Vec<usize>,
    /// Strictly decreasing potential on unbounded intra-SCC edges (`psi[to] < psi[from]`).
    pub psi: Vec<usize>,
    /// Per-rule flags for reachable intra-SCC rules.
    pub rule_is_intra_scc: Vec<bool>,
    pub rule_is_strict: Vec<bool>,
    pub rule_is_bounded: Vec<bool>,
}

/// Verified structural classification of a [`MultiLocCert::FinitePathTermination`] certificate.
#[derive(Clone, Debug)]
pub(crate) enum FinitePathAnalysis {
    /// Reachable CFG is a DAG whose longest path from `init_loc` is `<= max_steps`.
    StructuralDag {
        reachable: Vec<bool>,
        depths: Vec<usize>,
    },
    /// Every syntactic path of length `max_steps + 1` from `init_loc` is symbolically UNSAT.
    SymbolicPaths { paths: Vec<Vec<usize>> },
}

/// Independent zero-float micro-verifier for ANY [`MultiLocCert`].
///
/// Returns `true` ONLY when every verification condition (initiation, per-edge inductiveness,
/// safety exclusion, or ranking/finite-path termination) is mathematically proven over `Z^n`.
#[must_use]
pub fn verify_multiloc_cert(spec: &MultiLocSpec, cert: &MultiLocCert) -> bool {
    if spec.validate().is_err() {
        return false;
    }
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { per_loc_inv } => {
            verify_per_loc_polyhedron(spec, per_loc_inv)
        }
        MultiLocCert::PerLocOctagon { per_loc_bounds } => {
            verify_per_loc_octagon(spec, per_loc_bounds)
        }
        MultiLocCert::PerLocModular {
            modulus,
            per_loc_expr,
            per_loc_residues,
        } => verify_per_loc_modular(spec, *modulus, per_loc_expr, per_loc_residues),
        MultiLocCert::PerLocRanking {
            per_loc_rank,
            lower_bound,
        } => analyze_per_loc_ranking(spec, per_loc_rank, *lower_bound).is_some(),
        MultiLocCert::FinitePathTermination { max_steps } => {
            analyze_finite_path(spec, *max_steps).is_some()
        }
    }
}

fn verify_per_loc_polyhedron(spec: &MultiLocSpec, per_loc_inv: &[ItsConjunction]) -> bool {
    let MultiLocMode::Safety(query) = &spec.mode else {
        return false;
    };
    let its = &spec.its;
    let n = its.num_vars;
    if per_loc_inv.len() != its.num_locs {
        return false;
    }
    for (loc, inv) in per_loc_inv.iter().enumerate() {
        if validate_conjunction(inv, n, &format!("per_loc_inv[{loc}]")).is_err() {
            return false;
        }
    }

    // VC1: Initiation at init_loc: init_constraints => I_{init_loc}(x).
    let init_inv = &per_loc_inv[its.init_loc];
    for iq in &init_inv.ineqs {
        if !entails_ineq(
            n,
            &[],
            &its.init_constraints.ineqs,
            &its.init_constraints.mods,
            iq,
        ) {
            return false;
        }
    }
    for mg in &init_inv.mods {
        if !entails_mod(
            n,
            &[],
            &its.init_constraints.ineqs,
            &its.init_constraints.mods,
            mg,
        ) {
            return false;
        }
    }

    // VC2: Edge inductiveness for EVERY rule r: I_{from}(x) /\ guard_r(x) => I_{to}(update_r(x)).
    for rule in &its.rules {
        let from_inv = &per_loc_inv[rule.from_loc];
        let to_inv = &per_loc_inv[rule.to_loc];
        let mut prem_ineqs = from_inv.ineqs.clone();
        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
        let mut prem_mods = from_inv.mods.clone();
        prem_mods.extend(rule.all_mods());

        for iq in &to_inv.ineqs {
            let Some(next_iq) = iq.compose_update(&rule.update) else {
                return false;
            };
            if !entails_ineq(n, &[], &prem_ineqs, &prem_mods, &next_iq) {
                return false;
            }
        }
        for mg in &to_inv.mods {
            let Some(next_mg) = mg.compose_update(&rule.update) else {
                return false;
            };
            if !entails_mod(n, &[], &prem_ineqs, &prem_mods, &next_mg) {
                return false;
            }
        }
    }

    // VC3: Exclusion at bad_loc: I_{bad_loc}(x) /\ bad_guard(x) is UNSAT.
    let bad_inv = &per_loc_inv[query.bad_loc];
    let mut bad_ineqs = bad_inv.ineqs.clone();
    bad_ineqs.extend(query.bad_guard.ineqs.iter().cloned());
    let mut bad_mods = bad_inv.mods.clone();
    bad_mods.extend(query.all_mods());
    is_unsat(n, &[], &bad_ineqs, &bad_mods)
}

fn verify_per_loc_octagon(spec: &MultiLocSpec, per_loc_bounds: &[Vec<ItsLinIneq>]) -> bool {
    let MultiLocMode::Safety(_) = &spec.mode else {
        return false;
    };
    let n = spec.its.num_vars;
    if per_loc_bounds.len() != spec.its.num_locs {
        return false;
    }
    for bounds in per_loc_bounds {
        for iq in bounds {
            if iq.coeffs.len() != n || !iq.is_octagonal() {
                return false;
            }
        }
    }
    let per_loc_inv: Vec<ItsConjunction> = per_loc_bounds
        .iter()
        .map(|ineqs| ItsConjunction {
            ineqs: ineqs.clone(),
            mods: Vec::new(),
        })
        .collect();
    verify_per_loc_polyhedron(spec, &per_loc_inv)
}

/// Convert `(expr(x)) mod modulus == residue` into canonical `ItsModGuard` on `expr.coeffs`.
pub(crate) fn expr_mod_guard(expr: &ItsLinExpr, modulus: i64, residue: i64) -> Option<ItsModGuard> {
    if modulus < 2 || residue < 0 || residue >= modulus {
        return None;
    }
    let m = i128::from(modulus);
    let adj = (i128::from(residue) - i128::from(expr.constant)).rem_euclid(m);
    let r64 = i64::try_from(adj).ok()?;
    Some(ItsModGuard {
        coeffs: expr.coeffs.clone(),
        modulus,
        residue: r64,
    })
}

/// Check `premises => (expr(x) mod modulus) ∈ allowed_residues` over `Z^n`.
fn entails_residue_set(
    n: usize,
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    expr: &ItsLinExpr,
    modulus: i64,
    allowed_residues: &[i64],
) -> bool {
    if is_unsat(n, &[], prem_ineqs, prem_mods) {
        return true;
    }
    if allowed_residues.is_empty() {
        return false;
    }
    if modulus <= 64 {
        let mut all_mods = prem_mods.to_vec();
        for r_bad in 0..modulus {
            if allowed_residues.contains(&r_bad) {
                continue;
            }
            let Some(mg) = expr_mod_guard(expr, modulus, r_bad) else {
                return false;
            };
            all_mods.push(mg);
            let unsat = is_unsat(n, &[], prem_ineqs, &all_mods);
            all_mods.pop();
            if !unsat {
                return false;
            }
        }
        return true;
    }
    // For large moduli (> 64): sound sufficient check that some single allowed residue is entailed.
    for &r_ok in allowed_residues {
        if let Some(mg) = expr_mod_guard(expr, modulus, r_ok) {
            if entails_mod(n, &[], prem_ineqs, prem_mods, &mg) {
                return true;
            }
        }
    }
    false
}

fn verify_per_loc_modular(
    spec: &MultiLocSpec,
    modulus: i64,
    per_loc_expr: &[ItsLinExpr],
    per_loc_residues: &[Vec<i64>],
) -> bool {
    let MultiLocMode::Safety(query) = &spec.mode else {
        return false;
    };
    let its = &spec.its;
    let n = its.num_vars;
    if modulus < 2 || per_loc_expr.len() != its.num_locs || per_loc_residues.len() != its.num_locs {
        return false;
    }
    for (expr, residues) in per_loc_expr.iter().zip(per_loc_residues.iter()) {
        if expr.coeffs.len() != n {
            return false;
        }
        for &r in residues {
            if r < 0 || r >= modulus {
                return false;
            }
        }
    }

    // VC1: Initiation at init_loc.
    if !entails_residue_set(
        n,
        &its.init_constraints.ineqs,
        &its.init_constraints.mods,
        &per_loc_expr[its.init_loc],
        modulus,
        &per_loc_residues[its.init_loc],
    ) {
        return false;
    }

    // VC2: Edge inductiveness for every rule r and every allowed residue at from_loc.
    for rule in &its.rules {
        let from_expr = &per_loc_expr[rule.from_loc];
        let Some(next_expr) = per_loc_expr[rule.to_loc].compose_update(&rule.update) else {
            return false;
        };
        let to_res = &per_loc_residues[rule.to_loc];
        let base_mods = rule.all_mods();
        for &r_in in &per_loc_residues[rule.from_loc] {
            let Some(in_mg) = expr_mod_guard(from_expr, modulus, r_in) else {
                return false;
            };
            let mut prem_mods = base_mods.clone();
            prem_mods.push(in_mg);
            if !entails_residue_set(
                n,
                &rule.guard.ineqs,
                &prem_mods,
                &next_expr,
                modulus,
                to_res,
            ) {
                return false;
            }
        }
    }

    // VC3: Exclusion at bad_loc: for every allowed residue at bad_loc, residue /\ bad_guard is UNSAT.
    let bad_expr = &per_loc_expr[query.bad_loc];
    let base_bad_mods = query.all_mods();
    for &r_in in &per_loc_residues[query.bad_loc] {
        let Some(in_mg) = expr_mod_guard(bad_expr, modulus, r_in) else {
            return false;
        };
        let mut all_mods = base_bad_mods.clone();
        all_mods.push(in_mg);
        if !is_unsat(n, &[], &query.bad_guard.ineqs, &all_mods) {
            return false;
        }
    }

    true
}

/// Analyze and micro-verify a [`MultiLocCert::PerLocRanking`] certificate.
///
/// Soundness theorem:
/// 1. Cross-SCC edges strictly decrease `scc_rank[loc]`, so any infinite run eventually stays in one SCC.
/// 2. On every reachable intra-SCC edge `u -> v`:
///    - `guard(x) => R_v(update(x)) <= R_u(x)` (non-increasing),
///    - non-strict intra-SCC edges form an acyclic graph (`phi`), so `L * R_loc(x) + phi[loc]`
///      strictly decreases by `>= 1` at every intra-SCC step,
///    - unbounded intra-SCC edges (`guard(x) => R_u(x) >= lower_bound` fails) form an acyclic graph
///      (`psi`), so once `R < lower_bound` at most `L - 1` steps remain.
pub(crate) fn analyze_per_loc_ranking(
    spec: &MultiLocSpec,
    per_loc_rank: &[ItsLinExpr],
    lower_bound: i64,
) -> Option<RankingAnalysis> {
    if !matches!(spec.mode, MultiLocMode::Termination) {
        return None;
    }
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;
    if per_loc_rank.len() != l {
        return None;
    }
    for r in per_loc_rank {
        if r.coeffs.len() != n {
            return None;
        }
    }

    let reachable = its.reachable_locs();
    let scc_rank = compute_scc_ranks(its);
    let m = its.rules.len();
    let mut rule_is_intra_scc = vec![false; m];
    let mut rule_is_strict = vec![false; m];
    let mut rule_is_bounded = vec![false; m];
    let mut non_strict_edges: Vec<(usize, usize)> = Vec::new();
    let mut unbounded_edges: Vec<(usize, usize)> = Vec::new();

    for (rj, rule) in its.rules.iter().enumerate() {
        if !reachable[rule.from_loc] {
            continue;
        }
        if scc_rank[rule.to_loc] < scc_rank[rule.from_loc] {
            continue;
        }
        // Intra-SCC edge (must have scc_rank[to] == scc_rank[from]).
        if scc_rank[rule.to_loc] != scc_rank[rule.from_loc] {
            return None;
        }
        rule_is_intra_scc[rj] = true;

        let r_from = &per_loc_rank[rule.from_loc];
        let r_to = &per_loc_rank[rule.to_loc];
        let next_r = r_to.compose_update(&rule.update)?;
        let diff = next_r.sub(r_from)?;
        let prem_mods = rule.all_mods();

        // Check strict decrease: R_to(x') - R_from(x) <= -1.
        let strict_rhs = (-1i64).checked_sub(diff.constant)?;
        let strict_ineq = ItsLinIneq::new(diff.coeffs.clone(), strict_rhs);
        let is_strict = entails_ineq(n, &[], &rule.guard.ineqs, &prem_mods, &strict_ineq);

        if is_strict {
            rule_is_strict[rj] = true;
        } else {
            // Must at least be non-increasing: R_to(x') - R_from(x) <= 0.
            let weak_rhs = 0i64.checked_sub(diff.constant)?;
            let weak_ineq = ItsLinIneq::new(diff.coeffs, weak_rhs);
            if !entails_ineq(n, &[], &rule.guard.ineqs, &prem_mods, &weak_ineq) {
                return None;
            }
            non_strict_edges.push((rule.from_loc, rule.to_loc));
        }

        // Check lower bound: R_from(x) >= lower_bound  <=>  (-coeffs) · x <= constant - lower_bound.
        let neg_c: Option<Vec<i64>> = r_from.coeffs.iter().map(|&c| c.checked_neg()).collect();
        let lb_rhs = r_from.constant.checked_sub(lower_bound)?;
        let lb_ineq = ItsLinIneq::new(neg_c?, lb_rhs);
        let is_bounded = entails_ineq(n, &[], &rule.guard.ineqs, &prem_mods, &lb_ineq);
        if is_bounded {
            rule_is_bounded[rj] = true;
        } else {
            unbounded_edges.push((rule.from_loc, rule.to_loc));
        }
    }

    let phi = dag_potential(l, &non_strict_edges)?;
    let psi = dag_potential(l, &unbounded_edges)?;

    Some(RankingAnalysis {
        reachable,
        scc_rank,
        phi,
        psi,
        rule_is_intra_scc,
        rule_is_strict,
        rule_is_bounded,
    })
}

fn compose_updates(outer: &[ItsLinExpr], inner: &[ItsLinExpr]) -> Option<Vec<ItsLinExpr>> {
    outer.iter().map(|e| e.compose_update(inner)).collect()
}

fn enumerate_paths_from(
    its: &MultiLocIts,
    loc: usize,
    rem_len: usize,
    cur: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) -> bool {
    if out.len() > MAX_SYMBOLIC_PATHS {
        return false;
    }
    if rem_len == 0 {
        out.push(cur.clone());
        return out.len() <= MAX_SYMBOLIC_PATHS;
    }
    for (rj, rule) in its.rules.iter().enumerate() {
        if rule.from_loc == loc {
            cur.push(rj);
            let ok = enumerate_paths_from(its, rule.to_loc, rem_len - 1, cur, out);
            cur.pop();
            if !ok {
                return false;
            }
        }
    }
    true
}

/// Analyze and micro-verify a [`MultiLocCert::FinitePathTermination`] certificate.
pub(crate) fn analyze_finite_path(
    spec: &MultiLocSpec,
    max_steps: usize,
) -> Option<FinitePathAnalysis> {
    if !matches!(spec.mode, MultiLocMode::Termination) {
        return None;
    }
    let its = &spec.its;
    let reachable = its.reachable_locs();

    // 1. Structural DAG fast path: longest syntactic path from init_loc <= max_steps.
    if let Some(depths) = reachable_dag_depths(its) {
        if depths[its.init_loc] <= max_steps {
            return Some(FinitePathAnalysis::StructuralDag { reachable, depths });
        }
    }

    // 2. Symbolic path refutation for bounded-step termination (e.g. guard-disabling loops).
    if max_steps > MAX_SYMBOLIC_FINITE_STEPS {
        return None;
    }
    let mut paths = Vec::new();
    let mut cur = Vec::with_capacity(max_steps + 1);
    if !enumerate_paths_from(its, its.init_loc, max_steps + 1, &mut cur, &mut paths) {
        return None;
    }
    let n = its.num_vars;
    let id_update: Vec<ItsLinExpr> = (0..n).map(|i| ItsLinExpr::var(n, i)).collect();

    for path in &paths {
        let mut ineqs = its.init_constraints.ineqs.clone();
        let mut mods = its.init_constraints.mods.clone();
        let mut acc_update = id_update.clone();

        for (step_idx, &rj) in path.iter().enumerate() {
            let rule = &its.rules[rj];
            let g_back = rule.full_guard().compose_update(&acc_update)?;
            ineqs.extend(g_back.ineqs);
            mods.extend(g_back.mods);
            if step_idx + 1 < path.len() {
                acc_update = compose_updates(&rule.update, &acc_update)?;
            }
        }
        if !is_unsat(n, &[], &ineqs, &mods) {
            return None;
        }
    }

    Some(FinitePathAnalysis::SymbolicPaths { paths })
}
