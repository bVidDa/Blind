//! Independent zero-float micro-verifier for [`MultiLocCert`].
//!
//! Every `Safe` or `Terminating` certificate produced by [`super::verify_multiloc_its`]
//! MUST pass [`verify_multiloc_cert`] before being returned. Tampered or incomplete
//! certificates are unconditionally rejected.

use crate::solver::{
    entails_ineq, entails_mod, extend_expr, extend_ineq, is_unsat, rule_ext_premises,
};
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
    /// True iff 2-level lexicographic ranking (`!per_loc_rank2.is_empty()`).
    pub is_lex2: bool,
    /// Strictly decreasing potential on non-strict intra-SCC edges (Tier-1 if 1-level, Tier-2 if 2-level).
    pub phi: Vec<usize>,
    /// Strictly decreasing potential on unbounded intra-SCC edges (Tier-1 if 1-level, Tier-2 if 2-level).
    pub psi: Vec<usize>,
    /// Per-rule flags for reachable intra-SCC rules.
    pub rule_is_intra_scc: Vec<bool>,
    /// 1-level: Tier-1 strict drop. 2-level: Tier-1 strict drop AND `R1 >= lb1`.
    pub rule_is_strict: Vec<bool>,
    /// 1-level: `R1 >= lb1`. 2-level: `true` for Tier-1-strict rules, `R2 >= lb2` for Tier-2 rules.
    pub rule_is_bounded: Vec<bool>,
    /// 2-level: Tier-2 strict drop (`R2_to(x') <= R2_from(x) - 1`) on non-Tier-1-strict edges.
    pub rule_is_strict2: Vec<bool>,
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
            per_loc_inv,
            per_loc_rank2,
            lower_bound2,
        } => analyze_per_loc_ranking(
            spec,
            per_loc_rank,
            *lower_bound,
            per_loc_inv,
            per_loc_rank2,
            *lower_bound2,
        )
        .is_some(),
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

    // VC2: Edge inductiveness for EVERY rule r: I_{from}(x) /\ guard_r(x) /\ div_eqs => I_{to}(update_r(x, q)).
    for rule in &its.rules {
        let from_inv = &per_loc_inv[rule.from_loc];
        let to_inv = &per_loc_inv[rule.to_loc];
        let mut prem_ineqs = from_inv.ineqs.clone();
        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
        let mut prem_mods = from_inv.mods.clone();
        prem_mods.extend(rule.all_mods());
        let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
            rule_ext_premises(n, &[], &prem_ineqs, &prem_mods, &rule.div_witnesses)
        else {
            return false;
        };

        for iq in &to_inv.ineqs {
            let Some(next_iq) = iq.compose_update(&rule.update) else {
                return false;
            };
            if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_iq) {
                return false;
            }
        }
        for mg in &to_inv.mods {
            let Some(next_mg) = mg.compose_update(&rule.update) else {
                return false;
            };
            if !entails_mod(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_mg) {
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

/// Check `premises => (expr(x) mod modulus) ∈ allowed_residues` over `Z^dim`.
fn entails_residue_set(
    dim: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    expr: &ItsLinExpr,
    modulus: i64,
    allowed_residues: &[i64],
) -> bool {
    if is_unsat(dim, prem_eqs, prem_ineqs, prem_mods) {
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
            let unsat = is_unsat(dim, prem_eqs, prem_ineqs, &all_mods);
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
            if entails_mod(dim, prem_eqs, prem_ineqs, prem_mods, &mg) {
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
        &[],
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
            let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
                rule_ext_premises(n, &[], &rule.guard.ineqs, &prem_mods, &rule.div_witnesses)
            else {
                return false;
            };
            if !entails_residue_set(
                ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_expr, modulus, to_res,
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

fn verify_per_loc_inv_inductive(
    its: &MultiLocIts,
    reachable: &[bool],
    per_loc_inv: &[ItsConjunction],
) -> bool {
    if per_loc_inv.is_empty() {
        return true;
    }
    let n = its.num_vars;
    if per_loc_inv.len() != its.num_locs {
        return false;
    }
    for (loc, inv) in per_loc_inv.iter().enumerate() {
        if validate_conjunction(inv, n, &format!("per_loc_inv[{loc}]")).is_err() {
            return false;
        }
    }
    // VC1: Initiation at init_loc.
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
    // VC2: Edge inductiveness on every reachable edge.
    for rule in &its.rules {
        if !reachable[rule.from_loc] {
            continue;
        }
        let from_inv = &per_loc_inv[rule.from_loc];
        let to_inv = &per_loc_inv[rule.to_loc];
        let mut prem_ineqs = from_inv.ineqs.clone();
        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
        let mut prem_mods = from_inv.mods.clone();
        prem_mods.extend(rule.all_mods());
        let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
            rule_ext_premises(n, &[], &prem_ineqs, &prem_mods, &rule.div_witnesses)
        else {
            return false;
        };
        for iq in &to_inv.ineqs {
            let Some(next_iq) = iq.compose_update(&rule.update) else {
                return false;
            };
            if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_iq) {
                return false;
            }
        }
        for mg in &to_inv.mods {
            let Some(next_mg) = mg.compose_update(&rule.update) else {
                return false;
            };
            if !entails_mod(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_mg) {
                return false;
            }
        }
    }
    true
}

/// Analyze and micro-verify a [`MultiLocCert::PerLocRanking`] certificate (1-level or 2-level lex,
/// optionally strengthened by `per_loc_inv`).
///
/// Critical 2-level lex soundness invariant:
/// Every Tier-1-strict edge MUST simultaneously satisfy `R1_to(x') <= R1_from(x) - 1` AND
/// `R1_from(x) >= lower_bound` (NEVER unbounded via `psi1`, which would allow infinite cycling
/// with Tier-2 edges!).
pub(crate) fn analyze_per_loc_ranking(
    spec: &MultiLocSpec,
    per_loc_rank: &[ItsLinExpr],
    lower_bound: i64,
    per_loc_inv: &[ItsConjunction],
    per_loc_rank2: &[ItsLinExpr],
    lower_bound2: i64,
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
    let is_lex2 = !per_loc_rank2.is_empty();
    if is_lex2 {
        if per_loc_rank2.len() != l {
            return None;
        }
        for r in per_loc_rank2 {
            if r.coeffs.len() != n {
                return None;
            }
        }
    }

    let reachable = its.reachable_locs();
    if !verify_per_loc_inv_inductive(its, &reachable, per_loc_inv) {
        return None;
    }
    let scc_rank = compute_scc_ranks(its);
    let m = its.rules.len();
    let mut rule_is_intra_scc = vec![false; m];
    let mut rule_is_strict = vec![false; m];
    let mut rule_is_bounded = vec![false; m];
    let mut rule_is_strict2 = vec![false; m];
    let mut non_strict_edges: Vec<(usize, usize)> = Vec::new();
    let mut unbounded_edges: Vec<(usize, usize)> = Vec::new();

    for (rj, rule) in its.rules.iter().enumerate() {
        if !reachable[rule.from_loc] {
            continue;
        }
        if scc_rank[rule.to_loc] < scc_rank[rule.from_loc] {
            continue;
        }
        if scc_rank[rule.to_loc] != scc_rank[rule.from_loc] {
            return None;
        }
        rule_is_intra_scc[rj] = true;

        let mut prem_ineqs = if per_loc_inv.is_empty() {
            Vec::new()
        } else {
            per_loc_inv[rule.from_loc].ineqs.clone()
        };
        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
        let mut prem_mods = if per_loc_inv.is_empty() {
            Vec::new()
        } else {
            per_loc_inv[rule.from_loc].mods.clone()
        };
        prem_mods.extend(rule.all_mods());
        let (ext_dim, ext_eqs, ext_ineqs, ext_mods) =
            rule_ext_premises(n, &[], &prem_ineqs, &prem_mods, &rule.div_witnesses)?;

        let r1_from = &per_loc_rank[rule.from_loc];
        let r1_to = &per_loc_rank[rule.to_loc];
        let next_r1 = r1_to.compose_update(&rule.update)?;
        let cur_r1 = extend_expr(r1_from, ext_dim);
        let diff1 = next_r1.sub(&cur_r1)?;

        let strict1_rhs = (-1i64).checked_sub(diff1.constant)?;
        let strict1_ineq = ItsLinIneq::new(diff1.coeffs.clone(), strict1_rhs);
        let is_strict1 = entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &strict1_ineq);

        let neg_c1: Option<Vec<i64>> = r1_from.coeffs.iter().map(|&c| c.checked_neg()).collect();
        let lb1_rhs = r1_from.constant.checked_sub(lower_bound)?;
        let lb1_ineq = extend_ineq(&ItsLinIneq::new(neg_c1?, lb1_rhs), ext_dim);
        let is_bounded1 = entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &lb1_ineq);

        if !is_lex2 {
            if is_strict1 {
                rule_is_strict[rj] = true;
            } else {
                let weak1_rhs = 0i64.checked_sub(diff1.constant)?;
                let weak1_ineq = ItsLinIneq::new(diff1.coeffs, weak1_rhs);
                if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &weak1_ineq) {
                    return None;
                }
                non_strict_edges.push((rule.from_loc, rule.to_loc));
            }
            if is_bounded1 {
                rule_is_bounded[rj] = true;
            } else {
                unbounded_edges.push((rule.from_loc, rule.to_loc));
            }
        } else if is_strict1 && is_bounded1 {
            // Tier-1-strict edge: MUST satisfy BOTH strict Tier-1 drop AND R1 >= lower_bound!
            rule_is_strict[rj] = true;
            rule_is_bounded[rj] = true;
        } else {
            // Non-Tier-1-strict edge: Tier-1 must be non-increasing, and Tier-2 must make progress.
            if !is_strict1 {
                let weak1_rhs = 0i64.checked_sub(diff1.constant)?;
                let weak1_ineq = ItsLinIneq::new(diff1.coeffs, weak1_rhs);
                if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &weak1_ineq) {
                    return None;
                }
            }
            let r2_from = &per_loc_rank2[rule.from_loc];
            let r2_to = &per_loc_rank2[rule.to_loc];
            let next_r2 = r2_to.compose_update(&rule.update)?;
            let cur_r2 = extend_expr(r2_from, ext_dim);
            let diff2 = next_r2.sub(&cur_r2)?;

            let strict2_rhs = (-1i64).checked_sub(diff2.constant)?;
            let strict2_ineq = ItsLinIneq::new(diff2.coeffs.clone(), strict2_rhs);
            let is_strict2 = entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &strict2_ineq);
            if is_strict2 {
                rule_is_strict2[rj] = true;
            } else {
                let weak2_rhs = 0i64.checked_sub(diff2.constant)?;
                let weak2_ineq = ItsLinIneq::new(diff2.coeffs, weak2_rhs);
                if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &weak2_ineq) {
                    return None;
                }
                non_strict_edges.push((rule.from_loc, rule.to_loc));
            }

            let neg_c2: Option<Vec<i64>> =
                r2_from.coeffs.iter().map(|&c| c.checked_neg()).collect();
            let lb2_rhs = r2_from.constant.checked_sub(lower_bound2)?;
            let lb2_ineq = extend_ineq(&ItsLinIneq::new(neg_c2?, lb2_rhs), ext_dim);
            if entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &lb2_ineq) {
                rule_is_bounded[rj] = true;
            } else {
                unbounded_edges.push((rule.from_loc, rule.to_loc));
            }
        }
    }

    let phi = dag_potential(l, &non_strict_edges)?;
    let psi = dag_potential(l, &unbounded_edges)?;

    Some(RankingAnalysis {
        reachable,
        scc_rank,
        is_lex2,
        phi,
        psi,
        rule_is_intra_scc,
        rule_is_strict,
        rule_is_bounded,
        rule_is_strict2,
    })
}

fn is_multiloc_path_unsat(its: &MultiLocIts, path: &[usize]) -> bool {
    let n = its.num_vars;
    if path.is_empty() {
        return false;
    }
    let steps = path.len();
    let mut state_off = Vec::with_capacity(steps);
    let mut q_off = Vec::with_capacity(steps);
    let mut total = 0usize;
    for &rj in path {
        state_off.push(total);
        total += n;
        q_off.push(total);
        total += its.rules[rj].div_witnesses.len();
    }
    let place = |coeffs: &[i64], off: usize, dim: usize| -> Vec<i64> {
        let mut v = vec![0i64; dim];
        for (i, &c) in coeffs.iter().enumerate() {
            v[off + i] = c;
        }
        v
    };
    let mut eqs: Vec<ItsLinIneq> = Vec::new();
    let mut ineqs: Vec<ItsLinIneq> = its
        .init_constraints
        .ineqs
        .iter()
        .map(|iq| ItsLinIneq::new(place(&iq.coeffs, state_off[0], total), iq.rhs))
        .collect();
    let mut mods: Vec<ItsModGuard> = its
        .init_constraints
        .mods
        .iter()
        .map(|mg| ItsModGuard {
            coeffs: place(&mg.coeffs, state_off[0], total),
            modulus: mg.modulus,
            residue: mg.residue,
        })
        .collect();

    for (t, &rj) in path.iter().enumerate() {
        let rule = &its.rules[rj];
        let s_off = state_off[t];
        let w_off = q_off[t];
        for iq in &rule.guard.ineqs {
            ineqs.push(ItsLinIneq::new(place(&iq.coeffs, s_off, total), iq.rhs));
        }
        for mg in rule.all_mods() {
            mods.push(ItsModGuard {
                coeffs: place(&mg.coeffs, s_off, total),
                modulus: mg.modulus,
                residue: mg.residue,
            });
        }
        for (j, dw) in rule.div_witnesses.iter().enumerate() {
            let mut c = place(&dw.expr.coeffs, s_off, total);
            let Some(neg_d) = dw.divisor.checked_neg() else {
                return false;
            };
            let Some(rhs) = dw.remainder.checked_sub(dw.expr.constant) else {
                return false;
            };
            c[w_off + j] = neg_d;
            eqs.push(ItsLinIneq::new(c, rhs));
        }
        if t + 1 < steps {
            let next_off = state_off[t + 1];
            for (v, upd) in rule.update.iter().enumerate() {
                let mut c = vec![0i64; total];
                c[s_off..(s_off + n)].copy_from_slice(&upd.coeffs[..n]);
                let k = rule.div_witnesses.len();
                c[w_off..(w_off + k)].copy_from_slice(&upd.coeffs[n..(n + k)]);
                c[next_off + v] = -1;
                let Some(rhs) = upd.constant.checked_neg() else {
                    return false;
                };
                eqs.push(ItsLinIneq::new(c, rhs));
            }
        }
    }
    is_unsat(total, &eqs, &ineqs, &mods)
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
    for path in &paths {
        if !is_multiloc_path_unsat(its, path) {
            return None;
        }
    }

    Some(FinitePathAnalysis::SymbolicPaths { paths })
}
