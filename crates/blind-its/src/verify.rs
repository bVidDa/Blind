//! Zero-float discovery engines and independent micro-verifiers for [`NondetIts`].
//!
//! Engines:
//! 1. `ItsOctagon`: universal multi-rule octagonal invariant (`±x_i ± x_j <= c`, `±x_i <= c`)
//! 2. `ItsFarkasPolyhedron`: Karr exact affine-hull equalities + polyhedral template invariants
//! 3. `ItsModularInvariant`: exact linear congruence invariants (`a^T x ≡ r (mod m)`)
//! 4. `ItsRankingTermination` + `FiniteStepTermination`: Podelski-Rybalchenko / Farkas linear
//!    ranking functions with supporting inductive invariants, plus finite-step guard-disabling
//!    termination (e.g., 1-step parity lock)
//! 5. Exact bounded BFS counterexample search (`Counterexample`)

use std::collections::{HashSet, VecDeque};

use super::engines::{
    discover_farkas_polyhedron, discover_modular_invariant, discover_octagon_safety,
};
use super::ranking::discover_termination;
use super::solver::{entails_eq, entails_ineq, entails_mod, is_unsat};
use super::solver_search::find_feasible_points;
use super::{
    validate_conjunction, ItsCert, ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard,
    ItsSafetyQuery, ItsTraceStep, ItsVerdict, NondetIts,
};

const MAX_BFS_DEPTH: usize = 24;
const MAX_BFS_STATES: usize = 4096;

/// Independent, zero-float micro-verifier for ANY [`ItsCert`].
///
/// Every `Safe` or `Terminating` verdict produced by [`verify_its`] MUST pass this
/// micro-verifier before being returned.
pub fn verify_its_cert(
    its: &NondetIts,
    query: &ItsSafetyQuery,
    cert: &ItsCert,
) -> Result<(), String> {
    its.validate()?;
    let n = its.dim();
    query.validate(n)?;

    match cert {
        ItsCert::Octagon { ineqs } => {
            let ItsSafetyQuery::Safety { unsafe_disjuncts } = query else {
                return Err("Octagon certificate is only valid for Safety queries".to_owned());
            };
            for (i, iq) in ineqs.iter().enumerate() {
                if iq.coeffs.len() != n {
                    return Err(format!("Octagon ineqs[{i}] dimension mismatch"));
                }
                if !iq.is_octagonal() {
                    return Err(format!("Octagon ineqs[{i}] is not strictly octagonal"));
                }
            }
            verify_inductive_safety(its, unsafe_disjuncts, &[], ineqs, &[])
        }
        ItsCert::FarkasPolyhedron { equalities, ineqs } => {
            let ItsSafetyQuery::Safety { unsafe_disjuncts } = query else {
                return Err(
                    "FarkasPolyhedron certificate is only valid for Safety queries".to_owned(),
                );
            };
            for (i, eq) in equalities.iter().enumerate() {
                if eq.coeffs.len() != n {
                    return Err(format!(
                        "FarkasPolyhedron equalities[{i}] dimension mismatch"
                    ));
                }
            }
            for (i, iq) in ineqs.iter().enumerate() {
                if iq.coeffs.len() != n {
                    return Err(format!("FarkasPolyhedron ineqs[{i}] dimension mismatch"));
                }
            }
            verify_inductive_safety(its, unsafe_disjuncts, equalities, ineqs, &[])
        }
        ItsCert::ModularInvariant { congruences, ineqs } => {
            let ItsSafetyQuery::Safety { unsafe_disjuncts } = query else {
                return Err(
                    "ModularInvariant certificate is only valid for Safety queries".to_owned(),
                );
            };
            let conj = ItsConjunction {
                ineqs: ineqs.clone(),
                mods: congruences.clone(),
            };
            validate_conjunction(&conj, n, "ModularInvariant")?;
            verify_inductive_safety(its, unsafe_disjuncts, &[], ineqs, congruences)
        }
        ItsCert::RankingTermination {
            ranking,
            lower_bound,
            inv_equalities,
            inv_ineqs,
            inv_mods,
        } => {
            if !matches!(query, ItsSafetyQuery::Termination) {
                return Err(
                    "RankingTermination certificate is only valid for Termination queries"
                        .to_owned(),
                );
            }
            if ranking.coeffs.len() != n {
                return Err("RankingTermination ranking dimension mismatch".to_owned());
            }
            let inv_conj = ItsConjunction {
                ineqs: inv_ineqs.clone(),
                mods: inv_mods.clone(),
            };
            validate_conjunction(&inv_conj, n, "RankingTermination.inv")?;
            for (i, eq) in inv_equalities.iter().enumerate() {
                if eq.coeffs.len() != n {
                    return Err(format!(
                        "RankingTermination inv_equalities[{i}] dim mismatch"
                    ));
                }
            }
            verify_invariant_base_and_step(its, inv_equalities, inv_ineqs, inv_mods)?;

            // VC3 & VC4: for every rule, Inv ∧ Guard => R(x') <= R(x) - 1 AND R(x) >= lower_bound.
            for (rj, rule) in its.rules.iter().enumerate() {
                let mut prem_ineqs = inv_ineqs.clone();
                prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
                let mut prem_mods = inv_mods.clone();
                prem_mods.extend(rule.guard.mods.iter().cloned());

                // Strict decrease: R(x') - R(x) <= -1  <=>  (diff.coeffs) · x <= -1 - diff.constant
                let next_r = ranking
                    .compose_update(&rule.update)
                    .ok_or_else(|| format!("overflow composing ranking on rule {rj}"))?;
                let diff = next_r
                    .sub(ranking)
                    .ok_or_else(|| format!("overflow computing ranking delta on rule {rj}"))?;
                let dec_rhs = (-1i64)
                    .checked_sub(diff.constant)
                    .ok_or_else(|| format!("overflow computing decrease rhs on rule {rj}"))?;
                let dec_ineq = ItsLinIneq::new(diff.coeffs, dec_rhs);
                if !entails_ineq(n, inv_equalities, &prem_ineqs, &prem_mods, &dec_ineq) {
                    return Err(format!(
                        "RankingTermination VC3 failed: rule {rj} does not strictly decrease R"
                    ));
                }

                // Lower bound: R(x) >= lower_bound  <=>  (-ranking.coeffs) · x <= ranking.constant - lower_bound
                let neg_w: Option<Vec<i64>> =
                    ranking.coeffs.iter().map(|&c| c.checked_neg()).collect();
                let lb_rhs = ranking
                    .constant
                    .checked_sub(*lower_bound)
                    .ok_or_else(|| format!("overflow computing lower_bound rhs on rule {rj}"))?;
                let lb_ineq = ItsLinIneq::new(
                    neg_w.ok_or_else(|| "overflow negating ranking coeffs".to_owned())?,
                    lb_rhs,
                );
                if !entails_ineq(n, inv_equalities, &prem_ineqs, &prem_mods, &lb_ineq) {
                    return Err(format!(
                        "RankingTermination VC4 failed: rule {rj} does not preserve R >= {lower_bound}"
                    ));
                }
            }
            Ok(())
        }
        ItsCert::FiniteStepTermination {
            max_steps,
            inv_ineqs,
            ..
        } => {
            if !matches!(query, ItsSafetyQuery::Termination) {
                return Err(
                    "FiniteStepTermination certificate is only valid for Termination queries"
                        .to_owned(),
                );
            }
            if *max_steps > 2 {
                return Err(format!(
                    "FiniteStepTermination max_steps={} exceeds supported cap 2",
                    max_steps
                ));
            }
            for (i, iq) in inv_ineqs.iter().enumerate() {
                if iq.coeffs.len() != n {
                    return Err(format!("FiniteStepTermination inv_ineqs[{i}] dim mismatch"));
                }
            }
            verify_invariant_base_and_step(its, &[], inv_ineqs, &[])?;

            let m = its.rules.len();
            match *max_steps {
                0 => {
                    for (r0, rule0) in its.rules.iter().enumerate() {
                        let mut ineqs = inv_ineqs.clone();
                        ineqs.extend(rule0.guard.ineqs.iter().cloned());
                        if !is_unsat(n, &[], &ineqs, &rule0.guard.mods) {
                            return Err(format!(
                                "FiniteStepTermination(0) failed: rule {r0} is enabled"
                            ));
                        }
                    }
                }
                1 => {
                    for r0 in 0..m {
                        for r1 in 0..m {
                            let g1_back = its.rules[r1]
                                .guard
                                .compose_update(&its.rules[r0].update)
                                .ok_or_else(|| {
                                    "overflow composing guards in 1-step check".to_owned()
                                })?;
                            let mut ineqs = inv_ineqs.clone();
                            ineqs.extend(its.rules[r0].guard.ineqs.iter().cloned());
                            ineqs.extend(g1_back.ineqs);
                            let mut mods = its.rules[r0].guard.mods.clone();
                            mods.extend(g1_back.mods);
                            if !is_unsat(n, &[], &ineqs, &mods) {
                                return Err(format!(
                                    "FiniteStepTermination(1) failed: chain ({r0} -> {r1}) is feasible"
                                ));
                            }
                        }
                    }
                }
                2 => {
                    for r0 in 0..m {
                        for r1 in 0..m {
                            let u01 = compose_updates(&its.rules[r1].update, &its.rules[r0].update)
                                .ok_or_else(|| "overflow composing 2-step updates".to_owned())?;
                            let g1_back = its.rules[r1]
                                .guard
                                .compose_update(&its.rules[r0].update)
                                .ok_or_else(|| "overflow composing guard1".to_owned())?;
                            for r2 in 0..m {
                                let g2_back = its.rules[r2]
                                    .guard
                                    .compose_update(&u01)
                                    .ok_or_else(|| "overflow composing guard2".to_owned())?;
                                let mut ineqs = inv_ineqs.clone();
                                ineqs.extend(its.rules[r0].guard.ineqs.iter().cloned());
                                ineqs.extend(g1_back.ineqs.iter().cloned());
                                ineqs.extend(g2_back.ineqs);
                                let mut mods = its.rules[r0].guard.mods.clone();
                                mods.extend(g1_back.mods.iter().cloned());
                                mods.extend(g2_back.mods);
                                if !is_unsat(n, &[], &ineqs, &mods) {
                                    return Err(format!(
                                        "FiniteStepTermination(2) failed: chain ({r0}->{r1}->{r2}) is feasible"
                                    ));
                                }
                            }
                        }
                    }
                }
                _ => unreachable!(),
            }
            Ok(())
        }
    }
}

fn compose_updates(outer: &[ItsLinExpr], inner: &[ItsLinExpr]) -> Option<Vec<ItsLinExpr>> {
    outer.iter().map(|e| e.compose_update(inner)).collect()
}

fn verify_invariant_base_and_step(
    its: &NondetIts,
    inv_eqs: &[ItsLinIneq],
    inv_ineqs: &[ItsLinIneq],
    inv_mods: &[ItsModGuard],
) -> Result<(), String> {
    let n = its.dim();
    // VC1: Init => Inv.
    for (i, eq) in inv_eqs.iter().enumerate() {
        if !entails_eq(n, &[], &its.init.ineqs, &its.init.mods, eq) {
            return Err(format!("VC1 failed: init does not imply inv equality[{i}]"));
        }
    }
    for (i, iq) in inv_ineqs.iter().enumerate() {
        if !entails_ineq(n, &[], &its.init.ineqs, &its.init.mods, iq) {
            return Err(format!("VC1 failed: init does not imply inv ineq[{i}]"));
        }
    }
    for (i, mg) in inv_mods.iter().enumerate() {
        if !entails_mod(n, &[], &its.init.ineqs, &its.init.mods, mg) {
            return Err(format!("VC1 failed: init does not imply inv mod[{i}]"));
        }
    }

    // VC2: For every rule T_j, Inv ∧ Guard_j => Inv'.
    for (rj, rule) in its.rules.iter().enumerate() {
        let mut prem_ineqs = inv_ineqs.to_vec();
        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
        let mut prem_mods = inv_mods.to_vec();
        prem_mods.extend(rule.guard.mods.iter().cloned());

        for (i, eq) in inv_eqs.iter().enumerate() {
            let next_eq = eq
                .compose_update(&rule.update)
                .ok_or_else(|| format!("overflow composing eq[{i}] on rule {rj}"))?;
            if !entails_eq(n, inv_eqs, &prem_ineqs, &prem_mods, &next_eq) {
                return Err(format!("VC2 failed: rule {rj} breaks inv equality[{i}]"));
            }
        }
        for (i, iq) in inv_ineqs.iter().enumerate() {
            let next_iq = iq
                .compose_update(&rule.update)
                .ok_or_else(|| format!("overflow composing ineq[{i}] on rule {rj}"))?;
            if !entails_ineq(n, inv_eqs, &prem_ineqs, &prem_mods, &next_iq) {
                return Err(format!("VC2 failed: rule {rj} breaks inv ineq[{i}]"));
            }
        }
        for (i, mg) in inv_mods.iter().enumerate() {
            let next_mg = mg
                .compose_update(&rule.update)
                .ok_or_else(|| format!("overflow composing mod[{i}] on rule {rj}"))?;
            if !entails_mod(n, inv_eqs, &prem_ineqs, &prem_mods, &next_mg) {
                return Err(format!("VC2 failed: rule {rj} breaks inv mod[{i}]"));
            }
        }
    }
    Ok(())
}

pub(crate) fn verify_inductive_safety(
    its: &NondetIts,
    unsafe_disjuncts: &[ItsConjunction],
    inv_eqs: &[ItsLinIneq],
    inv_ineqs: &[ItsLinIneq],
    inv_mods: &[ItsModGuard],
) -> Result<(), String> {
    verify_invariant_base_and_step(its, inv_eqs, inv_ineqs, inv_mods)?;
    let n = its.dim();
    for (ui, cube) in unsafe_disjuncts.iter().enumerate() {
        let mut all_ineqs = inv_ineqs.to_vec();
        all_ineqs.extend(cube.ineqs.iter().cloned());
        let mut all_mods = inv_mods.to_vec();
        all_mods.extend(cube.mods.iter().cloned());
        if !is_unsat(n, inv_eqs, &all_ineqs, &all_mods) {
            return Err(format!(
                "VC3 failed: invariant does not refute unsafe_disjuncts[{ui}]"
            ));
        }
    }
    Ok(())
}

/// Verify a [`NondetIts`] against an [`ItsSafetyQuery`] using exact zero-float engines.
///
/// Every `Safe` / `Terminating` certificate is independently checked by [`verify_its_cert`].
#[must_use]
pub fn verify_its(its: &NondetIts, query: &ItsSafetyQuery) -> ItsVerdict {
    if let Err(e) = its.validate().and_then(|()| query.validate(its.dim())) {
        return ItsVerdict::Unknown { reason: e };
    }

    match query {
        ItsSafetyQuery::Safety { unsafe_disjuncts } => {
            // Fast check: if init itself is UNSAT, system is vacuously safe.
            if is_unsat(its.dim(), &[], &its.init.ineqs, &its.init.mods) {
                let cert = ItsCert::Octagon {
                    ineqs: vec![ItsLinIneq::new(vec![0; its.dim()], -1)],
                };
                if verify_its_cert(its, query, &cert).is_ok() {
                    return ItsVerdict::Safe { cert };
                }
            }
            // Fast check: empty unsafe_disjuncts is vacuously safe (`Inv = true`).
            if unsafe_disjuncts.is_empty() {
                let cert = ItsCert::Octagon { ineqs: Vec::new() };
                if verify_its_cert(its, query, &cert).is_ok() {
                    return ItsVerdict::Safe { cert };
                }
            }
            // Step 1: Bounded exact BFS counterexample search so reachable bugs fail fast.
            if let Some(cex) = bfs_safety_counterexample(its, unsafe_disjuncts) {
                return cex;
            }
            // Step 2: Engine 3 (ModularInvariant) when unsafe or guards involve congruences.
            if unsafe_disjuncts.iter().any(|c| !c.mods.is_empty()) {
                if let Some(cert) = discover_modular_invariant(its, unsafe_disjuncts) {
                    if verify_its_cert(its, query, &cert).is_ok() {
                        return ItsVerdict::Safe { cert };
                    }
                }
            }
            // Step 3: Engine 2 (FarkasPolyhedron: Karr equalities + polyhedral templates).
            if let Some(cert) = discover_farkas_polyhedron(its, unsafe_disjuncts) {
                if verify_its_cert(its, query, &cert).is_ok() {
                    return ItsVerdict::Safe { cert };
                }
            }
            // Step 4: Engine 1 (Octagon universal multi-rule invariant).
            if let Some(cert) = discover_octagon_safety(its, unsafe_disjuncts) {
                if verify_its_cert(its, query, &cert).is_ok() {
                    return ItsVerdict::Safe { cert };
                }
            }
            // Step 5: Fallback ModularInvariant even if unsafe is pure LIA (e.g. odd == even).
            if let Some(cert) = discover_modular_invariant(its, unsafe_disjuncts) {
                if verify_its_cert(its, query, &cert).is_ok() {
                    return ItsVerdict::Safe { cert };
                }
            }
            ItsVerdict::Unknown {
                reason: "no verified inductive safety invariant or bounded counterexample found"
                    .to_owned(),
            }
        }
        ItsSafetyQuery::Termination => {
            if let Some(cert) = discover_termination(its) {
                if verify_its_cert(its, query, &cert).is_ok() {
                    return ItsVerdict::Terminating { cert };
                }
            }
            ItsVerdict::Unknown {
                reason:
                    "no verified linear ranking function or finite-step termination proof found"
                        .to_owned(),
            }
        }
    }
}

// ============================================================================
// Engine 5: Exact Bounded BFS Safety Counterexample Search
// ============================================================================

fn bfs_safety_counterexample(
    its: &NondetIts,
    unsafe_disjuncts: &[ItsConjunction],
) -> Option<ItsVerdict> {
    let n = its.dim();
    let seeds = find_feasible_points(n, &its.init, 12);
    if seeds.is_empty() {
        return None;
    }

    let is_unsafe = |st: &[i128]| -> bool {
        unsafe_disjuncts
            .iter()
            .any(|cube| cube.holds(st) == Some(true))
    };

    for init_pt in seeds {
        if its.init.holds(&init_pt) != Some(true) {
            continue;
        }
        if is_unsafe(&init_pt) {
            let init_i64: Vec<i64> = init_pt
                .iter()
                .map(|&v| i64::try_from(v).ok())
                .collect::<Option<_>>()?;
            return Some(ItsVerdict::Counterexample {
                initial_state: init_i64,
                steps: Vec::new(),
            });
        }
        let mut visited: HashSet<Vec<i128>> = HashSet::new();
        visited.insert(init_pt.clone());
        type BfsPath = Vec<(usize, Vec<i128>)>;
        let mut queue: VecDeque<(Vec<i128>, BfsPath)> = VecDeque::new();
        queue.push_back((init_pt.clone(), Vec::new()));

        while let Some((cur, path)) = queue.pop_front() {
            if path.len() >= MAX_BFS_DEPTH || visited.len() >= MAX_BFS_STATES {
                continue;
            }
            for (rj, rule) in its.rules.iter().enumerate() {
                if rule.guard.holds(&cur) != Some(true) {
                    continue;
                }
                let Some(next) = rule.apply(&cur) else {
                    continue;
                };
                if next.iter().any(|&v| v.unsigned_abs() > 1_000_000_000_000) {
                    continue;
                }
                if is_unsafe(&next) {
                    let mut full_path = path.clone();
                    full_path.push((rj, next));
                    return build_verified_cex(its, &init_pt, &full_path, unsafe_disjuncts);
                }
                if visited.insert(next.clone()) {
                    let mut next_path = path.clone();
                    next_path.push((rj, next.clone()));
                    queue.push_back((next, next_path));
                }
            }
        }
    }
    None
}

fn build_verified_cex(
    its: &NondetIts,
    init_pt: &[i128],
    path: &[(usize, Vec<i128>)],
    unsafe_disjuncts: &[ItsConjunction],
) -> Option<ItsVerdict> {
    if its.init.holds(init_pt) != Some(true) {
        return None;
    }
    let init_i64: Vec<i64> = init_pt
        .iter()
        .map(|&v| i64::try_from(v).ok())
        .collect::<Option<_>>()?;
    let mut cur = init_pt.to_vec();
    let mut steps = Vec::with_capacity(path.len());
    for (rj, expected) in path {
        let rule = its.rules.get(*rj)?;
        if rule.guard.holds(&cur) != Some(true) {
            return None;
        }
        let actual = rule.apply(&cur)?;
        if &actual != expected {
            return None;
        }
        let st_i64: Vec<i64> = actual
            .iter()
            .map(|&v| i64::try_from(v).ok())
            .collect::<Option<_>>()?;
        let rname = if rule.name.is_empty() {
            format!("rule_{rj}")
        } else {
            rule.name.clone()
        };
        steps.push(ItsTraceStep {
            rule_index: *rj,
            rule_name: rname,
            state: st_i64,
        });
        cur = actual;
    }
    if !unsafe_disjuncts
        .iter()
        .any(|cube| cube.holds(&cur) == Some(true))
    {
        return None;
    }
    Some(ItsVerdict::Counterexample {
        initial_state: init_i64,
        steps,
    })
}
