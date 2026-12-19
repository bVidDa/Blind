//! Termination discovery engines (`FiniteStepTermination` + Podelski-Rybalchenko `RankingTermination`).

use super::engines::{compute_inductive_octagon, discover_affine_equalities};
use super::solver::{
    entails_ineq, exact_lower_bound, exact_upper_bound, extend_expr, gcd_slice, is_unsat,
    rule_ext_premises, BoundResult, Row128,
};
use super::solver_search::find_rational_feasible_point;
use super::verify::verify_its_cert;
use super::{ItsCert, ItsLinExpr, ItsLinIneq, ItsRule, ItsSafetyQuery, NondetIts};

pub(crate) fn discover_termination(its: &NondetIts) -> Option<ItsCert> {
    let n = its.dim();

    // 1. 0-step / 1-step / 2-step finite-step guard-disabling termination.
    let oct_inv = compute_inductive_octagon(its, &[]);
    for inv_ineqs in [Vec::new(), oct_inv.clone()] {
        for max_steps in [0usize, 1, 2] {
            if max_steps == 2 && its.rules.len() > 4 {
                continue;
            }
            let cert = ItsCert::FiniteStepTermination {
                max_steps,
                inv_ineqs: inv_ineqs.clone(),
                witness_notes: vec![format!(
                    "all {}-step transition chains are unsatisfiable under exact LIA/modular refutation",
                    max_steps + 1
                )],
            };
            if verify_its_cert(its, &ItsSafetyQuery::Termination, &cert).is_ok() {
                return Some(cert);
            }
        }
    }

    // 2. Exact Linear Ranking Function Synthesis (`ItsRankingTermination`).
    let karr_eqs = discover_affine_equalities(its);
    let inv_tiers: Vec<(Vec<ItsLinIneq>, Vec<ItsLinIneq>)> = vec![
        (Vec::new(), Vec::new()),
        (Vec::new(), oct_inv.clone()),
        (karr_eqs, oct_inv),
    ];

    for (inv_eqs, inv_ineqs) in inv_tiers {
        if let Some(cert) = synthesize_linear_ranking(its, &inv_eqs, &inv_ineqs) {
            if verify_its_cert(its, &ItsSafetyQuery::Termination, &cert).is_ok() {
                return Some(prune_ranking_inv(its, cert));
            }
        }
    }

    // Fallback: unreachable init implies vacuous termination.
    if is_unsat(n, &[], &its.init.ineqs, &its.init.mods) {
        let cert = ItsCert::FiniteStepTermination {
            max_steps: 0,
            inv_ineqs: vec![ItsLinIneq::new(vec![0; n], -1)],
            witness_notes: vec!["initial state constraint is unsatisfiable".to_owned()],
        };
        if verify_its_cert(its, &ItsSafetyQuery::Termination, &cert).is_ok() {
            return Some(cert);
        }
    }
    None
}

fn prune_ranking_inv(its: &NondetIts, cert: ItsCert) -> ItsCert {
    if let ItsCert::RankingTermination {
        ranking,
        lower_bound,
        inv_equalities,
        mut inv_ineqs,
        inv_mods,
    } = cert
    {
        let mut i = 0;
        while i < inv_ineqs.len() {
            let rem = inv_ineqs.remove(i);
            let test = ItsCert::RankingTermination {
                ranking: ranking.clone(),
                lower_bound,
                inv_equalities: inv_equalities.clone(),
                inv_ineqs: inv_ineqs.clone(),
                inv_mods: inv_mods.clone(),
            };
            if verify_its_cert(its, &ItsSafetyQuery::Termination, &test).is_err() {
                inv_ineqs.insert(i, rem);
                i += 1;
            }
        }
        return ItsCert::RankingTermination {
            ranking,
            lower_bound,
            inv_equalities,
            inv_ineqs,
            inv_mods,
        };
    }
    cert
}

fn synthesize_linear_ranking(
    its: &NondetIts,
    inv_eqs: &[ItsLinIneq],
    inv_ineqs: &[ItsLinIneq],
) -> Option<ItsCert> {
    let n = its.dim();

    let try_weights = |w: &[i64]| -> Option<ItsCert> {
        if w.iter().all(|&c| c == 0) {
            return None;
        }
        let ranking = ItsLinExpr::new(w.to_vec(), 0);
        let mut global_lb: Option<i128> = None;
        for rule in &its.rules {
            let mut prem_ineqs = inv_ineqs.to_vec();
            prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
            let (ext_dim, ext_eqs, ext_ineqs, ext_mods) = rule_ext_premises(
                n,
                inv_eqs,
                &prem_ineqs,
                &rule.guard.mods,
                &rule.div_witnesses,
            )?;
            if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
                continue;
            }
            let next_r = ranking.compose_update(&rule.update)?;
            let cur_r = extend_expr(&ranking, ext_dim);
            let diff = next_r.sub(&cur_r)?;
            let dec_rhs = (-1i64).checked_sub(diff.constant)?;
            let dec_ineq = ItsLinIneq::new(diff.coeffs, dec_rhs);
            if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &dec_ineq) {
                return None;
            }
            match exact_lower_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &cur_r) {
                BoundResult::Unsat => {}
                BoundResult::Unbounded => return None,
                BoundResult::Bounded(lb) => {
                    global_lb = Some(global_lb.map_or(lb, |cur| cur.min(lb)));
                }
            }
        }
        let lb64 = i64::try_from(global_lb.unwrap_or(0)).ok()?;
        Some(ItsCert::RankingTermination {
            ranking,
            lower_bound: lb64,
            inv_equalities: inv_eqs.to_vec(),
            inv_ineqs: inv_ineqs.to_vec(),
            inv_mods: Vec::new(),
        })
    };

    for i in 0..n {
        for s in [1i64, -1] {
            let mut w = vec![0i64; n];
            w[i] = s;
            if let Some(cert) = try_weights(&w) {
                return Some(cert);
            }
        }
    }

    if let Some(w) = solve_constant_delta_ranking_lp(its, inv_eqs, inv_ineqs) {
        if let Some(cert) = try_weights(&w) {
            return Some(cert);
        }
    }

    if let Some(w) = solve_farkas_ranking_lp(its, inv_eqs, inv_ineqs) {
        if let Some(cert) = try_weights(&w) {
            return Some(cert);
        }
    }

    if n <= 3 {
        let mut w = vec![0i64; n];
        if let Some(cert) = search_small_weights(0, n, 4, &mut w, &try_weights) {
            return Some(cert);
        }
    }
    None
}

fn search_small_weights<F>(
    idx: usize,
    n: usize,
    bound: i64,
    w: &mut [i64],
    try_w: &F,
) -> Option<ItsCert>
where
    F: Fn(&[i64]) -> Option<ItsCert>,
{
    if idx == n {
        return try_w(w);
    }
    for v in [0i64, 1, -1, 2, -2, 3, -3, 4, -4] {
        if v.abs() > bound {
            continue;
        }
        w[idx] = v;
        if let Some(cert) = search_small_weights(idx + 1, n, bound, w, try_w) {
            return Some(cert);
        }
    }
    None
}

fn is_identity_linear_part(rule: &ItsRule) -> bool {
    rule.div_witnesses.is_empty()
        && rule.update.iter().enumerate().all(|(i, expr)| {
            expr.coeffs
                .iter()
                .enumerate()
                .all(|(j, &c)| if i == j { c == 1 } else { c == 0 })
        })
}

fn solve_constant_delta_ranking_lp(
    its: &NondetIts,
    inv_eqs: &[ItsLinIneq],
    inv_ineqs: &[ItsLinIneq],
) -> Option<Vec<i64>> {
    if its.rules.iter().any(|r| !r.div_witnesses.is_empty()) {
        return None;
    }
    let n = its.dim();
    let mut rows: Vec<Row128> = Vec::new();
    let mut has_active = false;
    for rule in &its.rules {
        let mut prem_ineqs = inv_ineqs.to_vec();
        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
        if is_unsat(n, inv_eqs, &prem_ineqs, &rule.guard.mods) {
            continue;
        }
        if !is_identity_linear_part(rule) {
            return None;
        }
        has_active = true;
        let coeffs: Vec<i128> = rule.update.iter().map(|u| i128::from(u.constant)).collect();
        rows.push(Row128 { coeffs, rhs: -1 });
    }
    if !has_active {
        return None;
    }
    for i in 0..n {
        let e = ItsLinExpr::var(n, i);
        let all_lb = its.rules.iter().all(|rule| {
            let mut prem = inv_ineqs.to_vec();
            prem.extend(rule.guard.ineqs.iter().cloned());
            !matches!(
                exact_lower_bound(n, inv_eqs, &prem, &rule.guard.mods, &e),
                BoundResult::Unbounded
            )
        });
        let all_ub = its.rules.iter().all(|rule| {
            let mut prem = inv_ineqs.to_vec();
            prem.extend(rule.guard.ineqs.iter().cloned());
            !matches!(
                exact_upper_bound(n, inv_eqs, &prem, &rule.guard.mods, &e),
                BoundResult::Unbounded
            )
        });
        if all_lb && !all_ub {
            let mut c = vec![0i128; n];
            c[i] = -1;
            rows.push(Row128 { coeffs: c, rhs: 0 });
        } else if all_ub && !all_lb {
            let mut c = vec![0i128; n];
            c[i] = 1;
            rows.push(Row128 { coeffs: c, rhs: 0 });
        } else if !all_lb && !all_ub {
            let mut c1 = vec![0i128; n];
            c1[i] = 1;
            let mut c2 = vec![0i128; n];
            c2[i] = -1;
            rows.push(Row128 { coeffs: c1, rhs: 0 });
            rows.push(Row128 { coeffs: c2, rhs: 0 });
        }
    }
    let sol = find_rational_feasible_point(n, rows)?;
    sol.into_iter().map(|v| i64::try_from(v).ok()).collect()
}

fn solve_farkas_ranking_lp(
    its: &NondetIts,
    inv_eqs: &[ItsLinIneq],
    inv_ineqs: &[ItsLinIneq],
) -> Option<Vec<i64>> {
    if its.rules.iter().any(|r| !r.div_witnesses.is_empty()) {
        return None;
    }
    let n = its.dim();
    let mut active: Vec<(&ItsRule, Vec<ItsLinIneq>)> = Vec::new();
    for rule in &its.rules {
        let mut g = inv_ineqs.to_vec();
        for eq in inv_eqs {
            g.push(eq.clone());
            if let Some(f) = eq.flipped() {
                g.push(f);
            }
        }
        g.extend(rule.guard.ineqs.iter().cloned());
        if is_unsat(n, inv_eqs, &g, &rule.guard.mods) {
            continue;
        }
        active.push((rule, g));
    }
    if active.is_empty() {
        return None;
    }

    let mut lam_offsets = Vec::with_capacity(active.len());
    let mut total_vars = n;
    for (_, g) in &active {
        lam_offsets.push(total_vars);
        total_vars += g.len();
    }
    if total_vars > 24 {
        return None;
    }

    let mut rows: Vec<Row128> = Vec::new();
    for (idx, (rule, g)) in active.iter().enumerate() {
        let off = lam_offsets[idx];
        let m = g.len();
        for r in 0..m {
            let mut c = vec![0i128; total_vars];
            c[off + r] = -1;
            rows.push(Row128 { coeffs: c, rhs: 0 });
        }
        for col in 0..n {
            let mut eq = vec![0i128; total_vars];
            for r in 0..m {
                eq[off + r] = i128::from(g[r].coeffs[col]);
            }
            for i in 0..n {
                let d_ic = i128::from(rule.update[i].coeffs[col]) - i128::from(i == col);
                eq[i] = -d_ic;
            }
            let neg_eq: Vec<i128> = eq.iter().map(|&v| -v).collect();
            rows.push(Row128 { coeffs: eq, rhs: 0 });
            rows.push(Row128 {
                coeffs: neg_eq,
                rhs: 0,
            });
        }
        let mut dec = vec![0i128; total_vars];
        for r in 0..m {
            dec[off + r] = i128::from(g[r].rhs);
        }
        for i in 0..n {
            dec[i] = i128::from(rule.update[i].constant);
        }
        rows.push(Row128 {
            coeffs: dec,
            rhs: -1,
        });
    }

    for i in 0..n {
        let e = ItsLinExpr::var(n, i);
        let all_lb = active.iter().all(|(rule, g)| {
            !matches!(
                exact_lower_bound(n, inv_eqs, g, &rule.guard.mods, &e),
                BoundResult::Unbounded
            )
        });
        let all_ub = active.iter().all(|(rule, g)| {
            !matches!(
                exact_upper_bound(n, inv_eqs, g, &rule.guard.mods, &e),
                BoundResult::Unbounded
            )
        });
        if all_lb && !all_ub {
            let mut c = vec![0i128; total_vars];
            c[i] = -1;
            rows.push(Row128 { coeffs: c, rhs: 0 });
        } else if all_ub && !all_lb {
            let mut c = vec![0i128; total_vars];
            c[i] = 1;
            rows.push(Row128 { coeffs: c, rhs: 0 });
        }
    }

    let sol = find_rational_feasible_point(total_vars, rows)?;
    let mut w: Vec<i128> = sol[..n].to_vec();
    let g = gcd_slice(&w);
    if g > 1 {
        for x in &mut w {
            *x /= g;
        }
    }
    w.into_iter().map(|v| i64::try_from(v).ok()).collect()
}
