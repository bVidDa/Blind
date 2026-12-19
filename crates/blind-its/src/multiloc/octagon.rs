//! Per-location Octagon invariant synthesis (`PerLocOctagon`) and shared
//! forward template abstract interpretation over exact `i128` arithmetic.

use crate::solver::{entails_ineq, exact_upper_bound, is_unsat, rule_ext_premises, BoundResult};
use crate::{ItsLinExpr, ItsLinIneq, ItsModGuard};

use super::accel::{active_vars_for_rules, close_active_vars_with_conj, projected_octagonal_forms};
use super::verify::verify_multiloc_cert;
use super::{MultiLocCert, MultiLocIts, MultiLocRule, MultiLocSafetyQuery, MultiLocSpec};

/// Enumerate all canonical octagonal linear forms `±x_i` and `±x_i ± x_j (i < j)`.
pub(crate) fn octagonal_forms(n: usize) -> Vec<Vec<i64>> {
    let mut forms = Vec::with_capacity(2 * n + 2 * n * n.saturating_sub(1));
    for i in 0..n {
        for s in [1i64, -1] {
            let mut v = vec![0i64; n];
            v[i] = s;
            forms.push(v);
        }
    }
    for i in 0..n {
        for j in (i + 1)..n {
            for si in [1i64, -1] {
                for sj in [1i64, -1] {
                    let mut v = vec![0i64; n];
                    v[i] = si;
                    v[j] = sj;
                    forms.push(v);
                }
            }
        }
    }
    forms
}

fn bounds_to_ineqs(forms: &[Vec<i64>], bounds: &[Option<i128>]) -> Vec<ItsLinIneq> {
    let mut out = Vec::new();
    for (form, b) in forms.iter().zip(bounds.iter()) {
        if let Some(ub) = *b {
            if let Ok(ub64) = i64::try_from(ub) {
                out.push(ItsLinIneq::new(form.clone(), ub64));
            }
        }
    }
    out
}

/// Forward per-location abstract interpretation over template directions `forms` with
/// guard/bad-derived threshold widening, optional fixed equalities/congruences, and exact soundness pruning.
pub(crate) fn compute_per_loc_template_bounds(
    its: &MultiLocIts,
    forms: &[Vec<i64>],
    extra_thresholds: &[Vec<Vec<i128>>],
    fixed_eqs: &[Vec<ItsLinIneq>],
    fixed_mods: &[Vec<ItsModGuard>],
) -> Vec<Vec<ItsLinIneq>> {
    let n = its.num_vars;
    let l = its.num_locs;
    let nf = forms.len();

    let mut thresholds: Vec<Vec<Vec<i128>>> = vec![vec![Vec::new(); nf]; l];
    for loc in 0..l {
        for fi in 0..nf {
            let mut ts = vec![0i128, 1, -1];
            if let Some(loc_ext) = extra_thresholds.get(loc) {
                if let Some(ext) = loc_ext.get(fi) {
                    ts.extend(ext.iter().copied());
                }
            }
            let expr = ItsLinExpr::new(forms[fi].clone(), 0);
            for rule in &its.rules {
                let mut r_mods = fixed_mods[rule.from_loc].clone();
                r_mods.extend(rule.all_mods());
                if rule.from_loc == loc {
                    if let BoundResult::Bounded(ub) =
                        exact_upper_bound(n, &fixed_eqs[loc], &rule.guard.ineqs, &r_mods, &expr)
                    {
                        ts.push(ub);
                    }
                }
                if rule.to_loc == loc {
                    if let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                        n,
                        &fixed_eqs[rule.from_loc],
                        &rule.guard.ineqs,
                        &r_mods,
                        &rule.div_witnesses,
                    ) {
                        if let Some(comp) = expr.compose_update(&rule.update) {
                            if let BoundResult::Bounded(ub) =
                                exact_upper_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &comp)
                            {
                                ts.push(ub);
                            }
                        }
                    }
                }
            }
            ts.sort_unstable();
            ts.dedup();
            thresholds[loc][fi] = ts;
        }
    }

    let mut reachable = vec![false; l];
    let mut bounds: Vec<Vec<Option<i128>>> = vec![vec![None; nf]; l];
    if !is_unsat(
        n,
        &[],
        &its.init_constraints.ineqs,
        &its.init_constraints.mods,
    ) {
        reachable[its.init_loc] = true;
        let mut init_mods = its.init_constraints.mods.clone();
        init_mods.extend(fixed_mods[its.init_loc].iter().cloned());
        for (fi, form) in forms.iter().enumerate() {
            let expr = ItsLinExpr::new(form.clone(), 0);
            match exact_upper_bound(
                n,
                &fixed_eqs[its.init_loc],
                &its.init_constraints.ineqs,
                &init_mods,
                &expr,
            ) {
                BoundResult::Unsat => {
                    reachable[its.init_loc] = false;
                    break;
                }
                BoundResult::Bounded(ub) => bounds[its.init_loc][fi] = Some(ub),
                BoundResult::Unbounded => bounds[its.init_loc][fi] = None,
            }
        }
    }

    for iter in 0..24usize {
        let cur_ineqs: Vec<Vec<ItsLinIneq>> = (0..l)
            .map(|loc| {
                if reachable[loc] {
                    bounds_to_ineqs(forms, &bounds[loc])
                } else {
                    vec![ItsLinIneq::new(vec![0; n], -1)]
                }
            })
            .collect();

        let mut next_reach = reachable.clone();
        let mut next_bounds = bounds.clone();
        let mut touched_new = vec![false; l];

        for rule in &its.rules {
            let u = rule.from_loc;
            let v = rule.to_loc;
            if !reachable[u] {
                continue;
            }
            let mut prem_ineqs = cur_ineqs[u].clone();
            prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
            let mut prem_mods = fixed_mods[u].clone();
            prem_mods.extend(rule.all_mods());
            let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                n,
                &fixed_eqs[u],
                &prem_ineqs,
                &prem_mods,
                &rule.div_witnesses,
            ) else {
                next_reach[v] = true;
                next_bounds[v] = vec![None; nf];
                continue;
            };
            if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
                continue;
            }

            let first_visit = !next_reach[v];
            next_reach[v] = true;
            if first_visit {
                touched_new[v] = true;
            }

            for (fi, form) in forms.iter().enumerate() {
                if !first_visit && next_bounds[v][fi].is_none() {
                    continue;
                }
                let expr = ItsLinExpr::new(form.clone(), 0);
                let Some(comp) = expr.compose_update(&rule.update) else {
                    next_bounds[v][fi] = None;
                    continue;
                };
                let ub_opt =
                    match exact_upper_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &comp) {
                        BoundResult::Unsat => continue,
                        BoundResult::Unbounded => None,
                        BoundResult::Bounded(ub) => Some(ub),
                    };
                if first_visit {
                    next_bounds[v][fi] = ub_opt;
                } else {
                    next_bounds[v][fi] = match (next_bounds[v][fi], ub_opt) {
                        (Some(old), Some(new_v)) => Some(old.max(new_v)),
                        _ => None,
                    };
                }
            }
        }

        if next_reach == reachable && next_bounds == bounds {
            break;
        }
        if iter >= 4 {
            for loc in 0..l {
                if !reachable[loc] || touched_new[loc] {
                    continue;
                }
                for fi in 0..nf {
                    if let (Some(old), Some(new_v)) = (bounds[loc][fi], next_bounds[loc][fi]) {
                        if new_v > old {
                            next_bounds[loc][fi] =
                                thresholds[loc][fi].iter().copied().find(|&t| t >= new_v);
                        }
                    }
                }
            }
        }
        reachable = next_reach;
        bounds = next_bounds;
    }

    loop {
        let cur_ineqs: Vec<Vec<ItsLinIneq>> = (0..l)
            .map(|loc| {
                if reachable[loc] {
                    bounds_to_ineqs(forms, &bounds[loc])
                } else {
                    vec![ItsLinIneq::new(vec![0; n], -1)]
                }
            })
            .collect();
        let mut changed = false;

        for rule in &its.rules {
            if reachable[rule.from_loc] && !reachable[rule.to_loc] {
                let mut prem_ineqs = cur_ineqs[rule.from_loc].clone();
                prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
                let mut prem_mods = fixed_mods[rule.from_loc].clone();
                prem_mods.extend(rule.all_mods());
                let unsat = rule_ext_premises(
                    n,
                    &fixed_eqs[rule.from_loc],
                    &prem_ineqs,
                    &prem_mods,
                    &rule.div_witnesses,
                )
                .is_some_and(|(ed, ee, ei, em)| is_unsat(ed, &ee, &ei, &em));
                if !unsat {
                    reachable[rule.to_loc] = true;
                    bounds[rule.to_loc] = vec![None; nf];
                    changed = true;
                }
            }
        }
        if changed {
            continue;
        }

        for loc in 0..l {
            if !reachable[loc] {
                continue;
            }
            for (fi, form) in forms.iter().enumerate() {
                let Some(ub) = bounds[loc][fi] else {
                    continue;
                };
                let Ok(ub64) = i64::try_from(ub) else {
                    bounds[loc][fi] = None;
                    changed = true;
                    continue;
                };
                let target = ItsLinIneq::new(form.clone(), ub64);
                let mut ok = if loc == its.init_loc {
                    entails_ineq(
                        n,
                        &[],
                        &its.init_constraints.ineqs,
                        &its.init_constraints.mods,
                        &target,
                    )
                } else {
                    true
                };
                if ok {
                    for rule in &its.rules {
                        if rule.to_loc != loc || !reachable[rule.from_loc] {
                            continue;
                        }
                        let Some(next_t) = target.compose_update(&rule.update) else {
                            ok = false;
                            break;
                        };
                        let mut prem_ineqs = cur_ineqs[rule.from_loc].clone();
                        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
                        let mut prem_mods = fixed_mods[rule.from_loc].clone();
                        prem_mods.extend(rule.all_mods());
                        let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                            n,
                            &fixed_eqs[rule.from_loc],
                            &prem_ineqs,
                            &prem_mods,
                            &rule.div_witnesses,
                        ) else {
                            ok = false;
                            break;
                        };
                        if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_t) {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    bounds[loc][fi] = None;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    (0..l)
        .map(|loc| {
            if reachable[loc] {
                bounds_to_ineqs(forms, &bounds[loc])
            } else {
                vec![ItsLinIneq::new(vec![0; n], -1)]
            }
        })
        .collect()
}

pub(crate) fn discover_per_loc_octagon(
    spec: &MultiLocSpec,
    query: &MultiLocSafetyQuery,
) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let forms = if n <= 8 {
        octagonal_forms(n)
    } else {
        // SCC/active-variable projection lifts the n <= 8 cap when only <= 8 vars are active.
        let rule_refs: Vec<&MultiLocRule> = its.rules.iter().collect();
        let mut active =
            active_vars_for_rules(n, &rule_refs, &query.bad_guard.ineqs, &query.all_mods());
        close_active_vars_with_conj(n, &mut active, &its.init_constraints);
        if active.is_empty() || active.len() > 8 {
            return None;
        }
        projected_octagonal_forms(n, &active)
    };
    let mut extra = vec![vec![Vec::new(); forms.len()]; its.num_locs];
    for iq in &query.bad_guard.ineqs {
        if let Some(neg) = iq.negate_int() {
            if let Some(fi) = forms.iter().position(|f| f == &neg.coeffs) {
                extra[query.bad_loc][fi].push(i128::from(neg.rhs));
            }
        }
    }
    let empty_eqs = vec![Vec::new(); its.num_locs];
    let empty_mods = vec![Vec::new(); its.num_locs];
    let mut per_loc_bounds =
        compute_per_loc_template_bounds(its, &forms, &extra, &empty_eqs, &empty_mods);
    let cert = MultiLocCert::PerLocOctagon {
        per_loc_bounds: per_loc_bounds.clone(),
    };
    if !verify_multiloc_cert(spec, &cert) {
        return None;
    }
    for loc in 0..its.num_locs {
        let mut i = 0;
        while i < per_loc_bounds[loc].len() {
            let removed = per_loc_bounds[loc].remove(i);
            let test = MultiLocCert::PerLocOctagon {
                per_loc_bounds: per_loc_bounds.clone(),
            };
            if !verify_multiloc_cert(spec, &test) {
                per_loc_bounds[loc].insert(i, removed);
                i += 1;
            }
        }
    }
    Some(MultiLocCert::PerLocOctagon { per_loc_bounds })
}
