//! Multi-location termination synthesis (`FinitePathTermination` + 1-level & 2-level lex `PerLocRanking`).
//!
//! Strictly zero-float (`i64`/`i128` exact arithmetic):
//! 1. Structural DAG detection (`FinitePathTermination`).
//! 2. Bounded symbolic path refutation (`FinitePathTermination`, `max_steps <= 2`).
//! 3. Per-SCC per-location 1-level & 2-level lexicographic linear ranking synthesis (`PerLocRanking`),
//!    with optional `per_loc_inv` seeding, SCC-local active variable projection (Upgrade D),
//!    exact `ItsDivWitness` premises (Upgrade C), and generic sub-SCC lifting for Tier-2 (Upgrade A).

use crate::solver::{
    exact_lower_bound, exact_upper_bound, extend_expr, is_unsat, rule_ext_premises, BoundResult,
    Row128,
};
use crate::solver_search::find_rational_feasible_point;
use crate::{ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard};

use super::accel::{
    active_vars_for_rules, lift_expr_from_active, project_conj_to_active, project_rule_to_active,
};
use super::octagon::compute_per_loc_template_bounds;
use super::ranking_lex::synthesize_scc_lex2_ranking;
use super::verify::verify_multiloc_cert;
use super::{
    compute_scc_ranks, dag_potential, reachable_dag_depths, MultiLocCert, MultiLocIts,
    MultiLocRule, MultiLocSpec,
};

pub(crate) fn discover_multiloc_termination(spec: &MultiLocSpec) -> Option<MultiLocCert> {
    let its = &spec.its;

    // 1. Structural DAG fast path.
    if let Some(depths) = reachable_dag_depths(its) {
        let cert = MultiLocCert::FinitePathTermination {
            max_steps: depths[its.init_loc],
        };
        if verify_multiloc_cert(spec, &cert) {
            return Some(cert);
        }
    }

    // 2. Small symbolic finite-path refutation (0..=2 steps, e.g. unsat init or parity lock).
    for max_steps in 0..=2usize {
        if max_steps == 2 && its.rules.len() > 6 {
            continue;
        }
        let cert = MultiLocCert::FinitePathTermination { max_steps };
        if verify_multiloc_cert(spec, &cert) {
            return Some(cert);
        }
    }

    // 3. Per-SCC Per-Location Ranking Synthesis without extra per_loc_inv first (fast & compact).
    if let Some(cert) = synthesize_per_loc_ranking(spec, &[]) {
        if verify_multiloc_cert(spec, &cert) {
            return Some(cert);
        }
    }

    // 4. Seed supporting `per_loc_inv` (bounds like `x_i >= 0` & phase equalities) and retry!
    let seeded_inv = discover_supporting_per_loc_inv(its);
    if seeded_inv.iter().any(|c| !c.is_empty()) {
        if let Some(cert) = synthesize_per_loc_ranking(spec, &seeded_inv) {
            if verify_multiloc_cert(spec, &cert) {
                return Some(prune_ranking_inv(spec, cert));
            }
        }
    }
    None
}

/// Fast supporting invariant discovery for termination (`±e_i` + init/guard directions).
fn discover_supporting_per_loc_inv(its: &MultiLocIts) -> Vec<ItsConjunction> {
    let n = its.num_vars;
    let l = its.num_locs;
    let mut forms: Vec<Vec<i64>> = Vec::new();
    let mut push_form = |c: Vec<i64>| {
        if forms.len() < 96 && c.iter().any(|&v| v != 0) && !forms.contains(&c) {
            forms.push(c);
        }
    };
    for i in 0..n {
        let mut neg = vec![0i64; n];
        neg[i] = -1;
        push_form(neg);
        let mut pos = vec![0i64; n];
        pos[i] = 1;
        push_form(pos);
    }
    for iq in &its.init_constraints.ineqs {
        push_form(iq.coeffs.clone());
    }
    for rule in &its.rules {
        for iq in &rule.guard.ineqs {
            push_form(iq.coeffs.clone());
        }
    }
    let empty_extra = vec![vec![Vec::new(); forms.len()]; l];
    let empty_eqs = vec![Vec::new(); l];
    let empty_mods: Vec<Vec<ItsModGuard>> = vec![Vec::new(); l];
    let bounds =
        compute_per_loc_template_bounds(its, &forms, &empty_extra, &empty_eqs, &empty_mods);
    bounds
        .into_iter()
        .map(|ineqs| ItsConjunction {
            ineqs,
            mods: Vec::new(),
        })
        .collect()
}

/// Greedily prune unused clauses from `per_loc_inv` while preserving micro-verifier validity.
fn prune_ranking_inv(spec: &MultiLocSpec, cert: MultiLocCert) -> MultiLocCert {
    let MultiLocCert::PerLocRanking {
        per_loc_rank,
        lower_bound,
        mut per_loc_inv,
        per_loc_rank2,
        lower_bound2,
    } = cert
    else {
        return cert;
    };
    if per_loc_inv.is_empty() {
        return MultiLocCert::PerLocRanking {
            per_loc_rank,
            lower_bound,
            per_loc_inv,
            per_loc_rank2,
            lower_bound2,
        };
    }
    // Quick check: if empty inv already verifies, drop it entirely.
    let no_inv = MultiLocCert::PerLocRanking {
        per_loc_rank: per_loc_rank.clone(),
        lower_bound,
        per_loc_inv: Vec::new(),
        per_loc_rank2: per_loc_rank2.clone(),
        lower_bound2,
    };
    if verify_multiloc_cert(spec, &no_inv) {
        return no_inv;
    }
    for loc in 0..per_loc_inv.len() {
        let mut i = 0;
        while i < per_loc_inv[loc].ineqs.len() {
            let rem = per_loc_inv[loc].ineqs.remove(i);
            let test = MultiLocCert::PerLocRanking {
                per_loc_rank: per_loc_rank.clone(),
                lower_bound,
                per_loc_inv: per_loc_inv.clone(),
                per_loc_rank2: per_loc_rank2.clone(),
                lower_bound2,
            };
            if !verify_multiloc_cert(spec, &test) {
                per_loc_inv[loc].ineqs.insert(i, rem);
                i += 1;
            }
        }
    }
    MultiLocCert::PerLocRanking {
        per_loc_rank,
        lower_bound,
        per_loc_inv,
        per_loc_rank2,
        lower_bound2,
    }
}

enum SccRankResult {
    OneLevel {
        ranks1: Vec<ItsLinExpr>,
        lb1: i128,
    },
    Lex2 {
        ranks1: Vec<ItsLinExpr>,
        lb1: i128,
        ranks2: Vec<ItsLinExpr>,
        lb2: i128,
    },
}

fn synthesize_per_loc_ranking(
    spec: &MultiLocSpec,
    per_loc_inv: &[ItsConjunction],
) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;
    let reachable = its.reachable_locs();
    let scc_rank = compute_scc_ranks(its);

    let max_scc = scc_rank.iter().copied().max().unwrap_or(0);
    let mut per_loc_rank: Vec<ItsLinExpr> = (0..l).map(|_| ItsLinExpr::zero(n)).collect();
    let mut per_loc_rank2: Vec<ItsLinExpr> = (0..l).map(|_| ItsLinExpr::zero(n)).collect();
    let mut global_lb1: Option<i128> = None;
    let mut global_lb2: Option<i128> = None;
    let mut any_lex2 = false;

    for scc_id in 0..=max_scc {
        let locs: Vec<usize> = (0..l)
            .filter(|&loc| reachable[loc] && scc_rank[loc] == scc_id)
            .collect();
        if locs.is_empty() {
            continue;
        }
        let intra_rules: Vec<&MultiLocRule> = its
            .rules
            .iter()
            .filter(|r| {
                reachable[r.from_loc]
                    && scc_rank[r.from_loc] == scc_id
                    && scc_rank[r.to_loc] == scc_id
            })
            .collect();
        if intra_rules.is_empty() {
            continue;
        }

        let loc_invs: Vec<ItsConjunction> = locs
            .iter()
            .map(|&loc| {
                if per_loc_inv.is_empty() {
                    ItsConjunction::truth()
                } else {
                    per_loc_inv[loc].clone()
                }
            })
            .collect();

        match synthesize_scc_with_projection(n, &locs, &intra_rules, &loc_invs)? {
            SccRankResult::OneLevel { ranks1, lb1 } => {
                for (&loc, r1) in locs.iter().zip(ranks1) {
                    per_loc_rank[loc] = r1;
                }
                global_lb1 = Some(global_lb1.map_or(lb1, |cur| cur.min(lb1)));
            }
            SccRankResult::Lex2 {
                ranks1,
                lb1,
                ranks2,
                lb2,
            } => {
                any_lex2 = true;
                for ((&loc, r1), r2) in locs.iter().zip(ranks1).zip(ranks2) {
                    per_loc_rank[loc] = r1;
                    per_loc_rank2[loc] = r2;
                }
                global_lb1 = Some(global_lb1.map_or(lb1, |cur| cur.min(lb1)));
                global_lb2 = Some(global_lb2.map_or(lb2, |cur| cur.min(lb2)));
            }
        }
    }

    let lb1 = i64::try_from(global_lb1.unwrap_or(0)).ok()?;
    let lb2 = i64::try_from(global_lb2.unwrap_or(0)).ok()?;
    Some(MultiLocCert::PerLocRanking {
        per_loc_rank,
        lower_bound: lb1,
        per_loc_inv: per_loc_inv.to_vec(),
        per_loc_rank2: if any_lex2 { per_loc_rank2 } else { Vec::new() },
        lower_bound2: if any_lex2 { lb2 } else { 0 },
    })
}

/// Apply SCC-local active variable projection (Upgrade D) before synthesizing a 1-level
/// or 2-level lex ranking for a single SCC.
fn synthesize_scc_with_projection(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<SccRankResult> {
    let active = active_vars_for_rules(n, rules, &[], &[]);
    if !active.is_empty() && active.len() < n {
        let proj_rules_opt: Option<Vec<MultiLocRule>> = rules
            .iter()
            .map(|r| project_rule_to_active(n, &active, r))
            .collect();
        if let Some(proj_rules) = proj_rules_opt {
            let proj_refs: Vec<&MultiLocRule> = proj_rules.iter().collect();
            let proj_invs: Vec<ItsConjunction> = loc_invs
                .iter()
                .map(|c| project_conj_to_active(n, &active, c))
                .collect();
            let m = active.len();
            if let Some(res) = synthesize_scc_1_or_2(m, locs, &proj_refs, &proj_invs) {
                return Some(match res {
                    SccRankResult::OneLevel { ranks1, lb1 } => SccRankResult::OneLevel {
                        ranks1: ranks1
                            .iter()
                            .map(|e| lift_expr_from_active(n, &active, e))
                            .collect(),
                        lb1,
                    },
                    SccRankResult::Lex2 {
                        ranks1,
                        lb1,
                        ranks2,
                        lb2,
                    } => SccRankResult::Lex2 {
                        ranks1: ranks1
                            .iter()
                            .map(|e| lift_expr_from_active(n, &active, e))
                            .collect(),
                        lb1,
                        ranks2: ranks2
                            .iter()
                            .map(|e| lift_expr_from_active(n, &active, e))
                            .collect(),
                        lb2,
                    },
                });
            }
        }
    }
    synthesize_scc_1_or_2(n, locs, rules, loc_invs)
}

fn synthesize_scc_1_or_2(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<SccRankResult> {
    if let Some((ranks1, lb1)) = synthesize_scc_ranking_1level(n, locs, rules, loc_invs) {
        return Some(SccRankResult::OneLevel { ranks1, lb1 });
    }
    if let Some((ranks1, lb1, ranks2, lb2)) = synthesize_scc_lex2_ranking(n, locs, rules, loc_invs)
    {
        return Some(SccRankResult::Lex2 {
            ranks1,
            lb1,
            ranks2,
            lb2,
        });
    }
    None
}

pub(super) fn rule_premises_with_inv(
    n: usize,
    inv: &ItsConjunction,
    rule: &MultiLocRule,
) -> Option<crate::solver::ExtPremises> {
    let mut prem_ineqs = inv.ineqs.clone();
    prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
    let mut prem_mods = inv.mods.clone();
    prem_mods.extend(rule.all_mods());
    rule_ext_premises(n, &[], &prem_ineqs, &prem_mods, &rule.div_witnesses)
}

pub(super) fn candidate_weights(n: usize) -> Vec<Vec<i64>> {
    let mut candidates: Vec<Vec<i64>> = Vec::new();
    for i in 0..n {
        for s in [1i64, -1] {
            let mut w = vec![0i64; n];
            w[i] = s;
            candidates.push(w);
        }
    }
    if n <= 6 {
        for i in 0..n {
            for j in (i + 1)..n {
                for si in [1i64, -1] {
                    for sj in [1i64, -1] {
                        let mut w = vec![0i64; n];
                        w[i] = si;
                        w[j] = sj;
                        candidates.push(w);
                    }
                }
            }
        }
    }
    if n <= 3 {
        let mut cur = vec![0i64; n];
        collect_small_weights(0, n, 3, &mut cur, &mut candidates);
    }
    candidates
}

/// Synthesize 1-level `(ranks_for_locs, lower_bound)` for a single non-trivial SCC.
pub(super) fn synthesize_scc_ranking_1level(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    let mut candidates = candidate_weights(n);
    if let Some(w) = solve_scc_uniform_farkas_lp(n, locs, rules, loc_invs) {
        candidates.insert(0, w);
    }
    for w in &candidates {
        if let Some(res) = try_weight_with_offsets(n, locs, rules, loc_invs, w) {
            return Some(res);
        }
    }
    solve_scc_per_loc_farkas_lp(n, locs, rules, loc_invs)
}

fn collect_small_weights(
    idx: usize,
    n: usize,
    bound: i64,
    cur: &mut [i64],
    out: &mut Vec<Vec<i64>>,
) {
    if out.len() >= 128 {
        return;
    }
    if idx == n {
        if cur.iter().any(|&c| c != 0) && cur.iter().any(|&c| c.abs() >= 2) {
            out.push(cur.to_vec());
        }
        return;
    }
    for v in [0i64, 1, -1, 2, -2, 3, -3] {
        if v.abs() > bound {
            continue;
        }
        cur[idx] = v;
        collect_small_weights(idx + 1, n, bound, cur, out);
    }
}

/// Given a single weight vector `w`, try `c_loc = 0` first, then exact Bellman-Ford offsets
/// (at scale 1 and scale `|locs|`) to make every intra-SCC edge strictly or weakly decreasing.
fn try_weight_with_offsets(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
    w: &[i64],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    if w.iter().all(|&c| c == 0) {
        return None;
    }
    let k = locs.len();
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);

    let base_expr = ItsLinExpr::new(w.to_vec(), 0);
    let mut active_edges: Vec<(usize, usize, i128, Option<i128>)> = Vec::new();
    let mut unbounded_edges: Vec<(usize, usize)> = Vec::new();

    for rule in rules {
        let u = loc_idx(rule.from_loc)?;
        let v = loc_idx(rule.to_loc)?;
        let (ext_dim, ext_eqs, ext_ineqs, ext_mods) =
            rule_premises_with_inv(n, &loc_invs[u], rule)?;
        if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
            continue;
        }
        let next_e = base_expr.compose_update(&rule.update)?;
        let cur_e = extend_expr(&base_expr, ext_dim);
        let diff = next_e.sub(&cur_e)?;
        let delta = match exact_upper_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &diff) {
            BoundResult::Unsat => continue,
            BoundResult::Unbounded => return None,
            BoundResult::Bounded(ub) => ub,
        };
        let lb_opt = match exact_lower_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &cur_e) {
            BoundResult::Unsat => continue,
            BoundResult::Unbounded => {
                unbounded_edges.push((u, v));
                None
            }
            BoundResult::Bounded(lb) => Some(lb),
        };
        active_edges.push((u, v, delta, lb_opt));
    }

    dag_potential(k, &unbounded_edges)?;

    // Attempt A: Zero offsets (`c_loc = 0`).
    if active_edges.iter().all(|&(_, _, d, _)| d <= 0) {
        let weak_edges: Vec<(usize, usize)> = active_edges
            .iter()
            .filter(|&&(_, _, d, _)| d == 0)
            .map(|&(u, v, _, _)| (u, v))
            .collect();
        if dag_potential(k, &weak_edges).is_some() {
            let lb = active_edges
                .iter()
                .filter_map(|&(_, _, _, lb)| lb)
                .min()
                .unwrap_or(0);
            let ranks = vec![base_expr; k];
            return Some((ranks, lb));
        }
    }

    // Attempt B: Exact Bellman-Ford offsets `c_v - c_u <= -scale * delta - 1`.
    for scale in [1i128, k as i128] {
        let scaled_w: Option<Vec<i64>> = w
            .iter()
            .map(|&c| {
                i128::from(c)
                    .checked_mul(scale)
                    .and_then(|v| i64::try_from(v).ok())
            })
            .collect();
        let Some(sw) = scaled_w else {
            continue;
        };
        let mut bf_edges: Vec<(usize, usize, i128)> = Vec::with_capacity(active_edges.len());
        let mut overflow = false;
        for &(u, v, delta, _) in &active_edges {
            let Some(sd) = delta.checked_mul(scale) else {
                overflow = true;
                break;
            };
            let Some(wt) = (-1i128).checked_sub(sd) else {
                overflow = true;
                break;
            };
            bf_edges.push((u, v, wt));
        }
        if overflow {
            continue;
        }
        if let Some(offsets) = bellman_ford_offsets(k, &bf_edges) {
            let mut ranks = Vec::with_capacity(k);
            let mut ok = true;
            for &c in &offsets {
                let Ok(c64) = i64::try_from(c) else {
                    ok = false;
                    break;
                };
                ranks.push(ItsLinExpr::new(sw.clone(), c64));
            }
            if !ok {
                continue;
            }
            let mut lb_min: Option<i128> = None;
            for &(u, _, _, lb_opt) in &active_edges {
                if let Some(lb) = lb_opt {
                    let Some(val) = lb
                        .checked_mul(scale)
                        .and_then(|x| x.checked_add(offsets[u]))
                    else {
                        ok = false;
                        break;
                    };
                    lb_min = Some(lb_min.map_or(val, |cur| cur.min(val)));
                }
            }
            if ok {
                return Some((ranks, lb_min.unwrap_or(0)));
            }
        }
    }
    None
}

/// Solve difference constraints `c[v] - c[u] <= weight` over `Z^k` via exact Bellman-Ford.
pub(super) fn bellman_ford_offsets(k: usize, edges: &[(usize, usize, i128)]) -> Option<Vec<i128>> {
    let mut dist = vec![0i128; k];
    for iter in 0..=k {
        let mut changed = false;
        for &(u, v, w) in edges {
            let cand = dist[u].checked_add(w)?;
            if cand < dist[v] {
                if iter == k {
                    return None;
                }
                dist[v] = cand;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let base = dist.first().copied().unwrap_or(0);
    for d in &mut dist {
        *d = d.checked_sub(base)?;
    }
    Some(dist)
}

/// Constant-delta uniform weight LP for an SCC (handles zero-delta acyclic fallthrough edges!).
fn solve_scc_uniform_farkas_lp(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<Vec<i64>> {
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);
    let mut rows: Vec<Row128> = Vec::new();
    let mut active_rules: Vec<(usize, &MultiLocRule)> = Vec::new();
    let mut has_nonzero = false;

    for &rule in rules {
        if !rule.div_witnesses.is_empty() {
            return None;
        }
        let u = loc_idx(rule.from_loc)?;
        let (ed, ee, ei, em) = rule_premises_with_inv(n, &loc_invs[u], rule)?;
        if is_unsat(ed, &ee, &ei, &em) {
            continue;
        }
        let is_id_lin = rule.update.iter().enumerate().all(|(i, e)| {
            e.coeffs
                .iter()
                .enumerate()
                .all(|(j, &c)| if i == j { c == 1 } else { c == 0 })
        });
        if !is_id_lin {
            return None;
        }
        active_rules.push((u, rule));
        let coeffs: Vec<i128> = rule.update.iter().map(|e| i128::from(e.constant)).collect();
        if coeffs.iter().all(|&c| c == 0) {
            if rule.from_loc == rule.to_loc {
                return None;
            }
            // Cross-location identity edge is handled by `phi`, do not force 0 <= -1.
            continue;
        }
        has_nonzero = true;
        rows.push(Row128 { coeffs, rhs: -1 });
    }
    if active_rules.is_empty() || !has_nonzero {
        return None;
    }
    for i in 0..n {
        let e = ItsLinExpr::var(n, i);
        let all_lb = active_rules.iter().all(|&(u, r)| {
            rule_premises_with_inv(n, &loc_invs[u], r).is_some_and(|(ed, ee, ei, em)| {
                !matches!(
                    exact_lower_bound(ed, &ee, &ei, &em, &e),
                    BoundResult::Unbounded
                )
            })
        });
        let all_ub = active_rules.iter().all(|&(u, r)| {
            rule_premises_with_inv(n, &loc_invs[u], r).is_some_and(|(ed, ee, ei, em)| {
                !matches!(
                    exact_upper_bound(ed, &ee, &ei, &em, &e),
                    BoundResult::Unbounded
                )
            })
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

/// Per-location Farkas LP synthesizer for small SCCs (handles variable-swapping loops).
fn solve_scc_per_loc_farkas_lp(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    let k = locs.len();
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);

    let mut active: Vec<(usize, usize, &MultiLocRule, Vec<ItsLinIneq>)> = Vec::new();
    for &rule in rules {
        if !rule.div_witnesses.is_empty() {
            return None;
        }
        let u = loc_idx(rule.from_loc)?;
        let v = loc_idx(rule.to_loc)?;
        let mut g = loc_invs[u].ineqs.clone();
        g.extend(rule.guard.ineqs.iter().cloned());
        let mut mods = loc_invs[u].mods.clone();
        mods.extend(rule.all_mods());
        if is_unsat(n, &[], &g, &mods) {
            continue;
        }
        active.push((u, v, rule, g));
    }
    if active.is_empty() {
        return None;
    }

    let stride = n + 1;
    let rank_vars = k * stride;
    let mut lam_offsets = Vec::with_capacity(active.len());
    let mut total_vars = rank_vars;
    for (_, _, _, g) in &active {
        lam_offsets.push(total_vars);
        total_vars += g.len();
    }
    if total_vars > 24 {
        return None;
    }

    let mut rows: Vec<Row128> = Vec::new();
    for (idx, &(u, v, rule, ref g)) in active.iter().enumerate() {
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
                eq[v * stride + i] -= i128::from(rule.update[i].coeffs[col]);
            }
            eq[u * stride + col] += 1;
            let neg_eq: Vec<i128> = eq.iter().map(|&val| -val).collect();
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
            dec[v * stride + i] += i128::from(rule.update[i].constant);
        }
        dec[v * stride + n] += 1;
        dec[u * stride + n] -= 1;
        rows.push(Row128 {
            coeffs: dec,
            rhs: -1,
        });
    }

    for l_idx in 0..k {
        let out_rules: Vec<(&MultiLocRule, &Vec<ItsLinIneq>)> = active
            .iter()
            .filter(|&&(u, _, _, _)| u == l_idx)
            .map(|(_, _, r, g)| (*r, g))
            .collect();
        if out_rules.is_empty() {
            continue;
        }
        for i in 0..n {
            let e = ItsLinExpr::var(n, i);
            let any_lb = out_rules.iter().any(|&(r, g)| {
                let mut ms = loc_invs[l_idx].mods.clone();
                ms.extend(r.all_mods());
                !matches!(
                    exact_lower_bound(n, &[], g, &ms, &e),
                    BoundResult::Unbounded
                )
            });
            let any_ub = out_rules.iter().any(|&(r, g)| {
                let mut ms = loc_invs[l_idx].mods.clone();
                ms.extend(r.all_mods());
                !matches!(
                    exact_upper_bound(n, &[], g, &ms, &e),
                    BoundResult::Unbounded
                )
            });
            if any_lb && !any_ub {
                let mut c = vec![0i128; total_vars];
                c[l_idx * stride + i] = -1;
                rows.push(Row128 { coeffs: c, rhs: 0 });
            } else if any_ub && !any_lb {
                let mut c = vec![0i128; total_vars];
                c[l_idx * stride + i] = 1;
                rows.push(Row128 { coeffs: c, rhs: 0 });
            } else if !any_lb && !any_ub {
                let mut c1 = vec![0i128; total_vars];
                c1[l_idx * stride + i] = 1;
                let mut c2 = vec![0i128; total_vars];
                c2[l_idx * stride + i] = -1;
                rows.push(Row128 { coeffs: c1, rhs: 0 });
                rows.push(Row128 { coeffs: c2, rhs: 0 });
            }
        }
    }

    let sol = find_rational_feasible_point(total_vars, rows)?;
    let mut ranks = Vec::with_capacity(k);
    for l_idx in 0..k {
        let coeffs: Option<Vec<i64>> = (0..n)
            .map(|i| i64::try_from(sol[l_idx * stride + i]).ok())
            .collect();
        let c64 = i64::try_from(sol[l_idx * stride + n]).ok()?;
        ranks.push(ItsLinExpr::new(coeffs?, c64));
    }

    let mut unbounded_edges: Vec<(usize, usize)> = Vec::new();
    let mut lb_min: Option<i128> = None;
    for &(u, v, rule, ref g) in &active {
        let mut ms = loc_invs[u].mods.clone();
        ms.extend(rule.all_mods());
        match exact_lower_bound(n, &[], g, &ms, &ranks[u]) {
            BoundResult::Unsat => {}
            BoundResult::Unbounded => unbounded_edges.push((u, v)),
            BoundResult::Bounded(lb) => lb_min = Some(lb_min.map_or(lb, |cur| cur.min(lb))),
        }
    }
    dag_potential(k, &unbounded_edges)?;
    Some((ranks, lb_min.unwrap_or(0)))
}
