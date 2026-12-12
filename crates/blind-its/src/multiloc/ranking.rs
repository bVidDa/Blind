//! Multi-location termination synthesis (`FinitePathTermination` + `PerLocRanking`).
//!
//! Strictly zero-float (`i64`/`i128` exact arithmetic):
//! 1. Structural DAG detection (`FinitePathTermination`).
//! 2. Bounded symbolic path refutation (`FinitePathTermination`, `max_steps <= 2`).
//! 3. Per-SCC per-location linear ranking synthesis (`PerLocRanking`):
//!    - Uniform / scaled weight + exact integer Bellman-Ford per-location constant offsets
//!      (handles multi-phase cycles where some edges increase a variable while cycles decrease it).
//!    - Constant-delta & Farkas LP synthesis over `find_rational_feasible_point` (handles
//!      multi-variable weighted rankings and variable-swapping multi-location loops).

use crate::solver::{exact_lower_bound, exact_upper_bound, is_unsat, BoundResult, Row128};
use crate::solver_search::find_rational_feasible_point;
use crate::ItsLinExpr;

use super::verify::verify_multiloc_cert;
use super::{
    compute_scc_ranks, dag_potential, reachable_dag_depths, MultiLocCert, MultiLocRule,
    MultiLocSpec,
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

    // 3. Per-SCC Per-Location Linear Ranking Synthesis (`PerLocRanking`).
    let cert = synthesize_per_loc_ranking(spec)?;
    if verify_multiloc_cert(spec, &cert) {
        return Some(cert);
    }
    None
}

fn synthesize_per_loc_ranking(spec: &MultiLocSpec) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;
    let reachable = its.reachable_locs();
    let scc_rank = compute_scc_ranks(its);

    let max_scc = scc_rank.iter().copied().max().unwrap_or(0);
    let mut per_loc_rank: Vec<ItsLinExpr> = (0..l).map(|_| ItsLinExpr::zero(n)).collect();
    let mut global_lb: Option<i128> = None;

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

        let (scc_ranks, scc_lb) = synthesize_scc_ranking(n, &locs, &intra_rules)?;
        for (&loc, rank) in locs.iter().zip(scc_ranks) {
            per_loc_rank[loc] = rank;
        }
        global_lb = Some(global_lb.map_or(scc_lb, |cur| cur.min(scc_lb)));
    }

    let lb64 = i64::try_from(global_lb.unwrap_or(0)).ok()?;
    Some(MultiLocCert::PerLocRanking {
        per_loc_rank,
        lower_bound: lb64,
    })
}

/// Synthesize `(ranks_for_locs, lower_bound)` for a single non-trivial SCC.
fn synthesize_scc_ranking(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    // Tier 1: Candidate single-vector weights `w` with exact Bellman-Ford per-loc offsets `c_loc`.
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
    if let Some(w) = solve_scc_uniform_farkas_lp(n, rules) {
        candidates.push(w);
    }
    if n <= 3 {
        let mut cur = vec![0i64; n];
        collect_small_weights(0, n, 3, &mut cur, &mut candidates);
    }

    for w in &candidates {
        if let Some(res) = try_weight_with_offsets(n, locs, rules, w) {
            return Some(res);
        }
    }

    // Tier 2: General per-location Farkas LP (allows distinct `w_loc` per location, e.g. var swaps).
    solve_scc_per_loc_farkas_lp(n, locs, rules)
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
    w: &[i64],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    if w.iter().all(|&c| c == 0) {
        return None;
    }
    let k = locs.len();
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);

    // Compute exact worst-case delta and lower bound on every active intra-SCC rule.
    let base_expr = ItsLinExpr::new(w.to_vec(), 0);
    let mut active_edges: Vec<(usize, usize, i128, Option<i128>)> = Vec::new();
    let mut unbounded_edges: Vec<(usize, usize)> = Vec::new();

    for rule in rules {
        let u = loc_idx(rule.from_loc)?;
        let v = loc_idx(rule.to_loc)?;
        let prem_mods = rule.all_mods();
        if is_unsat(n, &[], &rule.guard.ineqs, &prem_mods) {
            continue;
        }
        let next_e = base_expr.compose_update(&rule.update)?;
        let diff = next_e.sub(&base_expr)?;
        let delta = match exact_upper_bound(n, &[], &rule.guard.ineqs, &prem_mods, &diff) {
            BoundResult::Unsat => continue,
            BoundResult::Unbounded => return None,
            BoundResult::Bounded(ub) => ub,
        };
        let lb_opt = match exact_lower_bound(n, &[], &rule.guard.ineqs, &prem_mods, &base_expr) {
            BoundResult::Unsat => continue,
            BoundResult::Unbounded => {
                unbounded_edges.push((u, v));
                None
            }
            BoundResult::Bounded(lb) => Some(lb),
        };
        active_edges.push((u, v, delta, lb_opt));
    }

    // Check that unbounded edges are acyclic (required for lower-bound soundness).
    dag_potential(k, &unbounded_edges)?;

    // Attempt A: Zero offsets (`c_loc = 0`): works whenever all deltas <= 0 and zero-delta edges are acyclic.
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

    // Attempt B: Exact Bellman-Ford offsets `c_v - c_u <= -scale * delta - 1` (all strict!).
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
/// Returns `None` iff a negative cycle exists.
fn bellman_ford_offsets(k: usize, edges: &[(usize, usize, i128)]) -> Option<Vec<i128>> {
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
    // Shift so dist[0] == 0 for cleaner constants.
    let base = dist.first().copied().unwrap_or(0);
    for d in &mut dist {
        *d = d.checked_sub(base)?;
    }
    Some(dist)
}

/// Constant-delta uniform weight LP for an SCC (finds e.g. `3x + 2y` for TermCOMP loops).
fn solve_scc_uniform_farkas_lp(n: usize, rules: &[&MultiLocRule]) -> Option<Vec<i64>> {
    let mut rows: Vec<Row128> = Vec::new();
    let mut active_rules: Vec<&MultiLocRule> = Vec::new();
    for &rule in rules {
        let prem_mods = rule.all_mods();
        if is_unsat(n, &[], &rule.guard.ineqs, &prem_mods) {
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
        active_rules.push(rule);
        let coeffs: Vec<i128> = rule.update.iter().map(|u| i128::from(u.constant)).collect();
        rows.push(Row128 { coeffs, rhs: -1 });
    }
    if active_rules.is_empty() {
        return None;
    }
    for i in 0..n {
        let e = ItsLinExpr::var(n, i);
        let all_lb = active_rules.iter().all(|r| {
            !matches!(
                exact_lower_bound(n, &[], &r.guard.ineqs, &r.all_mods(), &e),
                BoundResult::Unbounded
            )
        });
        let all_ub = active_rules.iter().all(|r| {
            !matches!(
                exact_upper_bound(n, &[], &r.guard.ineqs, &r.all_mods(), &e),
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

/// Per-location Farkas LP synthesizer for small SCCs (handles variable-swapping loops
/// like `L0 (tracks x) <-> L1 (tracks y)` with distinct `w_loc` per location).
fn solve_scc_per_loc_farkas_lp(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    let k = locs.len();
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);

    // Filter active rules.
    let mut active: Vec<(usize, usize, &MultiLocRule)> = Vec::new();
    for &rule in rules {
        let u = loc_idx(rule.from_loc)?;
        let v = loc_idx(rule.to_loc)?;
        if is_unsat(n, &[], &rule.guard.ineqs, &rule.all_mods()) {
            continue;
        }
        active.push((u, v, rule));
    }
    if active.is_empty() {
        return None;
    }

    // Variables: for each loc l in 0..k, (w_{l,0}..w_{l,n-1}, c_l), followed by Farkas lambdas per rule.
    let stride = n + 1;
    let rank_vars = k * stride;
    let mut lam_offsets = Vec::with_capacity(active.len());
    let mut total_vars = rank_vars;
    for &(_, _, rule) in &active {
        lam_offsets.push(total_vars);
        total_vars += rule.guard.ineqs.len();
    }
    if total_vars > 24 {
        return None;
    }

    let mut rows: Vec<Row128> = Vec::new();
    for (idx, &(u, v, rule)) in active.iter().enumerate() {
        let off = lam_offsets[idx];
        let g = &rule.guard.ineqs;
        let m = g.len();
        // lambda >= 0 <=> -lambda <= 0.
        for r in 0..m {
            let mut c = vec![0i128; total_vars];
            c[off + r] = -1;
            rows.push(Row128 { coeffs: c, rhs: 0 });
        }
        // Farkas equality for each variable col:
        // sum_r lambda_r * g[r].coeffs[col] == sum_i w_{v,i} * A_{i,col} - w_{u,col}.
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
        // Strict decrease rhs:
        // sum_r lambda_r * g[r].rhs + sum_i w_{v,i} * b_i + c_v - c_u <= -1.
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

    // Sign constraints per location based on variable bounds in outgoing guards of that location.
    for l_idx in 0..k {
        let out_rules: Vec<&MultiLocRule> = active
            .iter()
            .filter(|&&(u, _, _)| u == l_idx)
            .map(|&(_, _, r)| r)
            .collect();
        if out_rules.is_empty() {
            continue;
        }
        for i in 0..n {
            let e = ItsLinExpr::var(n, i);
            let any_lb = out_rules.iter().any(|r| {
                !matches!(
                    exact_lower_bound(n, &[], &r.guard.ineqs, &r.all_mods(), &e),
                    BoundResult::Unbounded
                )
            });
            let any_ub = out_rules.iter().any(|r| {
                !matches!(
                    exact_upper_bound(n, &[], &r.guard.ineqs, &r.all_mods(), &e),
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

    // Compute lower bound over all bounded outgoing edges and verify unbounded edges are acyclic.
    let mut unbounded_edges: Vec<(usize, usize)> = Vec::new();
    let mut lb_min: Option<i128> = None;
    for &(u, v, rule) in &active {
        match exact_lower_bound(n, &[], &rule.guard.ineqs, &rule.all_mods(), &ranks[u]) {
            BoundResult::Unsat => {}
            BoundResult::Unbounded => unbounded_edges.push((u, v)),
            BoundResult::Bounded(lb) => lb_min = Some(lb_min.map_or(lb, |cur| cur.min(lb))),
        }
    }
    dag_potential(k, &unbounded_edges)?;
    Some((ranks, lb_min.unwrap_or(0)))
}
