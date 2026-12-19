//! 2-level lexicographic `PerLocRanking` synthesizer with bounded Tier-1 peeling and
//! generic reverse-topological sub-SCC lifting for Tier-2 (Wave 4 Upgrade A).
//!
//! Strictly zero-float (`i64`/`i128` exact arithmetic), `wasm32`-clean.

use crate::solver::{exact_lower_bound, exact_upper_bound, extend_expr, is_unsat, BoundResult};
use crate::{ItsConjunction, ItsLinExpr};

use super::ranking::{
    bellman_ford_offsets, candidate_weights, rule_premises_with_inv, synthesize_scc_ranking_1level,
};
use super::{compute_scc_ranks_on_edges, dag_potential, MultiLocRule};

/// Synthesize 2-level lexicographic ranking `(R1, lb1, R2, lb2)` for a single SCC by peeling
/// strictly-decreasing bounded Tier-1 edges and ranking remaining edges via generic sub-SCC lifting.
pub(super) fn synthesize_scc_lex2_ranking(
    n: usize,
    locs: &[usize],
    rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<(Vec<ItsLinExpr>, i128, Vec<ItsLinExpr>, i128)> {
    let k = locs.len();
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);

    for w1 in candidate_weights(n) {
        let base1 = ItsLinExpr::new(w1.clone(), 0);
        // Evaluate delta and lower bound on every active rule.
        let mut active_info: Vec<(usize, usize, usize, i128, Option<i128>)> = Vec::new();
        let mut ok_w1 = true;
        for (ri, &rule) in rules.iter().enumerate() {
            let u = loc_idx(rule.from_loc)?;
            let v = loc_idx(rule.to_loc)?;
            let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
                rule_premises_with_inv(n, &loc_invs[u], rule)
            else {
                ok_w1 = false;
                break;
            };
            if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
                continue;
            }
            let Some(next_e) = base1.compose_update(&rule.update) else {
                ok_w1 = false;
                break;
            };
            let cur_e = extend_expr(&base1, ext_dim);
            let Some(diff) = next_e.sub(&cur_e) else {
                ok_w1 = false;
                break;
            };
            let delta = match exact_upper_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &diff) {
                BoundResult::Unsat => continue,
                BoundResult::Unbounded => {
                    ok_w1 = false;
                    break;
                }
                BoundResult::Bounded(ub) => ub,
            };
            let lb_opt = match exact_lower_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &cur_e) {
                BoundResult::Unsat => continue,
                BoundResult::Unbounded => None,
                BoundResult::Bounded(lb) => Some(lb),
            };
            active_info.push((ri, u, v, delta, lb_opt));
        }
        if !ok_w1 || active_info.is_empty() {
            continue;
        }

        // Find offsets `c[0..k]` so EVERY active rule is non-increasing (`c[v] - c[u] <= -delta`).
        let offsets = if active_info.iter().all(|&(_, _, _, d, _)| d <= 0) {
            vec![0i128; k]
        } else {
            let bf_edges: Option<Vec<(usize, usize, i128)>> = active_info
                .iter()
                .map(|&(_, u, v, d, _)| Some((u, v, d.checked_neg()?)))
                .collect();
            let Some(edges) = bf_edges else { continue };
            let Some(off) = bellman_ford_offsets(k, &edges) else {
                continue;
            };
            off
        };

        let mut ranks1 = Vec::with_capacity(k);
        let mut off_ok = true;
        for &c in &offsets {
            let Ok(c64) = i64::try_from(c) else {
                off_ok = false;
                break;
            };
            ranks1.push(ItsLinExpr::new(w1.clone(), c64));
        }
        if !off_ok {
            continue;
        }

        // Peel rules that are BOTH strictly Tier-1 decreasing AND bounded below (`R1 >= lb1`)!
        let mut peeled_count = 0usize;
        let mut lb1_min: Option<i128> = None;
        let mut rem_rules: Vec<&MultiLocRule> = Vec::new();
        for &(ri, u, v, delta, lb_opt) in &active_info {
            let eff_delta = delta
                .checked_add(offsets[v])
                .and_then(|x| x.checked_sub(offsets[u]));
            let eff_lb = lb_opt.and_then(|lb| lb.checked_add(offsets[u]));
            if let (Some(ed), Some(elb)) = (eff_delta, eff_lb) {
                if ed <= -1 {
                    peeled_count += 1;
                    lb1_min = Some(lb1_min.map_or(elb, |cur| cur.min(elb)));
                    continue;
                }
            }
            rem_rules.push(rules[ri]);
        }
        if peeled_count == 0 {
            continue;
        }
        let lb1 = lb1_min.unwrap_or(0);

        if let Some((ranks2, lb2)) = synthesize_tier2_over_remaining(n, locs, &rem_rules, loc_invs)
        {
            return Some((ranks1, lb1, ranks2, lb2));
        }
    }
    None
}

/// Rank the remaining edges `rem_rules` (after peeling Tier-1-strict edges) by decomposing
/// into sub-SCCs in reverse topological order (sinks first) and lifting downstream ranks!
fn synthesize_tier2_over_remaining(
    n: usize,
    locs: &[usize],
    rem_rules: &[&MultiLocRule],
    loc_invs: &[ItsConjunction],
) -> Option<(Vec<ItsLinExpr>, i128)> {
    let k = locs.len();
    let loc_idx = |loc: usize| locs.iter().position(|&l| l == loc);

    // Fast path: if all remaining edges are already acyclic, R2 = 0 suffices!
    let rem_edges: Vec<(usize, usize)> = rem_rules
        .iter()
        .filter_map(|r| Some((loc_idx(r.from_loc)?, loc_idx(r.to_loc)?)))
        .collect();
    if dag_potential(k, &rem_edges).is_some() {
        return Some((vec![ItsLinExpr::zero(n); k], 0));
    }

    // Direct 1-level ranking over all remaining edges (single sub-SCC case).
    if let Some(res) = synthesize_scc_ranking_1level(n, locs, rem_rules, loc_invs) {
        return Some(res);
    }

    // Generic sub-SCC composition (sinks first): handles multi-phase nested loops like Conway MULT!
    let sub_scc = compute_scc_ranks_on_edges(k, &rem_edges);
    let max_sub = sub_scc.iter().copied().max().unwrap_or(0);
    let mut r2: Vec<ItsLinExpr> = vec![ItsLinExpr::zero(n); k];

    for sid in 0..=max_sub {
        let sub_idx: Vec<usize> = (0..k).filter(|&u| sub_scc[u] == sid).collect();
        if sub_idx.is_empty() {
            continue;
        }
        let sub_orig_locs: Vec<usize> = sub_idx.iter().map(|&u| locs[u]).collect();
        let sub_invs: Vec<ItsConjunction> = sub_idx.iter().map(|&u| loc_invs[u].clone()).collect();

        let mut sub_intra: Vec<&MultiLocRule> = Vec::new();
        let mut sub_cross: Vec<(usize, usize, &MultiLocRule)> = Vec::new();
        for &rule in rem_rules {
            let u = loc_idx(rule.from_loc)?;
            let v = loc_idx(rule.to_loc)?;
            if sub_scc[u] == sid && sub_scc[v] == sid {
                sub_intra.push(rule);
            } else if sub_scc[u] == sid && sub_scc[v] < sid {
                sub_cross.push((u, v, rule));
            }
        }

        // Pull back downstream ranks along cross-sub-SCC edges to build base expression `base_b`.
        let mut pbs: Vec<ItsLinExpr> = Vec::new();
        for &(_, v, rule) in &sub_cross {
            if !rule.div_witnesses.is_empty() {
                return None;
            }
            let pb = r2[v].compose_update(&rule.update)?;
            if !pbs.contains(&pb) {
                pbs.push(pb);
            }
        }
        let base_b = if pbs.is_empty() {
            ItsLinExpr::zero(n)
        } else if pbs.len() == 1 {
            pbs[0].clone()
        } else {
            let mut acc = ItsLinExpr::zero(n);
            for pb in &pbs {
                let mut cs = Vec::with_capacity(n);
                for (&a, &b) in acc.coeffs.iter().zip(pb.coeffs.iter()) {
                    cs.push(a.checked_add(b)?);
                }
                acc = ItsLinExpr::new(cs, acc.constant.checked_add(pb.constant)?);
            }
            acc
        };

        if sub_intra.is_empty() {
            for &u in &sub_idx {
                r2[u] = base_b.clone();
            }
            continue;
        }

        let (mut local_r, mut local_lb) =
            synthesize_scc_ranking_1level(n, &sub_orig_locs, &sub_intra, &sub_invs)?;
        for &(u, _, rule) in &sub_cross {
            let pos = sub_idx.iter().position(|&x| x == u)?;
            let (ed, ee, ei, em) = rule_premises_with_inv(n, &loc_invs[u], rule)?;
            let cur = extend_expr(&local_r[pos], ed);
            match exact_lower_bound(ed, &ee, &ei, &em, &cur) {
                BoundResult::Unsat => {}
                BoundResult::Unbounded => return None,
                BoundResult::Bounded(lb) => local_lb = local_lb.min(lb),
            }
        }
        let shift = i64::try_from(local_lb.checked_neg()?).ok()?;
        for lr in &mut local_r {
            lr.constant = lr.constant.checked_add(shift)?;
        }

        let base_is_zero = base_b.constant == 0 && base_b.coeffs.iter().all(|&c| c == 0);
        let mut mult = 1i128;
        if !base_is_zero {
            for &rule in &sub_intra {
                let u = loc_idx(rule.from_loc)?;
                let v = loc_idx(rule.to_loc)?;
                let pu = sub_idx.iter().position(|&x| x == u)?;
                let pv = sub_idx.iter().position(|&x| x == v)?;
                let (ed, ee, ei, em) = rule_premises_with_inv(n, &loc_invs[u], rule)?;
                if is_unsat(ed, &ee, &ei, &em) {
                    continue;
                }
                let next_b = base_b.compose_update(&rule.update)?;
                let cur_b = extend_expr(&base_b, ed);
                let diff_b = next_b.sub(&cur_b)?;
                let db = match exact_upper_bound(ed, &ee, &ei, &em, &diff_b) {
                    BoundResult::Unsat => continue,
                    BoundResult::Unbounded => return None,
                    BoundResult::Bounded(ub) => ub,
                };
                let next_l = local_r[pv].compose_update(&rule.update)?;
                let cur_l = extend_expr(&local_r[pu], ed);
                let diff_l = next_l.sub(&cur_l)?;
                let dl = match exact_upper_bound(ed, &ee, &ei, &em, &diff_l) {
                    BoundResult::Unsat => continue,
                    BoundResult::Unbounded => return None,
                    BoundResult::Bounded(ub) => ub,
                };
                if dl <= -1 {
                    let drop = -dl;
                    if db >= 0 {
                        let needed = (db + 1 + drop - 1) / drop;
                        mult = mult.max(needed);
                    }
                } else if db > 0 {
                    return None;
                }
            }
        }
        let m64 = i64::try_from(mult).ok()?;
        for (pos, &u) in sub_idx.iter().enumerate() {
            let mut cs = Vec::with_capacity(n);
            for (&bc, &lc) in base_b.coeffs.iter().zip(local_r[pos].coeffs.iter()) {
                cs.push(bc.checked_add(m64.checked_mul(lc)?)?);
            }
            let cnst = base_b
                .constant
                .checked_add(m64.checked_mul(local_r[pos].constant)?)?;
            r2[u] = ItsLinExpr::new(cs, cnst);
        }
    }

    let mut unbounded: Vec<(usize, usize)> = Vec::new();
    let mut lb_min: Option<i128> = None;
    for &rule in rem_rules {
        let u = loc_idx(rule.from_loc)?;
        let v = loc_idx(rule.to_loc)?;
        let (ed, ee, ei, em) = rule_premises_with_inv(n, &loc_invs[u], rule)?;
        let cur = extend_expr(&r2[u], ed);
        match exact_lower_bound(ed, &ee, &ei, &em, &cur) {
            BoundResult::Unsat => {}
            BoundResult::Unbounded => unbounded.push((u, v)),
            BoundResult::Bounded(lb) => lb_min = Some(lb_min.map_or(lb, |cur_m| cur_m.min(lb))),
        }
    }
    dag_potential(k, &unbounded)?;
    Some((r2, lb_min.unwrap_or(0)))
}
