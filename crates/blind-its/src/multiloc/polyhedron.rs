//! Per-location Karr exact affine hull + Farkas polyhedron invariant synthesis
//! (`PerLocFarkasPolyhedron`), strictly zero-float (`i64`/`i128`).

use std::collections::{HashSet, VecDeque};

use crate::solver::{entails_eq, entails_mod, gcd_i128, gcd_slice, is_unsat, rule_ext_premises};
use crate::solver_search::find_feasible_points;
use crate::{ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard};

use super::octagon::{compute_per_loc_template_bounds, octagonal_forms};
use super::verify::{expr_mod_guard, verify_multiloc_cert};
use super::{MultiLocCert, MultiLocIts, MultiLocSafetyQuery, MultiLocSpec};

const MAX_TEMPLATE_FORMS: usize = 160;

struct ExactBasis {
    dim: usize,
    rows: Vec<(usize, Vec<i128>)>,
}

impl ExactBasis {
    fn new(dim: usize) -> Self {
        Self {
            dim,
            rows: Vec::new(),
        }
    }

    fn insert(&mut self, mut v: Vec<i128>) -> bool {
        if v.len() != self.dim {
            return false;
        }
        for &(pcol, ref brow) in &self.rows {
            let c = v[pcol];
            if c == 0 {
                continue;
            }
            let b = brow[pcol];
            let g = gcd_i128(c, b);
            let mv = b / g;
            let mb = c / g;
            for i in 0..self.dim {
                let (Some(p1), Some(p2)) = (mv.checked_mul(v[i]), mb.checked_mul(brow[i])) else {
                    return false;
                };
                let Some(d) = p1.checked_sub(p2) else {
                    return false;
                };
                v[i] = d;
            }
            let g2 = gcd_slice(&v);
            if g2 > 1 {
                for x in &mut v {
                    *x /= g2;
                }
            }
        }
        let Some(pcol) = v.iter().position(|&x| x != 0) else {
            return false;
        };
        if v[pcol] < 0 {
            for x in &mut v {
                *x = -*x;
            }
        }
        let g = gcd_slice(&v);
        if g > 1 {
            for x in &mut v {
                *x /= g;
            }
        }
        self.rows.push((pcol, v));
        self.rows.sort_by_key(|&(c, _)| c);
        true
    }

    fn nullspace(&self) -> Vec<Vec<i128>> {
        let n = self.dim;
        if self.rows.len() >= n {
            return Vec::new();
        }
        let mut rref = self.rows.clone();
        for idx in (0..rref.len()).rev() {
            let (pcol, prow) = rref[idx].clone();
            for upper in rref.iter_mut().take(idx) {
                let c = upper.1[pcol];
                if c == 0 {
                    continue;
                }
                let p = prow[pcol];
                let g = gcd_i128(c, p);
                let mu = p / g;
                let mp = c / g;
                for j in 0..n {
                    let (Some(a), Some(b)) = (mu.checked_mul(upper.1[j]), mp.checked_mul(prow[j]))
                    else {
                        return Vec::new();
                    };
                    let Some(d) = a.checked_sub(b) else {
                        return Vec::new();
                    };
                    upper.1[j] = d;
                }
                let g2 = gcd_slice(&upper.1);
                if g2 > 1 {
                    for x in &mut upper.1 {
                        *x /= g2;
                    }
                }
            }
        }
        let pivots: HashSet<usize> = rref.iter().map(|&(c, _)| c).collect();
        let mut lcm_p = 1i128;
        for &(pcol, ref prow) in &rref {
            let p = prow[pcol].abs();
            let g = gcd_i128(lcm_p, p);
            let Some(nl) = (lcm_p / g).checked_mul(p) else {
                return Vec::new();
            };
            lcm_p = nl;
        }
        let mut out = Vec::new();
        for free_col in 0..n {
            if pivots.contains(&free_col) {
                continue;
            }
            let mut a = vec![0i128; n];
            a[free_col] = lcm_p;
            for &(pcol, ref prow) in &rref {
                let Some(val) = (-prow[free_col]).checked_mul(lcm_p / prow[pcol]) else {
                    return Vec::new();
                };
                a[pcol] = val;
            }
            let g = gcd_slice(&a);
            if g > 1 {
                for x in &mut a {
                    *x /= g;
                }
            }
            if let Some(&nz) = a.iter().find(|&&x| x != 0) {
                if nz < 0 {
                    for x in &mut a {
                        *x = -*x;
                    }
                }
            }
            out.push(a);
        }
        out
    }
}

fn discover_per_loc_karr_equalities(its: &MultiLocIts) -> Vec<Vec<ItsLinIneq>> {
    let n = its.num_vars;
    let l = its.num_locs;
    let mut per_loc_pts: Vec<Vec<Vec<i128>>> = vec![Vec::new(); l];

    let starts = find_feasible_points(n, &its.init_constraints, 12);
    let mut visited: HashSet<(usize, Vec<i128>)> = HashSet::new();
    let mut queue: VecDeque<(usize, Vec<i128>, usize)> = VecDeque::new();
    for st in starts {
        if visited.insert((its.init_loc, st.clone())) {
            per_loc_pts[its.init_loc].push(st.clone());
            queue.push_back((its.init_loc, st, 0));
        }
    }
    while let Some((loc, st, depth)) = queue.pop_front() {
        if depth >= 24 || visited.len() >= 1024 {
            continue;
        }
        for rule in &its.rules {
            if rule.from_loc != loc || rule.full_guard().holds(&st) != Some(true) {
                continue;
            }
            let Some(next) = rule.apply(&st) else {
                continue;
            };
            if visited.insert((rule.to_loc, next.clone())) {
                if per_loc_pts[rule.to_loc].len() < 48 {
                    per_loc_pts[rule.to_loc].push(next.clone());
                }
                queue.push_back((rule.to_loc, next, depth + 1));
            }
        }
    }

    let mut eqs: Vec<Vec<ItsLinIneq>> = vec![Vec::new(); l];
    for loc in 0..l {
        if per_loc_pts[loc].is_empty() {
            continue;
        }
        let p0 = &per_loc_pts[loc][0];
        let mut basis = ExactBasis::new(n);
        for pt in per_loc_pts[loc].iter().skip(1) {
            let diff: Option<Vec<i128>> = pt
                .iter()
                .zip(p0.iter())
                .map(|(&a, &b)| a.checked_sub(b))
                .collect();
            if let Some(d) = diff {
                basis.insert(d);
            }
        }
        for a in basis.nullspace() {
            let mut rhs = 0i128;
            let mut ok = true;
            for (&ai, &pi) in a.iter().zip(p0.iter()) {
                match ai.checked_mul(pi).and_then(|p| rhs.checked_add(p)) {
                    Some(v) => rhs = v,
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let coeffs: Option<Vec<i64>> = a.into_iter().map(|v| i64::try_from(v).ok()).collect();
            if let (Some(c64), Ok(r64)) = (coeffs, i64::try_from(rhs)) {
                eqs[loc].push(ItsLinIneq::new(c64, r64));
            }
        }
    }

    loop {
        let mut dropped = false;
        for loc in 0..l {
            let mut i = 0;
            while i < eqs[loc].len() {
                let eq = eqs[loc][i].clone();
                let mut ok = if loc == its.init_loc {
                    entails_eq(
                        n,
                        &[],
                        &its.init_constraints.ineqs,
                        &its.init_constraints.mods,
                        &eq,
                    )
                } else {
                    true
                };
                if ok {
                    for rule in &its.rules {
                        if rule.to_loc != loc {
                            continue;
                        }
                        let Some(next_eq) = eq.compose_update(&rule.update) else {
                            ok = false;
                            break;
                        };
                        let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                            n,
                            &eqs[rule.from_loc],
                            &rule.guard.ineqs,
                            &rule.all_mods(),
                            &rule.div_witnesses,
                        ) else {
                            ok = false;
                            break;
                        };
                        if !entails_eq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_eq) {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    eqs[loc].remove(i);
                    dropped = true;
                } else {
                    i += 1;
                }
            }
        }
        if !dropped {
            break;
        }
    }
    eqs
}

fn push_normalized_dir(forms: &mut Vec<Vec<i64>>, coeffs: &[i64]) {
    if forms.len() >= MAX_TEMPLATE_FORMS {
        return;
    }
    let c128: Vec<i128> = coeffs.iter().map(|&v| i128::from(v)).collect();
    let g = gcd_slice(&c128);
    if g == 0 {
        return;
    }
    let norm: Option<Vec<i64>> = c128
        .into_iter()
        .map(|v| i64::try_from(v / g).ok())
        .collect();
    if let Some(v) = norm {
        if !forms.contains(&v) {
            forms.push(v);
        }
    }
}

/// Discover per-location singleton modular congruences `(c^T x) mod m == r` from guards,
/// updates, and small moduli, strengthened by per-location polyhedral bounds and Karr equalities.
pub(crate) fn discover_per_loc_singleton_mods(
    its: &MultiLocIts,
    per_loc_ineqs: &[Vec<ItsLinIneq>],
    karr_eqs: &[Vec<ItsLinIneq>],
    extra_mods: &[ItsModGuard],
) -> Vec<Vec<ItsModGuard>> {
    let n = its.num_vars;
    let l = its.num_locs;
    let mut cands: Vec<(i64, Vec<i64>)> = Vec::new();
    let mut push_cand = |m: i64, coeffs: Vec<i64>| {
        if cands.len() < 48
            && (2..=32).contains(&m)
            && coeffs.len() == n
            && coeffs.iter().any(|&c| c.rem_euclid(m) != 0)
            && !cands.iter().any(|(cm, cc)| *cm == m && *cc == coeffs)
        {
            cands.push((m, coeffs));
        }
    };

    for mg in extra_mods {
        push_cand(mg.modulus, mg.coeffs.clone());
    }
    for mg in &its.init_constraints.mods {
        push_cand(mg.modulus, mg.coeffs.clone());
    }
    for rule in &its.rules {
        for mg in rule.all_mods() {
            push_cand(mg.modulus, mg.coeffs);
        }
    }
    // Extract pure-shift moduli per variable across rules.
    for v in 0..n {
        let mut g = 0i128;
        let mut pure = true;
        for rule in &its.rules {
            if !rule.div_witnesses.is_empty() {
                pure = false;
                break;
            }
            let u = &rule.update[v];
            if !u
                .coeffs
                .iter()
                .enumerate()
                .all(|(j, &c)| if j == v { c == 1 } else { c == 0 })
            {
                pure = false;
                break;
            }
            g = gcd_i128(g, i128::from(u.constant));
        }
        if pure && (2..=32).contains(&g) {
            let mut c = vec![0i64; n];
            c[v] = 1;
            push_cand(g as i64, c);
        }
    }
    if n <= 8 {
        for m in [2i64, 3, 4] {
            for v in 0..n {
                let mut c = vec![0i64; n];
                c[v] = 1;
                push_cand(m, c);
            }
        }
    }

    let mut per_loc_mods: Vec<Vec<ItsModGuard>> = vec![Vec::new(); l];
    for (modulus, coeffs) in cands {
        let expr = ItsLinExpr::new(coeffs.clone(), 0);
        let mut res: Vec<Vec<i64>> = vec![Vec::new(); l];
        for r in 0..modulus {
            let Some(mg) = expr_mod_guard(&expr, modulus, r) else {
                continue;
            };
            let mut init_mods = its.init_constraints.mods.clone();
            init_mods.push(mg);
            if !is_unsat(
                n,
                &karr_eqs[its.init_loc],
                &its.init_constraints.ineqs,
                &init_mods,
            ) {
                res[its.init_loc].push(r);
            }
        }
        loop {
            let mut changed = false;
            for rule in &its.rules {
                let u = rule.from_loc;
                let v = rule.to_loc;
                if res[u].is_empty() {
                    continue;
                }
                let Some(next_expr) = expr.compose_update(&rule.update) else {
                    res[v] = (0..modulus).collect();
                    continue;
                };
                let mut prem_ineqs = per_loc_ineqs[u].clone();
                prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
                let base_mods = rule.all_mods();
                let u_res = res[u].clone();
                for r_in in u_res {
                    let Some(in_mg) = expr_mod_guard(&expr, modulus, r_in) else {
                        continue;
                    };
                    let mut prem_mods = base_mods.clone();
                    prem_mods.push(in_mg);
                    let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                        n,
                        &karr_eqs[u],
                        &prem_ineqs,
                        &prem_mods,
                        &rule.div_witnesses,
                    ) else {
                        continue;
                    };
                    if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
                        continue;
                    }
                    let mut test_mods = ext_mods;
                    for r_out in 0..modulus {
                        if res[v].contains(&r_out) {
                            continue;
                        }
                        let Some(out_mg) = expr_mod_guard(&next_expr, modulus, r_out) else {
                            continue;
                        };
                        test_mods.push(out_mg);
                        let unsat = is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &test_mods);
                        test_mods.pop();
                        if !unsat {
                            res[v].push(r_out);
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for loc in 0..l {
            if res[loc].len() == 1 {
                let mg = ItsModGuard::new(coeffs.clone(), modulus, res[loc][0]);
                if !per_loc_mods[loc].contains(&mg) {
                    per_loc_mods[loc].push(mg);
                }
            }
        }
    }

    // Soundness filter: keep only simultaneously inductive singleton congruences.
    loop {
        let mut dropped = false;
        for loc in 0..l {
            let mut i = 0;
            while i < per_loc_mods[loc].len() {
                let target = per_loc_mods[loc][i].clone();
                let mut ok = if loc == its.init_loc {
                    entails_mod(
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
                        if rule.to_loc != loc {
                            continue;
                        }
                        let Some(next_mg) = target.compose_update(&rule.update) else {
                            ok = false;
                            break;
                        };
                        let mut prem_ineqs = per_loc_ineqs[rule.from_loc].clone();
                        prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
                        let mut prem_mods = per_loc_mods[rule.from_loc].clone();
                        prem_mods.extend(rule.all_mods());
                        let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                            n,
                            &karr_eqs[rule.from_loc],
                            &prem_ineqs,
                            &prem_mods,
                            &rule.div_witnesses,
                        ) else {
                            ok = false;
                            break;
                        };
                        if !entails_mod(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_mg) {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    per_loc_mods[loc].remove(i);
                    dropped = true;
                } else {
                    i += 1;
                }
            }
        }
        if !dropped {
            break;
        }
    }

    per_loc_mods
}

pub(crate) fn discover_per_loc_polyhedron(
    spec: &MultiLocSpec,
    query: &MultiLocSafetyQuery,
) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;

    let karr_eqs = discover_per_loc_karr_equalities(its);
    let query_mods = query.all_mods();

    let mut forms: Vec<Vec<i64>> = Vec::new();
    let push_pair = |forms: &mut Vec<Vec<i64>>, iq: &ItsLinIneq| {
        push_normalized_dir(forms, &iq.coeffs);
        if let Some(neg) = iq.flipped() {
            push_normalized_dir(forms, &neg.coeffs);
        }
    };
    // Priority 1: `bad_guard.ineqs`
    for iq in &query.bad_guard.ineqs {
        push_pair(&mut forms, iq);
    }
    // Priority 2: 1-step `bad_guard` pullbacks
    for iq in &query.bad_guard.ineqs {
        for sign in [1i64, -1] {
            let dir: Option<Vec<i64>> = iq.coeffs.iter().map(|&c| c.checked_mul(sign)).collect();
            if let Some(d) = dir {
                let expr = ItsLinExpr::new(d, 0);
                for rule in &its.rules {
                    if rule.div_witnesses.is_empty() {
                        if let Some(pb) = expr.compose_update(&rule.update) {
                            push_normalized_dir(&mut forms, &pb.coeffs);
                        }
                    }
                }
            }
        }
    }
    // Priority 3: `rule.guard.ineqs`
    for rule in &its.rules {
        for iq in &rule.guard.ineqs {
            push_pair(&mut forms, iq);
        }
    }
    // Priority 4: `init_constraints.ineqs`
    for iq in &its.init_constraints.ineqs {
        push_pair(&mut forms, iq);
    }
    // Priority 5: unit vectors `±e_i`
    for i in 0..n {
        let mut pos = vec![0i64; n];
        pos[i] = 1;
        push_normalized_dir(&mut forms, &pos);
        pos[i] = -1;
        push_normalized_dir(&mut forms, &pos);
    }
    // Priority 6: remaining octagonal forms up to `MAX_TEMPLATE_FORMS`
    if n <= 12 {
        for f in octagonal_forms(n) {
            if forms.len() >= MAX_TEMPLATE_FORMS {
                break;
            }
            push_normalized_dir(&mut forms, &f);
        }
    }

    let mut extra = vec![vec![Vec::new(); forms.len()]; l];
    for iq in &query.bad_guard.ineqs {
        if let Some(neg) = iq.negate_int() {
            if let Some(fi) = forms.iter().position(|f| f == &neg.coeffs) {
                extra[query.bad_loc][fi].push(i128::from(neg.rhs));
            }
        }
    }

    // 2-round coupled PerLocPolyhedron x PerLocModular fixed point:
    // Round 1: initial singleton mods -> strengthen polyhedral bounds.
    let empty_ineqs = vec![Vec::new(); l];
    let mods_r1 = discover_per_loc_singleton_mods(its, &empty_ineqs, &karr_eqs, &query_mods);
    let mut bounds = compute_per_loc_template_bounds(its, &forms, &extra, &karr_eqs, &mods_r1);

    // Round 2: polyhedral bounds -> strengthen singleton mods -> re-tighten polyhedral bounds if mods grew.
    let mut mods = discover_per_loc_singleton_mods(its, &bounds, &karr_eqs, &query_mods);
    if mods != mods_r1 {
        bounds = compute_per_loc_template_bounds(its, &forms, &extra, &karr_eqs, &mods);
        // Re-validate mods against final bounds.
        mods = discover_per_loc_singleton_mods(its, &bounds, &karr_eqs, &query_mods);
    }

    let mut per_loc_inv: Vec<ItsConjunction> = (0..l)
        .map(|loc| {
            let mut ineqs = Vec::new();
            let is_bottom = bounds[loc].len() == 1
                && bounds[loc][0].coeffs.iter().all(|&c| c == 0)
                && bounds[loc][0].rhs < 0;
            if is_bottom {
                ineqs.push(bounds[loc][0].clone());
                ItsConjunction {
                    ineqs,
                    mods: Vec::new(),
                }
            } else {
                for eq in &karr_eqs[loc] {
                    ineqs.push(eq.clone());
                    if let Some(fl) = eq.flipped() {
                        ineqs.push(fl);
                    }
                }
                for iq in &bounds[loc] {
                    if !ineqs.contains(iq) {
                        ineqs.push(iq.clone());
                    }
                }
                ItsConjunction {
                    ineqs,
                    mods: mods[loc].clone(),
                }
            }
        })
        .collect();

    let cert = MultiLocCert::PerLocFarkasPolyhedron {
        per_loc_inv: per_loc_inv.clone(),
    };
    if !verify_multiloc_cert(spec, &cert) {
        return None;
    }

    for loc in 0..l {
        let mut i = 0;
        while i < per_loc_inv[loc].ineqs.len() {
            let removed = per_loc_inv[loc].ineqs.remove(i);
            let test = MultiLocCert::PerLocFarkasPolyhedron {
                per_loc_inv: per_loc_inv.clone(),
            };
            if !verify_multiloc_cert(spec, &test) {
                per_loc_inv[loc].ineqs.insert(i, removed);
                i += 1;
            }
        }
        let mut j = 0;
        while j < per_loc_inv[loc].mods.len() {
            let removed = per_loc_inv[loc].mods.remove(j);
            let test = MultiLocCert::PerLocFarkasPolyhedron {
                per_loc_inv: per_loc_inv.clone(),
            };
            if !verify_multiloc_cert(spec, &test) {
                per_loc_inv[loc].mods.insert(j, removed);
                j += 1;
            }
        }
    }
    Some(MultiLocCert::PerLocFarkasPolyhedron { per_loc_inv })
}
