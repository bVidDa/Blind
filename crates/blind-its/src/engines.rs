//! Safety invariant discovery engines (`ItsOctagon`, `ItsFarkasPolyhedron`, `ItsModularInvariant`).

use std::collections::HashSet;

use super::solver::{
    entails_eq, entails_ineq, entails_mod, exact_upper_bound, gcd_i128, gcd_slice, is_unsat,
    rule_ext_premises, BoundResult,
};
use super::solver_search::find_feasible_points;
use super::verify::verify_inductive_safety;
use super::{ItsCert, ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard, NondetIts};

// ============================================================================
// Engine 1: Universal Multi-Rule Octagon Invariant (`ItsOctagon`)
// ============================================================================

/// Enumerate all canonical octagonal linear forms `±x_i` and `±x_i ± x_j (i < j)`.
fn octagonal_forms(n: usize) -> Vec<Vec<i64>> {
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

/// Compute a universal inductive octagonal invariant `O` implied by `its.init` and preserved
/// by every rule `T_j`, using exact projection + guard-derived threshold widening.
pub(crate) fn compute_inductive_octagon(
    its: &NondetIts,
    extra_thresholds: &[Vec<i128>],
) -> Vec<ItsLinIneq> {
    let n = its.dim();
    if n > 8 {
        return Vec::new();
    }
    let forms = octagonal_forms(n);
    let nf = forms.len();

    let mut thresholds: Vec<Vec<i128>> = vec![Vec::new(); nf];
    for (fi, form) in forms.iter().enumerate() {
        let mut ts: Vec<i128> = Vec::new();
        if let Some(ext) = extra_thresholds.get(fi) {
            ts.extend(ext.iter().copied());
        }
        let expr = ItsLinExpr::new(form.clone(), 0);
        for rule in &its.rules {
            if let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                n,
                &[],
                &rule.guard.ineqs,
                &rule.guard.mods,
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
            if let BoundResult::Bounded(ub) =
                exact_upper_bound(n, &[], &rule.guard.ineqs, &rule.guard.mods, &expr)
            {
                ts.push(ub);
            }
        }
        ts.extend([0, 1, -1]);
        ts.sort_unstable();
        ts.dedup();
        thresholds[fi] = ts;
    }

    let mut bounds: Vec<Option<i128>> = vec![None; nf];
    for (fi, form) in forms.iter().enumerate() {
        let expr = ItsLinExpr::new(form.clone(), 0);
        match exact_upper_bound(n, &[], &its.init.ineqs, &its.init.mods, &expr) {
            BoundResult::Unsat => {
                return vec![ItsLinIneq::new(vec![0; n], -1)];
            }
            BoundResult::Bounded(ub) => bounds[fi] = Some(ub),
            BoundResult::Unbounded => bounds[fi] = None,
        }
    }

    for iter in 0..16 {
        let cur_ineqs = bounds_to_ineqs(&forms, &bounds);
        let mut next_bounds = bounds.clone();
        for rule in &its.rules {
            let mut prem_ineqs = cur_ineqs.clone();
            prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
            let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
                rule_ext_premises(n, &[], &prem_ineqs, &rule.guard.mods, &rule.div_witnesses)
            else {
                next_bounds.fill(None);
                continue;
            };
            if is_unsat(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods) {
                continue;
            }
            for (fi, form) in forms.iter().enumerate() {
                if next_bounds[fi].is_none() {
                    continue;
                }
                let expr = ItsLinExpr::new(form.clone(), 0);
                let Some(comp) = expr.compose_update(&rule.update) else {
                    next_bounds[fi] = None;
                    continue;
                };
                match exact_upper_bound(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &comp) {
                    BoundResult::Unsat => {}
                    BoundResult::Unbounded => next_bounds[fi] = None,
                    BoundResult::Bounded(ub) => {
                        if let Some(old) = next_bounds[fi] {
                            if ub > old {
                                next_bounds[fi] = Some(ub);
                            }
                        }
                    }
                }
            }
        }
        if next_bounds == bounds {
            break;
        }
        if iter >= 3 {
            for fi in 0..nf {
                if let (Some(old), Some(new_v)) = (bounds[fi], next_bounds[fi]) {
                    if new_v > old {
                        next_bounds[fi] = thresholds[fi].iter().copied().find(|&t| t >= new_v);
                    }
                }
            }
        }
        bounds = next_bounds;
    }

    loop {
        let cur_ineqs = bounds_to_ineqs(&forms, &bounds);
        let mut dropped = false;
        for (fi, form) in forms.iter().enumerate() {
            let Some(ub) = bounds[fi] else { continue };
            let Ok(ub64) = i64::try_from(ub) else {
                bounds[fi] = None;
                dropped = true;
                continue;
            };
            let target = ItsLinIneq::new(form.clone(), ub64);
            let mut ok = entails_ineq(n, &[], &its.init.ineqs, &its.init.mods, &target);
            if ok {
                for rule in &its.rules {
                    let Some(next_t) = target.compose_update(&rule.update) else {
                        ok = false;
                        break;
                    };
                    let mut prem_ineqs = cur_ineqs.clone();
                    prem_ineqs.extend(rule.guard.ineqs.iter().cloned());
                    let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                        n,
                        &[],
                        &prem_ineqs,
                        &rule.guard.mods,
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
                bounds[fi] = None;
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }

    bounds_to_ineqs(&forms, &bounds)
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

pub(crate) fn discover_octagon_safety(
    its: &NondetIts,
    unsafe_disjuncts: &[ItsConjunction],
) -> Option<ItsCert> {
    let n = its.dim();
    let forms = octagonal_forms(n);
    let mut extra = vec![Vec::new(); forms.len()];
    for cube in unsafe_disjuncts {
        for iq in &cube.ineqs {
            if let Some(neg) = iq.negate_int() {
                if let Some(fi) = forms.iter().position(|f| f == &neg.coeffs) {
                    extra[fi].push(i128::from(neg.rhs));
                }
            }
        }
    }
    let ineqs = compute_inductive_octagon(its, &extra);
    if verify_inductive_safety(its, unsafe_disjuncts, &[], &ineqs, &[]).is_ok() {
        let pruned = prune_safety_ineqs(its, unsafe_disjuncts, ineqs);
        return Some(ItsCert::Octagon { ineqs: pruned });
    }
    None
}

fn prune_safety_ineqs(
    its: &NondetIts,
    unsafe_disjuncts: &[ItsConjunction],
    mut ineqs: Vec<ItsLinIneq>,
) -> Vec<ItsLinIneq> {
    let mut i = 0;
    while i < ineqs.len() {
        let removed = ineqs.remove(i);
        if verify_inductive_safety(its, unsafe_disjuncts, &[], &ineqs, &[]).is_err() {
            ineqs.insert(i, removed);
            i += 1;
        }
    }
    ineqs
}

// ============================================================================
// Engine 2: Affine Hull (Karr) + Farkas Polyhedron (`ItsFarkasPolyhedron`)
// ============================================================================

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
                let Some(diff) = p1.checked_sub(p2) else {
                    return false;
                };
                v[i] = diff;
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
        let mut rref: Vec<(usize, Vec<i128>)> = self.rows.clone();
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
        let pivot_cols: HashSet<usize> = rref.iter().map(|&(c, _)| c).collect();
        let mut lcm_p = 1i128;
        for &(pcol, ref prow) in &rref {
            let p = prow[pcol].abs();
            let g = gcd_i128(lcm_p, p);
            let Some(nl) = (lcm_p / g).checked_mul(p) else {
                return Vec::new();
            };
            lcm_p = nl;
        }
        let mut null_vecs = Vec::new();
        for free_col in 0..n {
            if pivot_cols.contains(&free_col) {
                continue;
            }
            let mut vec_a = vec![0i128; n];
            vec_a[free_col] = lcm_p;
            for &(pcol, ref prow) in &rref {
                let p = prow[pcol];
                let Some(val) = (-prow[free_col]).checked_mul(lcm_p / p) else {
                    return Vec::new();
                };
                vec_a[pcol] = val;
            }
            let g = gcd_slice(&vec_a);
            if g > 1 {
                for x in &mut vec_a {
                    *x /= g;
                }
            }
            if let Some(first_nz) = vec_a.iter().find(|&&x| x != 0) {
                if *first_nz < 0 {
                    for x in &mut vec_a {
                        *x = -*x;
                    }
                }
            }
            null_vecs.push(vec_a);
        }
        null_vecs
    }
}

/// Karr's exact affine-hull equality synthesizer (zero-float).
pub(crate) fn discover_affine_equalities(its: &NondetIts) -> Vec<ItsLinIneq> {
    let n = its.dim();
    let pts = find_feasible_points(n, &its.init, 4);
    let Some(p0) = pts.into_iter().next() else {
        return Vec::new();
    };

    let mut init_eq_basis = ExactBasis::new(n);
    for iq in &its.init.ineqs {
        if entails_eq(n, &[], &its.init.ineqs, &its.init.mods, iq) {
            let row: Vec<i128> = iq.coeffs.iter().map(|&c| i128::from(c)).collect();
            init_eq_basis.insert(row);
        }
    }
    for i in 0..n {
        let mut c = vec![0i64; n];
        c[i] = 1;
        if let Ok(rhs64) = i64::try_from(p0[i]) {
            let eq = ItsLinIneq::new(c, rhs64);
            if entails_eq(n, &[], &its.init.ineqs, &its.init.mods, &eq) {
                let mut row = vec![0i128; n];
                row[i] = 1;
                init_eq_basis.insert(row);
            }
        }
    }

    let mut dir_basis = ExactBasis::new(n);
    for v in init_eq_basis.nullspace() {
        dir_basis.insert(v);
    }

    for _ in 0..=n {
        let mut grew = false;
        let cur_dirs: Vec<Vec<i128>> = dir_basis.rows.iter().map(|(_, r)| r.clone()).collect();
        for rule in &its.rules {
            let Some(p1) = rule.apply(&p0) else {
                continue;
            };
            if let Some(d0) = p1
                .iter()
                .zip(p0.iter())
                .map(|(&a, &b)| a.checked_sub(b))
                .collect::<Option<Vec<_>>>()
            {
                if dir_basis.insert(d0) {
                    grew = true;
                }
            }
            for v in &cur_dirs {
                let Some(pv) = p0
                    .iter()
                    .zip(v.iter())
                    .map(|(&a, &b)| a.checked_add(b))
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                let Some(q1) = rule.apply(&pv) else {
                    continue;
                };
                if let Some(dv) = q1
                    .iter()
                    .zip(p1.iter())
                    .map(|(&a, &b)| a.checked_sub(b))
                    .collect::<Option<Vec<_>>>()
                {
                    if dir_basis.insert(dv) {
                        grew = true;
                    }
                }
            }
        }
        if !grew || dir_basis.rows.len() >= n {
            break;
        }
    }

    let mut eqs = Vec::new();
    for a in dir_basis.nullspace() {
        let mut rhs = 0i128;
        let mut ok = true;
        for (&ai, &pi) in a.iter().zip(p0.iter()) {
            let Some(prod) = ai.checked_mul(pi) else {
                ok = false;
                break;
            };
            let Some(sum) = rhs.checked_add(prod) else {
                ok = false;
                break;
            };
            rhs = sum;
        }
        if !ok {
            continue;
        }
        let Ok(rhs64) = i64::try_from(rhs) else {
            continue;
        };
        let Some(coeffs64) = a
            .iter()
            .map(|&v| i64::try_from(v).ok())
            .collect::<Option<Vec<i64>>>()
        else {
            continue;
        };
        let eq = ItsLinIneq::new(coeffs64, rhs64);
        if entails_eq(n, &[], &its.init.ineqs, &its.init.mods, &eq) {
            eqs.push(eq);
        }
    }

    loop {
        let mut dropped = false;
        for i in (0..eqs.len()).rev() {
            let mut ok = true;
            for rule in &its.rules {
                let Some(next_eq) = eqs[i].compose_update(&rule.update) else {
                    ok = false;
                    break;
                };
                let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) = rule_ext_premises(
                    n,
                    &eqs,
                    &rule.guard.ineqs,
                    &rule.guard.mods,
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
            if !ok {
                eqs.remove(i);
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }
    eqs
}

pub(crate) fn discover_farkas_polyhedron(
    its: &NondetIts,
    unsafe_disjuncts: &[ItsConjunction],
) -> Option<ItsCert> {
    let n = its.dim();
    let eqs = discover_affine_equalities(its);

    if !eqs.is_empty() && verify_inductive_safety(its, unsafe_disjuncts, &eqs, &[], &[]).is_ok() {
        return Some(ItsCert::FarkasPolyhedron {
            equalities: eqs,
            ineqs: Vec::new(),
        });
    }

    let mut cand_dirs: Vec<Vec<i64>> = Vec::new();
    let mut add_dir = |c: Vec<i64>| {
        if c.iter().any(|&v| v != 0) && !cand_dirs.contains(&c) {
            cand_dirs.push(c);
        }
    };
    for cube in unsafe_disjuncts {
        for iq in &cube.ineqs {
            if let Some(neg) = iq.negate_int() {
                add_dir(neg.coeffs);
            }
        }
    }
    for iq in &its.init.ineqs {
        add_dir(iq.coeffs.clone());
    }

    let mut poly_ineqs: Vec<ItsLinIneq> = compute_inductive_octagon(its, &[]);
    for dir in cand_dirs {
        let expr = ItsLinExpr::new(dir.clone(), 0);
        let BoundResult::Bounded(ub) =
            exact_upper_bound(n, &eqs, &its.init.ineqs, &its.init.mods, &expr)
        else {
            continue;
        };
        let Ok(ub64) = i64::try_from(ub) else {
            continue;
        };
        let cand = ItsLinIneq::new(dir, ub64);
        let mut test_ineqs = poly_ineqs.clone();
        test_ineqs.push(cand.clone());
        let mut inductive = true;
        for rule in &its.rules {
            let Some(next_c) = cand.compose_update(&rule.update) else {
                inductive = false;
                break;
            };
            let mut prem = test_ineqs.clone();
            prem.extend(rule.guard.ineqs.iter().cloned());
            let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
                rule_ext_premises(n, &eqs, &prem, &rule.guard.mods, &rule.div_witnesses)
            else {
                inductive = false;
                break;
            };
            if !entails_ineq(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_c) {
                inductive = false;
                break;
            }
        }
        if inductive && !poly_ineqs.contains(&cand) {
            poly_ineqs.push(cand);
        }
    }

    if (!eqs.is_empty() || !poly_ineqs.is_empty())
        && verify_inductive_safety(its, unsafe_disjuncts, &eqs, &poly_ineqs, &[]).is_ok()
    {
        let mut i = 0;
        while i < poly_ineqs.len() {
            let removed = poly_ineqs.remove(i);
            if verify_inductive_safety(its, unsafe_disjuncts, &eqs, &poly_ineqs, &[]).is_err() {
                poly_ineqs.insert(i, removed);
                i += 1;
            }
        }
        return Some(ItsCert::FarkasPolyhedron {
            equalities: eqs,
            ineqs: poly_ineqs,
        });
    }
    None
}

// ============================================================================
// Engine 3: Exact Linear Congruence Invariant (`ItsModularInvariant`)
// ============================================================================

pub(crate) fn discover_modular_invariant(
    its: &NondetIts,
    unsafe_disjuncts: &[ItsConjunction],
) -> Option<ItsCert> {
    let n = its.dim();
    let pts = find_feasible_points(n, &its.init, 2);
    let sample = pts.first()?;

    let mut candidates: Vec<(Vec<i64>, i64)> = Vec::new();
    let mut push_cand = |coeffs: Vec<i64>, m: i64| {
        if m >= 2 && coeffs.iter().any(|&c| c != 0) && !candidates.contains(&(coeffs.clone(), m)) {
            candidates.push((coeffs, m));
        }
    };

    let mut moduli: Vec<i64> = Vec::new();
    for cube in unsafe_disjuncts {
        for mg in &cube.mods {
            push_cand(mg.coeffs.clone(), mg.modulus);
            if !moduli.contains(&mg.modulus) {
                moduli.push(mg.modulus);
            }
        }
    }
    for mg in &its.init.mods {
        push_cand(mg.coeffs.clone(), mg.modulus);
        if !moduli.contains(&mg.modulus) {
            moduli.push(mg.modulus);
        }
    }
    for rule in &its.rules {
        for mg in &rule.guard.mods {
            push_cand(mg.coeffs.clone(), mg.modulus);
            if !moduli.contains(&mg.modulus) {
                moduli.push(mg.modulus);
            }
        }
    }
    for v in 0..n {
        let mut g = 0i128;
        let mut is_pure_shift = true;
        for rule in &its.rules {
            if !rule.div_witnesses.is_empty() {
                is_pure_shift = false;
                break;
            }
            let u = &rule.update[v];
            let ok_id = u
                .coeffs
                .iter()
                .enumerate()
                .all(|(j, &c)| if j == v { c == 1 } else { c == 0 });
            if !ok_id {
                is_pure_shift = false;
                break;
            }
            g = gcd_i128(g, i128::from(u.constant));
        }
        if is_pure_shift && (2..=64).contains(&g) {
            let m = g as i64;
            if !moduli.contains(&m) {
                moduli.push(m);
            }
        }
    }
    if moduli.is_empty() {
        moduli.extend([2, 3, 4, 5, 6]);
    }

    for &m in &moduli {
        for i in 0..n {
            let mut c = vec![0i64; n];
            c[i] = 1;
            push_cand(c, m);
        }
        if n <= 6 {
            for i in 0..n {
                for j in (i + 1)..n {
                    let mut s = vec![0i64; n];
                    s[i] = 1;
                    s[j] = 1;
                    push_cand(s, m);
                    let mut d = vec![0i64; n];
                    d[i] = 1;
                    d[j] = -1;
                    push_cand(d, m);
                }
            }
        }
    }

    let mut valid_congs: Vec<ItsModGuard> = Vec::new();
    for (coeffs, m) in candidates {
        let Some(val) = ItsLinExpr::new(coeffs.clone(), 0).eval(sample) else {
            continue;
        };
        let r = val.rem_euclid(i128::from(m)) as i64;
        let cand = ItsModGuard {
            coeffs,
            modulus: m,
            residue: r,
        };
        if !entails_mod(n, &[], &its.init.ineqs, &its.init.mods, &cand) {
            continue;
        }
        let self_ind = its.rules.iter().all(|rule| {
            let Some(next_c) = cand.compose_update(&rule.update) else {
                return false;
            };
            let mut prem_mods = rule.guard.mods.clone();
            prem_mods.push(cand.clone());
            let Some((ext_dim, ext_eqs, ext_ineqs, ext_mods)) =
                rule_ext_premises(n, &[], &rule.guard.ineqs, &prem_mods, &rule.div_witnesses)
            else {
                return false;
            };
            entails_mod(ext_dim, &ext_eqs, &ext_ineqs, &ext_mods, &next_c)
        });
        if self_ind {
            if verify_inductive_safety(its, unsafe_disjuncts, &[], &[], std::slice::from_ref(&cand))
                .is_ok()
            {
                return Some(ItsCert::ModularInvariant {
                    congruences: vec![cand],
                    ineqs: Vec::new(),
                });
            }
            valid_congs.push(cand);
        }
    }

    if !valid_congs.is_empty() {
        if verify_inductive_safety(its, unsafe_disjuncts, &[], &[], &valid_congs).is_ok() {
            let mut i = 0;
            while i < valid_congs.len() {
                let rem = valid_congs.remove(i);
                if verify_inductive_safety(its, unsafe_disjuncts, &[], &[], &valid_congs).is_err() {
                    valid_congs.insert(i, rem);
                    i += 1;
                }
            }
            return Some(ItsCert::ModularInvariant {
                congruences: valid_congs,
                ineqs: Vec::new(),
            });
        }
        let oct = compute_inductive_octagon(its, &[]);
        if verify_inductive_safety(its, unsafe_disjuncts, &[], &oct, &valid_congs).is_ok() {
            return Some(ItsCert::ModularInvariant {
                congruences: valid_congs,
                ineqs: oct,
            });
        }
    }
    None
}
