//! Per-location Karr exact affine hull + Farkas polyhedron invariant synthesis
//! (`PerLocFarkasPolyhedron`), strictly zero-float (`i64`/`i128`).

use std::collections::{HashSet, VecDeque};

use crate::solver::{entails_eq, gcd_i128, gcd_slice};
use crate::solver_search::find_feasible_points;
use crate::{ItsConjunction, ItsLinExpr, ItsLinIneq};

use super::octagon::{compute_per_loc_template_bounds, octagonal_forms};
use super::verify::verify_multiloc_cert;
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
                        if !entails_eq(
                            n,
                            &eqs[rule.from_loc],
                            &rule.guard.ineqs,
                            &rule.all_mods(),
                            &next_eq,
                        ) {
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

pub(crate) fn discover_per_loc_polyhedron(
    spec: &MultiLocSpec,
    query: &MultiLocSafetyQuery,
) -> Option<MultiLocCert> {
    let its = &spec.its;
    let n = its.num_vars;
    let l = its.num_locs;

    let karr_eqs = discover_per_loc_karr_equalities(its);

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
                    if let Some(pb) = expr.compose_update(&rule.update) {
                        push_normalized_dir(&mut forms, &pb.coeffs);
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

    let bounds = compute_per_loc_template_bounds(its, &forms, &extra, &karr_eqs);
    let mut per_loc_inv: Vec<ItsConjunction> = (0..l)
        .map(|loc| {
            let mut ineqs = Vec::new();
            if bounds[loc].len() == 1
                && bounds[loc][0].coeffs.iter().all(|&c| c == 0)
                && bounds[loc][0].rhs < 0
            {
                ineqs.push(bounds[loc][0].clone());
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
            }
            ItsConjunction {
                ineqs,
                mods: Vec::new(),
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
    }
    Some(MultiLocCert::PerLocFarkasPolyhedron { per_loc_inv })
}
