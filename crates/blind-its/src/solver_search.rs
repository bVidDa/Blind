//! Exact feasible-point search and rational FM back-substitution for [`super::NondetIts`].

use super::solver::{
    exact_lower_bound, exact_upper_bound, gcd_i128, gcd_slice, BoundResult, Row128, MAX_FM_ROWS,
};
use super::{ItsConjunction, ItsLinExpr, ItsLinIneq};

/// Find a concrete integer point satisfying `conj` (if small / readily discoverable).
/// Used for BFS counterexample search and affine-hull base-point discovery.
pub(crate) fn find_feasible_points(
    n: usize,
    conj: &ItsConjunction,
    max_points: usize,
) -> Vec<Vec<i128>> {
    let mut found: Vec<Vec<i128>> = Vec::new();

    // 1. Compute exact per-variable bounds [lb_i, ub_i] via projection!
    let mut lbs = vec![None; n];
    let mut ubs = vec![None; n];
    for i in 0..n {
        let e = ItsLinExpr::var(n, i);
        match exact_lower_bound(n, &[], &conj.ineqs, &conj.mods, &e) {
            BoundResult::Unsat => return Vec::new(),
            BoundResult::Bounded(v) => lbs[i] = Some(v),
            BoundResult::Unbounded => {}
        }
        match exact_upper_bound(n, &[], &conj.ineqs, &conj.mods, &e) {
            BoundResult::Unsat => return Vec::new(),
            BoundResult::Bounded(v) => ubs[i] = Some(v),
            BoundResult::Unbounded => {}
        }
    }

    // 2. Try sequential greedy exact integer coordinate assignment using projection.
    for bias in [0i128, 1, -1, 2, 5, -2] {
        if found.len() >= max_points {
            break;
        }
        let mut pt = vec![0i128; n];
        let mut pinned_eqs: Vec<ItsLinIneq> = Vec::new();
        let mut ok = true;
        for i in 0..n {
            let e = ItsLinExpr::var(n, i);
            let lb = match exact_lower_bound(n, &pinned_eqs, &conj.ineqs, &conj.mods, &e) {
                BoundResult::Unsat => {
                    ok = false;
                    break;
                }
                BoundResult::Bounded(v) => Some(v),
                BoundResult::Unbounded => None,
            };
            let ub = match exact_upper_bound(n, &pinned_eqs, &conj.ineqs, &conj.mods, &e) {
                BoundResult::Unsat => {
                    ok = false;
                    break;
                }
                BoundResult::Bounded(v) => Some(v),
                BoundResult::Unbounded => None,
            };
            let val = match (lb, ub) {
                (Some(l), Some(u)) if l > u => {
                    ok = false;
                    break;
                }
                (Some(l), Some(u)) => (l + bias.rem_euclid((u - l + 1).max(1))).clamp(l, u),
                (Some(l), None) => l + bias.max(0),
                (None, Some(u)) => u - bias.abs(),
                (None, None) => bias,
            };
            let Ok(v64) = i64::try_from(val) else {
                ok = false;
                break;
            };
            pt[i] = val;
            let mut c = vec![0i64; n];
            c[i] = 1;
            pinned_eqs.push(ItsLinIneq::new(c, v64));
        }
        if ok && found.len() < max_points && !found.contains(&pt) && conj.holds(&pt) == Some(true) {
            found.push(pt);
        }
    }

    // 3. Also sample small box around bounds if n <= 4.
    if found.len() < max_points && n <= 4 {
        let mut ranges: Vec<Vec<i128>> = Vec::with_capacity(n);
        for i in 0..n {
            let lo = lbs[i].unwrap_or(-2);
            let hi = ubs[i].map_or(lo + 4, |u| u.min(lo + 4));
            let mut vals = Vec::new();
            let mut v = lo;
            while v <= hi && vals.len() < 5 {
                vals.push(v);
                v += 1;
            }
            if vals.is_empty() {
                return found;
            }
            ranges.push(vals);
        }
        let mut cur = vec![0i128; n];
        fn dfs(
            dim: usize,
            ranges: &[Vec<i128>],
            cur: &mut [i128],
            conj: &ItsConjunction,
            found: &mut Vec<Vec<i128>>,
            max_points: usize,
        ) {
            if found.len() >= max_points {
                return;
            }
            if dim == ranges.len() {
                if conj.holds(cur) == Some(true) && !found.contains(&cur.to_vec()) {
                    found.push(cur.to_vec());
                }
                return;
            }
            for &v in &ranges[dim] {
                cur[dim] = v;
                dfs(dim + 1, ranges, cur, conj, found, max_points);
            }
        }
        dfs(0, &ranges, &mut cur, conj, &mut found, max_points);
    }

    found
}

/// Exact rational normalization (divide by gcd of coeffs AND rhs, no floor rounding).
fn normalize_ineq_rational(mut row: Row128) -> Result<Option<Row128>, ()> {
    let g_c = gcd_slice(&row.coeffs);
    if g_c == 0 {
        return if row.rhs < 0 { Err(()) } else { Ok(None) };
    }
    let g = gcd_i128(g_c, row.rhs);
    if g > 1 {
        for c in &mut row.coeffs {
            *c /= g;
        }
        row.rhs /= g;
    }
    Ok(Some(row))
}

fn dedup_ineqs_rational(rows: Vec<Row128>) -> Result<Vec<Row128>, ()> {
    let mut out: Vec<Row128> = Vec::with_capacity(rows.len());
    for r in rows {
        let Some(nr) = normalize_ineq_rational(r)? else {
            continue;
        };
        if let Some(existing) = out.iter_mut().find(|e| e.coeffs == nr.coeffs) {
            if nr.rhs < existing.rhs {
                existing.rhs = nr.rhs;
            }
        } else {
            out.push(nr);
        }
    }
    Ok(out)
}

/// Find a rational (cleared to exact integer!) feasible point for `rows: M u <= v` via FM back-substitution.
/// Used by the Farkas ranking-function synthesizer.
pub(crate) fn find_rational_feasible_point(n_vars: usize, rows: Vec<Row128>) -> Option<Vec<i128>> {
    let mut levels: Vec<Vec<Row128>> = Vec::with_capacity(n_vars);
    let mut cur = dedup_ineqs_rational(rows).ok()?;
    levels.push(cur.clone());

    for v in (1..n_vars).rev() {
        let mut pos_rows = Vec::new();
        let mut neg_rows = Vec::new();
        let mut zero_rows = Vec::new();
        for r in cur {
            if r.coeffs[v] > 0 {
                pos_rows.push(r);
            } else if r.coeffs[v] < 0 {
                neg_rows.push(r);
            } else {
                zero_rows.push(r);
            }
        }
        if !pos_rows.is_empty() && !neg_rows.is_empty() {
            if zero_rows.len() + pos_rows.len().saturating_mul(neg_rows.len()) > MAX_FM_ROWS * 2 {
                return None;
            }
            for p in &pos_rows {
                for n in &neg_rows {
                    let a = p.coeffs[v];
                    let b = -n.coeffs[v];
                    let g = gcd_i128(a, b);
                    let ma = b / g;
                    let mb = a / g;
                    let mut coeffs = vec![0i128; n_vars];
                    for i in 0..v {
                        coeffs[i] = ma
                            .checked_mul(p.coeffs[i])?
                            .checked_add(mb.checked_mul(n.coeffs[i])?)?;
                    }
                    let rhs = ma.checked_mul(p.rhs)?.checked_add(mb.checked_mul(n.rhs)?)?;
                    zero_rows.push(Row128 { coeffs, rhs });
                }
            }
        }
        cur = dedup_ineqs_rational(zero_rows).ok()?;
        if cur.len() > MAX_FM_ROWS {
            return None;
        }
        levels.push(cur.clone());
    }

    let mut sol: Vec<(i128, i128)> = vec![(0, 1); n_vars];
    for v in 0..n_vars {
        let sys = &levels[n_vars - 1 - v];
        let mut lb: Option<(i128, i128)> = None;
        let mut ub: Option<(i128, i128)> = None;
        for r in sys {
            let c = r.coeffs[v];
            let mut num = r.rhs;
            let mut den = 1i128;
            for i in 0..v {
                if r.coeffs[i] == 0 {
                    continue;
                }
                let (sn, sd) = sol[i];
                let g = gcd_i128(den, sd);
                let new_den = den.checked_div(g)?.checked_mul(sd)?;
                let term = r.coeffs[i].checked_mul(sn)?.checked_mul(den / g)?;
                num = num.checked_mul(sd / g)?.checked_sub(term)?;
                den = new_den;
                let g2 = gcd_i128(num, den);
                num /= g2;
                den /= g2;
            }
            if c == 0 {
                if num < 0 {
                    return None;
                }
                continue;
            }
            if c > 0 {
                let d = den.checked_mul(c)?;
                let g = gcd_i128(num, d);
                let cand = (num / g, d / g);
                if ub.is_none_or(|cur_u| rat_lt(cand, cur_u)) {
                    ub = Some(cand);
                }
            } else {
                let d = den.checked_mul(-c)?;
                let n_neg = num.checked_neg()?;
                let g = gcd_i128(n_neg, d);
                let cand = (n_neg / g, d / g);
                if lb.is_none_or(|cur_l| rat_lt(cur_l, cand)) {
                    lb = Some(cand);
                }
            }
        }
        sol[v] = match (lb, ub) {
            (Some(l), Some(u)) => {
                if rat_lt(u, l) {
                    return None;
                }
                let ceil_l = (l.0 + l.1 - 1).div_euclid(l.1);
                let floor_u = u.0.div_euclid(u.1);
                if ceil_l <= floor_u {
                    let pick = if ceil_l <= 0 && 0 <= floor_u {
                        0
                    } else {
                        ceil_l
                    };
                    (pick, 1)
                } else {
                    let d = l.1.checked_mul(u.1)?.checked_mul(2)?;
                    let n_mid = l.0.checked_mul(u.1)?.checked_add(u.0.checked_mul(l.1)?)?;
                    let g = gcd_i128(n_mid, d);
                    (n_mid / g, d / g)
                }
            }
            (Some(l), None) => {
                let ceil_l = (l.0 + l.1 - 1).div_euclid(l.1);
                (ceil_l.max(0), 1)
            }
            (None, Some(u)) => {
                let floor_u = u.0.div_euclid(u.1);
                (floor_u.min(0), 1)
            }
            (None, None) => (0, 1),
        };
    }

    let mut lcm = 1i128;
    for &(_, d) in &sol {
        let g = gcd_i128(lcm, d);
        lcm = lcm.checked_div(g)?.checked_mul(d)?;
    }
    let mut int_sol = Vec::with_capacity(n_vars);
    for (n_v, d_v) in sol {
        int_sol.push(n_v.checked_mul(lcm / d_v)?);
    }
    Some(int_sol)
}

#[inline]
fn rat_lt(a: (i128, i128), b: (i128, i128)) -> bool {
    a.0.saturating_mul(b.1) < b.0.saturating_mul(a.1)
}
