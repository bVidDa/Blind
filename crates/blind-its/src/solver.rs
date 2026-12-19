//! Zero-float exact Diophantine + Fourier-Motzkin linear/modular solver over `Z^n`.
//!
//! Soundness guarantee:
//! - Every `is_unsat` returning `true` is an exact mathematical proof of unsatisfiability over `Z`.
//! - Any overflow or row-cap hit conservatively returns `false` / `None` (never unsound!).

use super::{ItsDivWitness, ItsLinExpr, ItsLinIneq, ItsModGuard};

pub(crate) const MAX_FM_ROWS: usize = 512;
const MAX_COL_OPS: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Row128 {
    pub coeffs: Vec<i128>,
    pub rhs: i128,
}

#[inline]
pub(crate) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
pub(crate) fn gcd_i128(a: i128, b: i128) -> i128 {
    gcd_u128(a.unsigned_abs(), b.unsigned_abs()) as i128
}

pub(crate) fn gcd_slice(vals: &[i128]) -> i128 {
    let mut g = 0u128;
    for &v in vals {
        if v != 0 {
            g = gcd_u128(g, v.unsigned_abs());
            if g == 1 {
                return 1;
            }
        }
    }
    g as i128
}

/// Normalize inequality `coeffs · x <= rhs` by GCD with exact integer floor tightening.
/// Returns `Ok(None)` for tautology `0 <= rhs (rhs >= 0)`, `Err(())` for `0 <= rhs (rhs < 0)`.
fn normalize_ineq(mut row: Row128) -> Result<Option<Row128>, ()> {
    let g = gcd_slice(&row.coeffs);
    if g == 0 {
        return if row.rhs < 0 { Err(()) } else { Ok(None) };
    }
    if g > 1 {
        for c in &mut row.coeffs {
            *c /= g;
        }
        row.rhs = row.rhs.div_euclid(g);
    }
    Ok(Some(row))
}

/// Deduplicate normalized inequalities by keeping the tightest `rhs` per direction.
/// Also returns `Err(())` immediately if opposite rows `a^T x <= r1` and `-a^T x <= r2`
/// have `r1 + r2 < 0`.
fn dedup_ineqs(rows: Vec<Row128>) -> Result<Vec<Row128>, ()> {
    let mut out: Vec<Row128> = Vec::with_capacity(rows.len());
    for r in rows {
        let Some(nr) = normalize_ineq(r)? else {
            continue;
        };
        if let Some(existing) = out.iter_mut().find(|e| e.coeffs == nr.coeffs) {
            if nr.rhs < existing.rhs {
                existing.rhs = nr.rhs;
            }
        } else {
            // Check direct opposite contradiction.
            for e in &out {
                let is_opp = e
                    .coeffs
                    .iter()
                    .zip(nr.coeffs.iter())
                    .all(|(&a, &b)| a.checked_add(b) == Some(0));
                if is_opp {
                    if let Some(sum) = e.rhs.checked_add(nr.rhs) {
                        if sum < 0 {
                            return Err(());
                        }
                    }
                }
            }
            out.push(nr);
        }
    }
    Ok(out)
}

/// Extract implicit equalities `a^T x == r` from opposite pairs `a^T x <= r` and `-a^T x <= -r`.
fn extract_implicit_equalities(ineqs: &mut Vec<Row128>, eqs: &mut Vec<Row128>) -> Result<(), ()> {
    let mut i = 0;
    while i < ineqs.len() {
        let mut found = None;
        for j in (i + 1)..ineqs.len() {
            let is_opp = ineqs[i]
                .coeffs
                .iter()
                .zip(ineqs[j].coeffs.iter())
                .all(|(&a, &b)| a.checked_add(b) == Some(0));
            if is_opp {
                if let Some(sum) = ineqs[i].rhs.checked_add(ineqs[j].rhs) {
                    if sum < 0 {
                        return Err(());
                    }
                    if sum == 0 {
                        found = Some(j);
                        break;
                    }
                }
            }
        }
        if let Some(j) = found {
            eqs.push(ineqs[i].clone());
            ineqs.remove(j);
            ineqs.remove(i);
        } else {
            i += 1;
        }
    }
    Ok(())
}

/// Outcome of exact unimodular Diophantine elimination of `eqs` over `Z^N`.
pub(crate) enum ElimResult {
    Unsat,
    Overflow,
    Reduced { ineqs: Vec<Row128> },
}

/// Eliminate all equalities in `eqs` using exact unimodular column operations and substitution,
/// updating `ineqs` in place.
/// `protected_var`: optional variable index that must NEVER be eliminated (used for exact bound projection).
pub(crate) fn eliminate_equalities(
    mut eqs: Vec<Row128>,
    mut ineqs: Vec<Row128>,
    protected_var: Option<usize>,
) -> ElimResult {
    while !eqs.is_empty() {
        // Pick an equation with a unit coefficient (excluding protected_var if possible) or smallest min nonzero coeff.
        let best_idx = eqs
            .iter()
            .enumerate()
            .min_by_key(|(_, e)| {
                let min_abs = e
                    .coeffs
                    .iter()
                    .enumerate()
                    .filter(|&(idx, &c)| c != 0 && Some(idx) != protected_var)
                    .map(|(_, &c)| c.unsigned_abs())
                    .min()
                    .unwrap_or(u128::MAX);
                let nnz = e.coeffs.iter().filter(|&&c| c != 0).count();
                (min_abs, nnz)
            })
            .map(|(i, _)| i)
            .unwrap();
        let mut row = eqs.swap_remove(best_idx);

        let g = gcd_slice(&row.coeffs);
        if g == 0 {
            if row.rhs != 0 {
                return ElimResult::Unsat;
            }
            continue;
        }
        if row.rhs % g != 0 {
            return ElimResult::Unsat;
        }
        if g > 1 {
            for c in &mut row.coeffs {
                *c /= g;
            }
            row.rhs /= g;
        }

        // Check if only protected_var is nonzero.
        let non_prot_nz: Vec<usize> = row
            .coeffs
            .iter()
            .enumerate()
            .filter(|&(i, &c)| c != 0 && Some(i) != protected_var)
            .map(|(i, _)| i)
            .collect();
        if non_prot_nz.is_empty() {
            // Only protected_var is left: convert equality to two inequalities on protected_var.
            let neg_coeffs: Option<Vec<i128>> =
                row.coeffs.iter().map(|&c| c.checked_neg()).collect();
            let (Some(nc), Some(nr)) = (neg_coeffs, row.rhs.checked_neg()) else {
                return ElimResult::Overflow;
            };
            ineqs.push(row);
            ineqs.push(Row128 {
                coeffs: nc,
                rhs: nr,
            });
            continue;
        }

        // Unimodular column reduction among non-protected variables until one entry has |c| == 1,
        // or if gcd of non-protected entries > 1, fall back to converting to inequalities.
        let non_prot_gcd = gcd_slice(
            &non_prot_nz
                .iter()
                .map(|&i| row.coeffs[i])
                .collect::<Vec<_>>(),
        );
        if non_prot_gcd > 1 {
            // Can only happen if protected_var is present and shares gcd 1 with non_prot_gcd.
            // Convert equation to pair of inequalities and keep going.
            let neg_coeffs: Option<Vec<i128>> =
                row.coeffs.iter().map(|&c| c.checked_neg()).collect();
            let (Some(nc), Some(nr)) = (neg_coeffs, row.rhs.checked_neg()) else {
                return ElimResult::Overflow;
            };
            ineqs.push(row);
            ineqs.push(Row128 {
                coeffs: nc,
                rhs: nr,
            });
            continue;
        }

        let mut ops = 0usize;
        let pivot = loop {
            if let Some(p) = row
                .coeffs
                .iter()
                .enumerate()
                .find(|&(i, &c)| c.unsigned_abs() == 1 && Some(i) != protected_var)
                .map(|(i, _)| i)
            {
                break p;
            }
            ops += 1;
            if ops > MAX_COL_OPS {
                return ElimResult::Overflow;
            }
            // Find smallest nonzero |row[j]| among non-protected variables.
            let j = row
                .coeffs
                .iter()
                .enumerate()
                .filter(|&(idx, &c)| c != 0 && Some(idx) != protected_var)
                .min_by_key(|(_, &c)| c.unsigned_abs())
                .map(|(idx, _)| idx)
                .unwrap();
            let i = row
                .coeffs
                .iter()
                .enumerate()
                .filter(|&(idx, &c)| c != 0 && idx != j && Some(idx) != protected_var)
                .max_by_key(|(_, &c)| c.unsigned_abs())
                .map(|(idx, _)| idx)
                .unwrap();
            let q = row.coeffs[i] / row.coeffs[j];
            // Unimodular op: z_j = z_j' - q * z_i => c[i] -= q * c[j] across all rows.
            let apply_col = |r: &mut Row128| -> bool {
                let Some(prod) = q.checked_mul(r.coeffs[j]) else {
                    return false;
                };
                let Some(nv) = r.coeffs[i].checked_sub(prod) else {
                    return false;
                };
                r.coeffs[i] = nv;
                true
            };
            if !apply_col(&mut row) {
                return ElimResult::Overflow;
            }
            for e in &mut eqs {
                if !apply_col(e) {
                    return ElimResult::Overflow;
                }
            }
            for iq in &mut ineqs {
                if !apply_col(iq) {
                    return ElimResult::Overflow;
                }
            }
        };

        // Ensure row.coeffs[pivot] == 1.
        if row.coeffs[pivot] == -1 {
            for c in &mut row.coeffs {
                let Some(nc) = c.checked_neg() else {
                    return ElimResult::Overflow;
                };
                *c = nc;
            }
            let Some(nr) = row.rhs.checked_neg() else {
                return ElimResult::Overflow;
            };
            row.rhs = nr;
        }

        // Substitute z_pivot = row.rhs - sum_{k != pivot} row.coeffs[k] * z_k into eqs & ineqs.
        let subst = |target: &mut Row128| -> bool {
            let k = target.coeffs[pivot];
            if k == 0 {
                return true;
            }
            target.coeffs[pivot] = 0;
            for (idx, tc) in target.coeffs.iter_mut().enumerate() {
                if idx == pivot || row.coeffs[idx] == 0 {
                    continue;
                }
                let Some(p) = k.checked_mul(row.coeffs[idx]) else {
                    return false;
                };
                let Some(nv) = tc.checked_sub(p) else {
                    return false;
                };
                *tc = nv;
            }
            let Some(pr) = k.checked_mul(row.rhs) else {
                return false;
            };
            let Some(nr) = target.rhs.checked_sub(pr) else {
                return false;
            };
            target.rhs = nr;
            true
        };
        for e in &mut eqs {
            if !subst(e) {
                return ElimResult::Overflow;
            }
        }
        for iq in &mut ineqs {
            if !subst(iq) {
                return ElimResult::Overflow;
            }
        }
    }

    match dedup_ineqs(ineqs) {
        Err(()) => ElimResult::Unsat,
        Ok(clean) => ElimResult::Reduced { ineqs: clean },
    }
}

/// Fourier-Motzkin elimination with exact integer GCD floor tightening.
/// Eliminates all variables except `keep_var` (if `Some`).
/// Returns `Ok(remaining_ineqs)` or `Err(true)` for proven UNSAT, `Err(false)` for overflow/cap.
fn fm_eliminate(mut ineqs: Vec<Row128>, keep_var: Option<usize>) -> Result<Vec<Row128>, bool> {
    ineqs = match dedup_ineqs(ineqs) {
        Ok(v) => v,
        Err(()) => return Err(true),
    };
    let n_vars = ineqs.first().map_or(0, |r| r.coeffs.len());
    loop {
        // Choose variable to eliminate minimizing pos * neg.
        let mut best: Option<(usize, usize, usize)> = None;
        for v in 0..n_vars {
            if Some(v) == keep_var {
                continue;
            }
            let mut pos = 0usize;
            let mut neg = 0usize;
            for r in &ineqs {
                if r.coeffs[v] > 0 {
                    pos += 1;
                } else if r.coeffs[v] < 0 {
                    neg += 1;
                }
            }
            if pos == 0 && neg == 0 {
                continue;
            }
            let cost = pos.saturating_mul(neg);
            if best.is_none_or(|(_, _, bc)| cost < bc) {
                best = Some((v, pos + neg, cost));
            }
        }
        let Some((v, _, _)) = best else {
            break;
        };

        let mut pos_rows = Vec::new();
        let mut neg_rows = Vec::new();
        let mut zero_rows = Vec::new();
        for r in ineqs {
            if r.coeffs[v] > 0 {
                pos_rows.push(r);
            } else if r.coeffs[v] < 0 {
                neg_rows.push(r);
            } else {
                zero_rows.push(r);
            }
        }
        // If only one sign appears, dropping those rows is exact over Q and sound for UNSAT over Z.
        if !pos_rows.is_empty() && !neg_rows.is_empty() {
            if zero_rows.len() + pos_rows.len().saturating_mul(neg_rows.len()) > MAX_FM_ROWS * 4 {
                return Err(false);
            }
            for p in &pos_rows {
                for n in &neg_rows {
                    let a = p.coeffs[v];
                    let b = -n.coeffs[v];
                    let g = gcd_i128(a, b);
                    let ma = b / g;
                    let mb = a / g;
                    let mut coeffs = Vec::with_capacity(n_vars);
                    for i in 0..n_vars {
                        let Some(pa) = ma.checked_mul(p.coeffs[i]) else {
                            return Err(false);
                        };
                        let Some(nb) = mb.checked_mul(n.coeffs[i]) else {
                            return Err(false);
                        };
                        let Some(sum) = pa.checked_add(nb) else {
                            return Err(false);
                        };
                        coeffs.push(sum);
                    }
                    let Some(pr) = ma.checked_mul(p.rhs) else {
                        return Err(false);
                    };
                    let Some(nr) = mb.checked_mul(n.rhs) else {
                        return Err(false);
                    };
                    let Some(rhs) = pr.checked_add(nr) else {
                        return Err(false);
                    };
                    zero_rows.push(Row128 { coeffs, rhs });
                }
            }
        }
        ineqs = match dedup_ineqs(zero_rows) {
            Ok(v) => v,
            Err(()) => return Err(true),
        };
        if ineqs.len() > MAX_FM_ROWS {
            return Err(false);
        }
    }
    Ok(ineqs)
}

/// Build the extended `(eqs, ineqs)` representation of a conjunction + extra equalities/inequalities.
/// Congruences `c^T x ≡ r (mod m)` are encoded as exact equations `c^T x - m * q = r`.
fn build_system(
    n: usize,
    extra_eqs: &[ItsLinIneq],
    ineqs_in: &[ItsLinIneq],
    mods_in: &[ItsModGuard],
) -> (Vec<Row128>, Vec<Row128>) {
    let m_congs = mods_in.len();
    let total = n + m_congs;
    let mut eqs = Vec::with_capacity(extra_eqs.len() + m_congs);
    for e in extra_eqs {
        let mut c = vec![0i128; total];
        for (i, &v) in e.coeffs.iter().enumerate() {
            c[i] = i128::from(v);
        }
        eqs.push(Row128 {
            coeffs: c,
            rhs: i128::from(e.rhs),
        });
    }
    for (k, mg) in mods_in.iter().enumerate() {
        let mut c = vec![0i128; total];
        for (i, &v) in mg.coeffs.iter().enumerate() {
            c[i] = i128::from(v);
        }
        c[n + k] = -i128::from(mg.modulus);
        eqs.push(Row128 {
            coeffs: c,
            rhs: i128::from(mg.residue),
        });
    }
    let mut ineqs = Vec::with_capacity(ineqs_in.len());
    for iq in ineqs_in {
        let mut c = vec![0i128; total];
        for (i, &v) in iq.coeffs.iter().enumerate() {
            c[i] = i128::from(v);
        }
        ineqs.push(Row128 {
            coeffs: c,
            rhs: i128::from(iq.rhs),
        });
    }
    (eqs, ineqs)
}

/// Exact zero-float check: returns `true` ONLY when the system of equalities, inequalities,
/// and modular congruences is **proven UNSAT over `Z^n`**.
pub(crate) fn is_unsat(
    n: usize,
    extra_eqs: &[ItsLinIneq],
    ineqs_in: &[ItsLinIneq],
    mods_in: &[ItsModGuard],
) -> bool {
    let (mut eqs, mut ineqs) = build_system(n, extra_eqs, ineqs_in, mods_in);
    let Ok(clean_ineqs) = dedup_ineqs(ineqs) else {
        return true;
    };
    ineqs = clean_ineqs;
    if extract_implicit_equalities(&mut ineqs, &mut eqs).is_err() {
        return true;
    }
    match eliminate_equalities(eqs, ineqs, None) {
        ElimResult::Unsat => true,
        ElimResult::Overflow => false,
        ElimResult::Reduced { ineqs: rem } => matches!(fm_eliminate(rem, None), Err(true)),
    }
}

/// Check `premises => target_ineq` (`premises ∧ ¬target_ineq` is UNSAT over `Z^n`).
pub(crate) fn entails_ineq(
    n: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    target: &ItsLinIneq,
) -> bool {
    let Some(neg) = target.negate_int() else {
        return false;
    };
    let mut all_ineqs = prem_ineqs.to_vec();
    all_ineqs.push(neg);
    is_unsat(n, prem_eqs, &all_ineqs, prem_mods)
}

/// Check `premises => target_eq` (`a^T x == rhs`).
pub(crate) fn entails_eq(
    n: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    target: &ItsLinIneq,
) -> bool {
    let Some(flipped) = target.flipped() else {
        return false;
    };
    entails_ineq(n, prem_eqs, prem_ineqs, prem_mods, target)
        && entails_ineq(n, prem_eqs, prem_ineqs, prem_mods, &flipped)
}

/// Check `premises => target_mod` (`(c^T x) mod m == r`).
pub(crate) fn entails_mod(
    n: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    target: &ItsModGuard,
) -> bool {
    if target.modulus < 2 {
        return false;
    }
    let m = target.modulus;
    // Fast algebraic check: if target already appears in prem_mods, trivially entailed.
    if prem_mods
        .iter()
        .any(|pm| pm.modulus == m && pm.residue == target.residue && pm.coeffs == target.coeffs)
    {
        return true;
    }
    // Check if every coefficient is divisible by m and 0 == residue.
    if target.coeffs.iter().all(|&c| c.rem_euclid(m) == 0) {
        return target.residue == 0;
    }
    // For moderate moduli (<= 64), exhaustively refute every r' != target.residue in 0..m.
    if m <= 64 {
        let mut all_mods = prem_mods.to_vec();
        for r_alt in 0..m {
            if r_alt == target.residue {
                continue;
            }
            all_mods.push(ItsModGuard {
                coeffs: target.coeffs.clone(),
                modulus: m,
                residue: r_alt,
            });
            let unsat = is_unsat(n, prem_eqs, prem_ineqs, &all_mods);
            all_mods.pop();
            if !unsat {
                return false;
            }
        }
        return true;
    }
    // For large moduli (> 64): check direct scalar multiple of a single premise congruence mod m.
    for pm in prem_mods {
        if pm.modulus % m != 0 {
            continue;
        }
        // Check if target.coeffs ≡ k * pm.coeffs (mod m) for some k, and k * pm.residue ≡ target.residue (mod m).
        if let Some((idx, &pc)) = pm
            .coeffs
            .iter()
            .enumerate()
            .find(|(_, &c)| gcd_i128(i128::from(c), i128::from(m)) == 1)
        {
            if let Some(inv) = mod_inv(i128::from(pc), i128::from(m)) {
                let k = (i128::from(target.coeffs[idx]) * inv).rem_euclid(i128::from(m));
                let ok_coeffs = target.coeffs.iter().zip(pm.coeffs.iter()).all(|(&tc, &p)| {
                    (i128::from(tc) - k * i128::from(p)).rem_euclid(i128::from(m)) == 0
                });
                if ok_coeffs
                    && (k * i128::from(pm.residue) - i128::from(target.residue))
                        .rem_euclid(i128::from(m))
                        == 0
                {
                    return true;
                }
            }
        }
    }
    false
}

fn mod_inv(a: i128, m: i128) -> Option<i128> {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m, a.rem_euclid(m));
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    Some(t.rem_euclid(m))
}

/// Outcome of exact upper bound maximization `max { expr(x) | premises }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BoundResult {
    Unsat,
    Bounded(i128),
    Unbounded,
}

/// Compute an exact integer upper bound for `expr(x) = a^T x + c` under `premises`.
pub(crate) fn exact_upper_bound(
    n: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    expr: &ItsLinExpr,
) -> BoundResult {
    // Introduce fresh variable `t` at index `n + m_congs` with equation `a^T x - t = -c`.
    let m_congs = prem_mods.len();
    let t_idx = n + m_congs;
    let total = t_idx + 1;

    let mut eqs = Vec::with_capacity(prem_eqs.len() + m_congs + 1);
    for e in prem_eqs {
        let mut c = vec![0i128; total];
        for (i, &v) in e.coeffs.iter().enumerate() {
            c[i] = i128::from(v);
        }
        eqs.push(Row128 {
            coeffs: c,
            rhs: i128::from(e.rhs),
        });
    }
    for (k, mg) in prem_mods.iter().enumerate() {
        let mut c = vec![0i128; total];
        for (i, &v) in mg.coeffs.iter().enumerate() {
            c[i] = i128::from(v);
        }
        c[n + k] = -i128::from(mg.modulus);
        eqs.push(Row128 {
            coeffs: c,
            rhs: i128::from(mg.residue),
        });
    }
    let mut t_eq = vec![0i128; total];
    for (i, &v) in expr.coeffs.iter().enumerate() {
        t_eq[i] = i128::from(v);
    }
    t_eq[t_idx] = -1;
    eqs.push(Row128 {
        coeffs: t_eq,
        rhs: -i128::from(expr.constant),
    });

    let mut ineqs = Vec::with_capacity(prem_ineqs.len());
    for iq in prem_ineqs {
        let mut c = vec![0i128; total];
        for (i, &v) in iq.coeffs.iter().enumerate() {
            c[i] = i128::from(v);
        }
        ineqs.push(Row128 {
            coeffs: c,
            rhs: i128::from(iq.rhs),
        });
    }
    let Ok(clean) = dedup_ineqs(ineqs) else {
        return BoundResult::Unsat;
    };
    ineqs = clean;
    if extract_implicit_equalities(&mut ineqs, &mut eqs).is_err() {
        return BoundResult::Unsat;
    }

    let reduced = match eliminate_equalities(eqs, ineqs, Some(t_idx)) {
        ElimResult::Unsat => return BoundResult::Unsat,
        ElimResult::Overflow => return BoundResult::Unbounded,
        ElimResult::Reduced { ineqs: rem } => rem,
    };
    let rem = match fm_eliminate(reduced, Some(t_idx)) {
        Ok(v) => v,
        Err(true) => return BoundResult::Unsat,
        Err(false) => return BoundResult::Unbounded,
    };

    let mut min_t: Option<i128> = None;
    let mut max_t: Option<i128> = None;
    for r in rem {
        let c = r.coeffs[t_idx];
        if c == 0 {
            if r.rhs < 0 {
                return BoundResult::Unsat;
            }
        } else if c > 0 {
            let ub = r.rhs.div_euclid(c);
            max_t = Some(max_t.map_or(ub, |cur| cur.min(ub)));
        } else {
            // c * t <= rhs => (-c) * t >= -rhs => t >= ceil(-rhs / -c)
            let neg_c = -c;
            let neg_r = -r.rhs;
            let lb = (neg_r + neg_c - 1).div_euclid(neg_c);
            min_t = Some(min_t.map_or(lb, |cur| cur.max(lb)));
        }
    }
    if let (Some(lb), Some(ub)) = (min_t, max_t) {
        if lb > ub {
            return BoundResult::Unsat;
        }
    }
    match max_t {
        Some(ub) => BoundResult::Bounded(ub),
        None => BoundResult::Unbounded,
    }
}

/// Pad a linear expression from `Z^n` to `Z^{ext_dim}` with trailing zeros.
pub(crate) fn extend_expr(e: &ItsLinExpr, ext_dim: usize) -> ItsLinExpr {
    let mut coeffs = e.coeffs.clone();
    coeffs.resize(ext_dim, 0);
    ItsLinExpr::new(coeffs, e.constant)
}

/// Pad a linear inequality from `Z^n` to `Z^{ext_dim}` with trailing zeros.
pub(crate) fn extend_ineq(iq: &ItsLinIneq, ext_dim: usize) -> ItsLinIneq {
    let mut coeffs = iq.coeffs.clone();
    coeffs.resize(ext_dim, 0);
    ItsLinIneq::new(coeffs, iq.rhs)
}

/// Pad a modular guard from `Z^n` to `Z^{ext_dim}` with trailing zeros.
pub(crate) fn extend_mod(mg: &ItsModGuard, ext_dim: usize) -> ItsModGuard {
    let mut coeffs = mg.coeffs.clone();
    coeffs.resize(ext_dim, 0);
    ItsModGuard {
        coeffs,
        modulus: mg.modulus,
        residue: mg.residue,
    }
}

/// Extended rule premises `(ext_dim, eqs, ineqs, mods)` over `Z^{n+k}`.
pub(crate) type ExtPremises = (usize, Vec<ItsLinIneq>, Vec<ItsLinIneq>, Vec<ItsModGuard>);

/// Lift premises `(eqs, ineqs, mods)` over `Z^n` to `Z^{n+k}` by appending the exact
/// linear Diophantine equations `expr_j(x) - d_j * q_j = r_j` for each [`ItsDivWitness`].
pub(crate) fn rule_ext_premises(
    n: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    div_witnesses: &[ItsDivWitness],
) -> Option<ExtPremises> {
    let k = div_witnesses.len();
    let ext_dim = n + k;
    if k == 0 {
        return Some((
            n,
            prem_eqs.to_vec(),
            prem_ineqs.to_vec(),
            prem_mods.to_vec(),
        ));
    }
    let mut eqs: Vec<ItsLinIneq> = prem_eqs.iter().map(|e| extend_ineq(e, ext_dim)).collect();
    for (j, dw) in div_witnesses.iter().enumerate() {
        if dw.divisor < 2
            || dw.remainder < 0
            || dw.remainder >= dw.divisor
            || dw.expr.coeffs.len() != n
        {
            return None;
        }
        // d_j * q_j = expr_j(x) - r_j  <=>  expr_j.coeffs · x - d_j * q_j = r_j - expr_j.constant
        let mut c = dw.expr.coeffs.clone();
        c.resize(ext_dim, 0);
        c[n + j] = dw.divisor.checked_neg()?;
        let rhs = dw.remainder.checked_sub(dw.expr.constant)?;
        eqs.push(ItsLinIneq::new(c, rhs));
    }
    let ineqs: Vec<ItsLinIneq> = prem_ineqs
        .iter()
        .map(|iq| extend_ineq(iq, ext_dim))
        .collect();
    let mods: Vec<ItsModGuard> = prem_mods.iter().map(|mg| extend_mod(mg, ext_dim)).collect();
    Some((ext_dim, eqs, ineqs, mods))
}

/// Compute exact integer lower bound `min { expr(x) | premises }`.
pub(crate) fn exact_lower_bound(
    n: usize,
    prem_eqs: &[ItsLinIneq],
    prem_ineqs: &[ItsLinIneq],
    prem_mods: &[ItsModGuard],
    expr: &ItsLinExpr,
) -> BoundResult {
    let neg_coeffs: Option<Vec<i64>> = expr.coeffs.iter().map(|&c| c.checked_neg()).collect();
    let (Some(nc), Some(nk)) = (neg_coeffs, expr.constant.checked_neg()) else {
        return BoundResult::Unbounded;
    };
    match exact_upper_bound(n, prem_eqs, prem_ineqs, prem_mods, &ItsLinExpr::new(nc, nk)) {
        BoundResult::Unsat => BoundResult::Unsat,
        BoundResult::Unbounded => BoundResult::Unbounded,
        BoundResult::Bounded(ub) => ub
            .checked_neg()
            .map_or(BoundResult::Unbounded, BoundResult::Bounded),
    }
}
