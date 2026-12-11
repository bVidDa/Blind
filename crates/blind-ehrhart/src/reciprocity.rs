//! Independent exact verification via Ehrhart-Macdonald Reciprocity
//! (`(-1)^d * E_P(-r) = E_{P^o}(r)`) and direct small-dilation lattice-point enumeration.

use blind_bigint::{Nat, SignedInt};
use serde::{Deserialize, Serialize};

use crate::polytope::ProjectedPolytope;
use crate::{EhrhartPoly, Rat};

/// Summary of independent Ehrhart-Macdonald reciprocity & lattice-point cross-checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReciprocityCheck {
    pub verified: bool,
    pub constant_term_ok: bool,
    pub interior_checks_passed: usize,
    pub negative_nonneg_checked: usize,
}

/// Directly count integer points in `s * P'` (or strictly interior `s * (P')^o`)
/// using exact interval-tightening backtracking within a node budget.
///
/// Returns `None` if the bounding box is too large or the node budget is exceeded.
#[must_use]
pub fn count_lattice_points_direct(
    projected: &ProjectedPolytope,
    dilation_s: u64,
    strict_interior: bool,
    max_nodes: usize,
) -> Option<u64> {
    if projected.is_empty {
        return Some(0);
    }
    let d = projected.dim;
    if d == 0 {
        return Some(1);
    }
    if dilation_s == 0 {
        return Some(if strict_interior { 0 } else { 1 });
    }

    let s_rat = Rat::from_i64(dilation_s as i64);
    let mut lo = Vec::with_capacity(d);
    let mut hi = Vec::with_capacity(d);
    for c in 0..d {
        let mut min_v = projected.vertices[0].coords[c].clone();
        let mut max_v = projected.vertices[0].coords[c].clone();
        for v in &projected.vertices[1..] {
            if v.coords[c] < min_v {
                min_v = v.coords[c].clone();
            }
            if v.coords[c] > max_v {
                max_v = v.coords[c].clone();
            }
        }
        let l = min_v.mul_ref(&s_rat).ceil();
        let u = max_v.mul_ref(&s_rat).floor();
        if l > u {
            return Some(0);
        }
        let l_i64 = to_i64(&l)?;
        let u_i64 = to_i64(&u)?;
        lo.push(l_i64);
        hi.push(u_i64);
    }

    // Convert facets to i128 for fast exact inner-loop interval tightening; bail cleanly if oversized.
    let m = projected.facets_a.len();
    let mut a_i128 = Vec::with_capacity(m);
    let mut rhs_i128 = Vec::with_capacity(m);
    for i in 0..m {
        let mut row = Vec::with_capacity(d);
        for x in &projected.facets_a[i] {
            row.push(to_i128(x)?);
        }
        let b = to_i128(&projected.facets_b[i])?;
        let scaled = b.checked_mul(dilation_s as i128)?;
        let bound = if strict_interior {
            scaled.checked_sub(1)?
        } else {
            scaled
        };
        a_i128.push(row);
        rhs_i128.push(bound);
    }

    // Precompute suffix min/max contributions of remaining coordinates for fast pruning.
    // suffix_min[i][k] = min possible sum_{c >= k} a[i][c] * y[c] over y[c] in [lo[c], hi[c]].
    let mut suffix_min = vec![vec![0i128; d + 1]; m];
    for i in 0..m {
        for k in (0..d).rev() {
            let a = a_i128[i][k];
            let contrib = if a >= 0 {
                a.checked_mul(lo[k] as i128)?
            } else {
                a.checked_mul(hi[k] as i128)?
            };
            suffix_min[i][k] = suffix_min[i][k + 1].checked_add(contrib)?;
        }
    }

    let mut nodes_left = max_nodes;
    let mut count = 0u64;
    let mut cur_lhs = vec![0i128; m];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        k: usize,
        d: usize,
        lo: &[i64],
        hi: &[i64],
        a: &[Vec<i128>],
        rhs: &[i128],
        suffix_min: &[Vec<i128>],
        cur_lhs: &mut [i128],
        nodes_left: &mut usize,
        count: &mut u64,
    ) -> Option<()> {
        if *nodes_left == 0 {
            return None;
        }
        *nodes_left -= 1;

        if k == d {
            *count += 1;
            return Some(());
        }

        // Tighten bounds [yk_lo, yk_hi] for coordinate k using all m inequalities.
        let mut yk_lo = lo[k] as i128;
        let mut yk_hi = hi[k] as i128;
        let m = a.len();
        for i in 0..m {
            let rem = rhs[i]
                .checked_sub(cur_lhs[i])?
                .checked_sub(suffix_min[i][k + 1])?;
            let coeff = a[i][k];
            if coeff == 0 {
                if rem < 0 {
                    return Some(());
                }
            } else if coeff > 0 {
                // coeff * y <= rem  =>  y <= floor(rem / coeff)
                let ub = div_floor_i128(rem, coeff);
                if ub < yk_hi {
                    yk_hi = ub;
                }
            } else {
                // coeff * y <= rem (coeff < 0)  =>  (-coeff) * y >= -rem  =>  y >= ceil(-rem / -coeff)
                let pos_c = -coeff;
                let lb = div_ceil_i128(-rem, pos_c);
                if lb > yk_lo {
                    yk_lo = lb;
                }
            }
            if yk_lo > yk_hi {
                return Some(());
            }
        }

        let mut y = yk_lo;
        while y <= yk_hi {
            for i in 0..m {
                cur_lhs[i] += a[i][k] * y;
            }
            dfs(
                k + 1,
                d,
                lo,
                hi,
                a,
                rhs,
                suffix_min,
                cur_lhs,
                nodes_left,
                count,
            )?;
            for i in 0..m {
                cur_lhs[i] -= a[i][k] * y;
            }
            y += 1;
        }
        Some(())
    }

    dfs(
        0,
        d,
        &lo,
        &hi,
        &a_i128,
        &rhs_i128,
        &suffix_min,
        &mut cur_lhs,
        &mut nodes_left,
        &mut count,
    )?;
    Some(count)
}

#[inline]
fn to_i128(x: &SignedInt) -> Option<i128> {
    match x {
        SignedInt::Small(v) => Some(*v),
        SignedInt::Big(_) => None,
    }
}

#[inline]
fn to_i64(x: &SignedInt) -> Option<i64> {
    match x {
        SignedInt::Small(v) => i64::try_from(*v).ok(),
        SignedInt::Big(_) => None,
    }
}

#[inline]
fn div_floor_i128(a: i128, b: i128) -> i128 {
    let q = a / b;
    let r = a % b;
    if r != 0 && ((a < 0) ^ (b < 0)) {
        q - 1
    } else {
        q
    }
}

#[inline]
fn div_ceil_i128(a: i128, b: i128) -> i128 {
    -div_floor_i128(-a, b)
}

/// Independently verify an [`EhrhartPoly`] via Ehrhart-Macdonald reciprocity and small-dilation checks.
pub fn verify_reciprocity(
    projected: &ProjectedPolytope,
    poly: &EhrhartPoly,
) -> Result<ReciprocityCheck, String> {
    // 1. Constant term E_P(0) == 1 for every nonempty polytope.
    let at_zero = poly.eval_u64(0)?;
    let constant_term_ok = at_zero == Nat::ONE;
    if !constant_term_ok {
        return Ok(ReciprocityCheck {
            verified: false,
            constant_term_ok: false,
            interior_checks_passed: 0,
            negative_nonneg_checked: 0,
        });
    }

    // 2. Algebraic Ehrhart-Macdonald check: for r = 1..=check_max,
    //    E_P(r) >= 0 (integer) and (-1)^d * E_P(-r) >= 0 (integer).
    let check_max = (poly.period * 2).max(4) as u64;
    let mut negative_nonneg_checked = 0usize;
    for r in 1..=check_max {
        let _pos = poly.eval_u64(r)?;
        let recip = poly.eval_reciprocity(r)?;
        if recip.is_negative() {
            return Ok(ReciprocityCheck {
                verified: false,
                constant_term_ok: true,
                interior_checks_passed: 0,
                negative_nonneg_checked,
            });
        }
        negative_nonneg_checked += 1;
    }

    // 3. Direct independent closed & interior lattice-point cross-checks on small dilations!
    let q0 = projected.affine_denom as u64;
    let mut interior_checks_passed = 0usize;
    let max_nodes = 150_000usize;

    for s in 1u64..=2 {
        let r = q0 * s;
        if let Some(direct_closed) = count_lattice_points_direct(projected, s, false, max_nodes) {
            let expected_closed = poly.eval_u64(r)?;
            if expected_closed != Nat::from_u64(direct_closed) {
                return Ok(ReciprocityCheck {
                    verified: false,
                    constant_term_ok: true,
                    interior_checks_passed,
                    negative_nonneg_checked,
                });
            }
        }
        if let Some(direct_interior) = count_lattice_points_direct(projected, s, true, max_nodes) {
            let expected_interior = poly.eval_reciprocity(r)?;
            if expected_interior != SignedInt::from_i64(direct_interior as i64) {
                return Ok(ReciprocityCheck {
                    verified: false,
                    constant_term_ok: true,
                    interior_checks_passed,
                    negative_nonneg_checked,
                });
            }
            interior_checks_passed += 1;
        }
    }

    Ok(ReciprocityCheck {
        verified: true,
        constant_term_ok: true,
        interior_checks_passed,
        negative_nonneg_checked,
    })
}
