//! Exact equality (`EQ`) elimination via RREF over `BigRat`.
//!
//! Given `d` positive variables `x_0, ..., x_{d-1} > 0`, homogeneous equalities `E x = 0`,
//! strict inequalities `H x > 0`, and a query form `delta`:
//! computes an exact integer basis `B ∈ Z^{d × k}` (`k = d - rank(E)`) such that
//! `x = B y` with free variables `y_0, ..., y_{k-1} > 0` preserves positivity of every free
//! coordinate and turns every pivot coordinate's `x_p > 0` into a homogeneous inequality
//! `B_p · y > 0`.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::arith::{gcd_u128, normalize_big_vec, BigRat};
use smallvec::SmallVec;

#[derive(Debug)]
pub enum EqReduction {
    /// Equalities alone (or projected strict inequalities) contradict `x > 0`.
    Infeasible,
    /// Reduced problem over `k` strictly positive free variables `y_0, ..., y_{k-1} > 0`.
    ReducedI128 {
        dim: usize,
        strict_gt: Vec<Vec<i128>>,
        delta: Vec<i128>,
    },
    /// Same, when intermediate integer projections exceed `i128`.
    ReducedBig {
        dim: usize,
        strict_gt: Vec<Vec<BigInt>>,
        delta: Vec<BigInt>,
    },
}

/// Result of zero-heap single-equality elimination in `i128`.
pub struct SingleEqReduced {
    pub dim: usize,
    pub strict_gt: SmallVec<[SmallVec<[i128; 8]>; 24]>,
    pub delta: SmallVec<[i128; 8]>,
}

/// Zero-heap fast path for eliminating a SINGLE homogeneous equality `eq · x == 0`
/// in `i128` without touching `BigRat`/`BigInt`.
/// Returns `None` only on `i128` overflow (caller falls back to general `reduce_equalities`).
pub fn try_reduce_single_eq_i128(
    dim: usize,
    eq_row: &[i128],
    strict_gt: &[SmallVec<[i128; 8]>],
    delta: &[i128],
) -> Option<Option<SingleEqReduced>> {
    // Pick first non-zero coordinate as pivot p, orienting so a_p > 0.
    let (p, &raw_ap) = eq_row.iter().enumerate().find(|(_, &v)| v != 0)?;
    let flip = raw_ap < 0;
    let ap = if flip { raw_ap.checked_neg()? } else { raw_ap };
    let k = dim - 1;
    if k == 0 {
        return Some(None); // Infeasible
    }

    // Pivot expression: a_p * x_p = sum_{j != p} b_j * y_j where b_j = -a_j (after orientation).
    let mut b_piv: SmallVec<[i128; 8]> = SmallVec::with_capacity(k);
    let mut piv_has_pos = false;
    let mut piv_has_neg = false;
    for (i, &raw_v) in eq_row.iter().enumerate() {
        if i == p {
            continue;
        }
        let oriented = if flip { raw_v.checked_neg()? } else { raw_v };
        let bj = oriented.checked_neg()?;
        if bj > 0 {
            piv_has_pos = true;
        } else if bj < 0 {
            piv_has_neg = true;
        }
        b_piv.push(bj);
    }
    if !piv_has_pos {
        // x_p = (sum b_j y_j) / a_p <= 0 over y > 0 => infeasible!
        return Some(None);
    }

    let mut out_gt: SmallVec<[SmallVec<[i128; 8]>; 24]> =
        SmallVec::with_capacity(strict_gt.len() + 1);
    if piv_has_neg {
        // Reduce b_piv by gcd and add x_p > 0 constraint.
        let mut g = 0u128;
        for &v in &b_piv {
            if v != 0 {
                g = gcd_u128(g, v.unsigned_abs());
            }
        }
        if g > 1 {
            let gi = g as i128;
            for v in &mut b_piv {
                *v /= gi;
            }
        }
        out_gt.push(b_piv.clone());
    }

    // Reconstruct unnormalized b_piv for linear substitution: a_p * h(x) = sum_{j != p} (a_p*h_j + h_p*b_j) * y_j
    let mut b_raw: SmallVec<[i128; 8]> = SmallVec::with_capacity(k);
    for (i, &raw_v) in eq_row.iter().enumerate() {
        if i == p {
            continue;
        }
        let oriented = if flip { raw_v.checked_neg()? } else { raw_v };
        b_raw.push(oriented.checked_neg()?);
    }

    let project_form = |h: &[i128]| -> Option<SmallVec<[i128; 8]>> {
        let hp = h[p];
        let mut proj: SmallVec<[i128; 8]> = SmallVec::with_capacity(k);
        let mut j = 0usize;
        let mut g = 0u128;
        for (i, &hi) in h.iter().enumerate() {
            if i == p {
                continue;
            }
            let t1 = ap.checked_mul(hi)?;
            let t2 = hp.checked_mul(b_raw[j])?;
            let val = t1.checked_add(t2)?;
            if val != 0 {
                g = gcd_u128(g, val.unsigned_abs());
            }
            proj.push(val);
            j += 1;
        }
        if g > 1 {
            let gi = g as i128;
            for v in &mut proj {
                *v /= gi;
            }
        }
        Some(proj)
    };

    for h in strict_gt {
        let proj = project_form(h)?;
        let mut has_pos = false;
        let mut has_neg = false;
        for &v in &proj {
            if v > 0 {
                has_pos = true;
            } else if v < 0 {
                has_neg = true;
            }
        }
        if !has_pos {
            return Some(None); // Infeasible
        }
        if has_neg {
            out_gt.push(proj);
        }
    }

    let red_delta = project_form(delta)?;
    Some(Some(SingleEqReduced {
        dim: k,
        strict_gt: out_gt,
        delta: red_delta,
    }))
}

/// Eliminate homogeneous equalities `eq_rows` from a positive-orthant system of dimension `dim`.
pub fn reduce_equalities(
    dim: usize,
    eq_rows: &[Vec<i128>],
    strict_gt: &[Vec<i128>],
    delta: &[i128],
) -> EqReduction {
    debug_assert!(!eq_rows.is_empty());

    // Exact RREF over BigRat.
    let mut mat: Vec<Vec<BigRat>> = eq_rows
        .iter()
        .map(|row| row.iter().map(|&v| BigRat::from_i128(v)).collect())
        .collect();
    let m = mat.len();
    let mut pivot_row = 0usize;
    let mut pivots: Vec<usize> = Vec::new();
    let mut is_pivot = vec![false; dim];

    for col in 0..dim {
        if pivot_row == m {
            break;
        }
        let Some(sel) = (pivot_row..m).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(pivot_row, sel);
        let div = mat[pivot_row][col].clone();
        for cell in &mut mat[pivot_row][col..dim] {
            *cell = cell.div(&div);
        }
        for r in 0..m {
            if r == pivot_row || mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].clone();
            for c in col..dim {
                let sub = factor.mul(&mat[pivot_row][c]);
                mat[r][c] = mat[r][c].sub(&sub);
            }
        }
        pivots.push(col);
        is_pivot[col] = true;
        pivot_row += 1;
    }

    let rank = pivots.len();
    let free_cols: Vec<usize> = (0..dim).filter(|&c| !is_pivot[c]).collect();
    let k = free_cols.len();
    if k == 0 {
        // Only x = 0 satisfies E x = 0, contradicting x > 0.
        return EqReduction::Infeasible;
    }

    // Compute global positive LCM of denominators across all pivot rows on free columns.
    let mut global_den = BigInt::from(1u8);
    for row in mat.iter().take(rank) {
        for &fc in &free_cols {
            let d = &row[fc].den;
            if *d > BigInt::from(1u8) {
                global_den = global_den.lcm(d);
            }
        }
    }

    // Build integer basis B (dim x k):
    // For free variable j (column fc = free_cols[j]): x_{fc} = global_den * y_j.
    // For pivot row r (column pc = pivots[r]): x_{pc} = sum_j (-mat[r][fc] * global_den) * y_j.
    let mut basis: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); k]; dim];
    for (j, &fc) in free_cols.iter().enumerate() {
        basis[fc][j] = global_den.clone();
    }
    for (r, &pc) in pivots.iter().enumerate() {
        for (j, &fc) in free_cols.iter().enumerate() {
            let entry = &mat[r][fc];
            if !entry.is_zero() {
                let scale = &global_den / &entry.den;
                basis[pc][j] = -(&entry.num * scale);
            }
        }
    }

    let mut reduced_gt: Vec<Vec<BigInt>> = Vec::with_capacity(rank + strict_gt.len());

    // Helper: classify a linear form over y > 0; returns Err(()) if infeasible, Ok(true) if needed.
    let mut push_strict = |mut form: Vec<BigInt>| -> Result<(), ()> {
        let mut has_pos = false;
        let mut has_neg = false;
        for v in &form {
            if v.is_positive() {
                has_pos = true;
            } else if v.is_negative() {
                has_neg = true;
            }
        }
        if !has_pos {
            // All <= 0 over y > 0 => impossible for form · y > 0.
            return Err(());
        }
        if !has_neg {
            // Strictly positive on all y > 0 => redundant.
            return Ok(());
        }
        normalize_big_vec(&mut form);
        reduced_gt.push(form);
        Ok(())
    };

    // 1) Positivity constraints for each pivot coordinate x_p > 0.
    for &pc in &pivots {
        if push_strict(basis[pc].clone()).is_err() {
            return EqReduction::Infeasible;
        }
    }

    // 2) Project every strict inequality h · x > 0 into (B^T h) · y > 0.
    for h in strict_gt {
        let mut proj = vec![BigInt::zero(); k];
        for (i, &coeff) in h.iter().enumerate() {
            if coeff != 0 {
                let c = BigInt::from(coeff);
                for j in 0..k {
                    if !basis[i][j].is_zero() {
                        proj[j] += &c * &basis[i][j];
                    }
                }
            }
        }
        if push_strict(proj).is_err() {
            return EqReduction::Infeasible;
        }
    }

    // 3) Project query delta into B^T delta.
    let mut red_delta = vec![BigInt::zero(); k];
    for (i, &coeff) in delta.iter().enumerate() {
        if coeff != 0 {
            let c = BigInt::from(coeff);
            for j in 0..k {
                if !basis[i][j].is_zero() {
                    red_delta[j] += &c * &basis[i][j];
                }
            }
        }
    }
    normalize_big_vec(&mut red_delta);

    // Attempt exact conversion back to i128 fast lane.
    let try_vec_i128 = |v: &[BigInt]| -> Option<Vec<i128>> {
        let mut out = Vec::with_capacity(v.len());
        for x in v {
            let val = x.to_i128()?;
            if val == i128::MIN {
                return None;
            }
            out.push(val);
        }
        Some(out)
    };

    if let Some(d_i128) = try_vec_i128(&red_delta) {
        let mut gt_i128 = Vec::with_capacity(reduced_gt.len());
        let mut all_fit = true;
        for row in &reduced_gt {
            if let Some(r) = try_vec_i128(row) {
                gt_i128.push(r);
            } else {
                all_fit = false;
                break;
            }
        }
        if all_fit {
            return EqReduction::ReducedI128 {
                dim: k,
                strict_gt: gt_i128,
                delta: d_i128,
            };
        }
    }

    EqReduction::ReducedBig {
        dim: k,
        strict_gt: reduced_gt,
        delta: red_delta,
    }
}
