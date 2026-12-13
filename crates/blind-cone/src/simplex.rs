//! Exact zero-float Phase-I Simplex solver with Bland's anti-cycling rule (`BigRat`).
//!
//! Used as the exact fallback when Double Description exceeds `max_rays` in high dimensions,
//! and as an independent cross-check oracle in unit tests.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;

use crate::arith::{normalize_big_vec, BigRat};
use crate::{Branch, SignPossibilities};

/// Exact Phase-I Simplex solver returning a strictly positive primitive integer interior point
/// `x ∈ Z^dim_{> 0}` satisfying:
/// - `x_i >= 1` for `i in 0..dim` (encoded via `x_i = 1 + u_i`, `u_i >= 0`)
/// - `e · x == 0` for each `e in eq_rows`
/// - `h · x >= 1` for each `h in strict_gt`
///
/// Returns `None` iff the system is strictly infeasible.
pub fn find_interior_point_simplex_big(
    dim: usize,
    eq_rows: &[Vec<BigInt>],
    strict_gt: &[Vec<BigInt>],
) -> Option<Vec<BigInt>> {
    if dim == 0 {
        return None;
    }
    let m_eq = eq_rows.len();
    let m_gt = strict_gt.len();
    let m = m_eq + m_gt;
    if m == 0 {
        return Some(vec![BigInt::from(1u8); dim]);
    }

    // Columns: [u_0..u_{dim-1} | s_0..s_{m_gt-1} | artificials...]
    // For each row r:
    //   eq row:   sum_j e[j] * u_j = -sum_j e[j]
    //   gt row k: sum_j h[j] * u_j - s_k = 1 - sum_j h[j]
    // Flip any row with RHS < 0 so RHS >= 0.
    // If a gt row ended up with +s_k (because it was flipped), s_k is already a valid basic var!
    // Otherwise add an artificial variable a >= 0 for that row.
    let mut row_coeffs: Vec<Vec<BigRat>> = Vec::with_capacity(m);
    let mut row_rhs: Vec<BigRat> = Vec::with_capacity(m);
    let mut row_slack_sign: Vec<Option<(usize, i8)>> = Vec::with_capacity(m);

    for e in eq_rows {
        let mut sum = BigInt::zero();
        for v in e {
            sum += v;
        }
        let mut rhs = -sum;
        let mut coeffs: Vec<BigRat> = e.iter().map(|v| BigRat::from_bigint(v.clone())).collect();
        if rhs < BigInt::zero() {
            rhs = -rhs;
            for c in &mut coeffs {
                *c = c.neg();
            }
        }
        row_coeffs.push(coeffs);
        row_rhs.push(BigRat::from_bigint(rhs));
        row_slack_sign.push(None);
    }

    for (k, h) in strict_gt.iter().enumerate() {
        let mut sum = BigInt::zero();
        for v in h {
            sum += v;
        }
        let mut rhs = BigInt::from(1u8) - sum;
        let mut coeffs: Vec<BigRat> = h.iter().map(|v| BigRat::from_bigint(v.clone())).collect();
        let mut s_sign: i8 = -1;
        if rhs < BigInt::zero() {
            rhs = -rhs;
            for c in &mut coeffs {
                *c = c.neg();
            }
            s_sign = 1;
        }
        row_coeffs.push(coeffs);
        row_rhs.push(BigRat::from_bigint(rhs));
        row_slack_sign.push(Some((k, s_sign)));
    }

    let mut artificial_rows: Vec<usize> = Vec::new();
    for (r, sl) in row_slack_sign.iter().enumerate() {
        match sl {
            Some((_, 1)) => {}
            _ => artificial_rows.push(r),
        }
    }
    if artificial_rows.is_empty() {
        // u = 0, s_k = rhs_k >= 0 is already a feasible solution => x = (1, ..., 1)!
        return Some(vec![BigInt::from(1u8); dim]);
    }

    let n_art = artificial_rows.len();
    let art_start = dim + m_gt;
    let total_vars = art_start + n_art;
    let rhs_col = total_vars;

    // Tableau: m constraint rows + 1 objective row (row m) minimizing sum(artificials).
    let mut tab: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); total_vars + 1]; m + 1];
    let mut basis: Vec<usize> = vec![0; m];

    let mut art_cursor = 0usize;
    for r in 0..m {
        for j in 0..dim {
            tab[r][j] = row_coeffs[r][j].clone();
        }
        if let Some((k, s_sign)) = row_slack_sign[r] {
            tab[r][dim + k] = BigRat::from_i128(s_sign as i128);
            if s_sign == 1 {
                basis[r] = dim + k;
            } else {
                let acol = art_start + art_cursor;
                art_cursor += 1;
                tab[r][acol] = BigRat::one();
                basis[r] = acol;
            }
        } else {
            let acol = art_start + art_cursor;
            art_cursor += 1;
            tab[r][acol] = BigRat::one();
            basis[r] = acol;
        }
        tab[r][rhs_col] = row_rhs[r].clone();
    }

    // Objective row: minimize sum(a_i), i.e., z - sum(a_i) = 0 -> start with +1 on artificials,
    // then subtract every row whose basic variable is artificial so reduced costs on basis are 0.
    // Reduced cost c_j < 0 means entering column j strictly improves (decreases) objective.
    for a in 0..n_art {
        tab[m][art_start + a] = BigRat::one();
    }
    for r in 0..m {
        if basis[r] >= art_start {
            for j in 0..=rhs_col {
                if !tab[r][j].is_zero() {
                    tab[m][j] = tab[m][j].sub(&tab[r][j]);
                }
            }
        }
    }

    // Phase-I Simplex iterations with Bland's rule (exact, finite, zero cycling).
    while let Some(enter) = (0..total_vars).find(|&j| tab[m][j].is_negative()) {
        // Bland leaving row: minimum ratio rhs / a_{r, enter} over a_{r, enter} > 0,
        // breaking ties by smallest basic variable index basis[r].
        let mut leave: Option<(usize, BigRat)> = None;
        for r in 0..m {
            let a = &tab[r][enter];
            if !a.is_positive() {
                continue;
            }
            let ratio = tab[r][rhs_col].div(a);
            match &leave {
                None => leave = Some((r, ratio)),
                Some((best_r, best_ratio)) => {
                    let ord = ratio.cmp(best_ratio);
                    if ord == std::cmp::Ordering::Less
                        || (ord == std::cmp::Ordering::Equal && basis[r] < basis[*best_r])
                    {
                        leave = Some((r, ratio));
                    }
                }
            }
        }

        let Some((leave_row, _)) = leave else {
            // Unbounded below cannot happen for sum(a_i) >= 0; guard defensively.
            break;
        };

        // Pivot on (leave_row, enter).
        let pivot = tab[leave_row][enter].clone();
        for cell in &mut tab[leave_row][..=rhs_col] {
            if !cell.is_zero() {
                *cell = cell.div(&pivot);
            }
        }
        for r in 0..=m {
            if r == leave_row || tab[r][enter].is_zero() {
                continue;
            }
            let factor = tab[r][enter].clone();
            for j in 0..=rhs_col {
                if !tab[leave_row][j].is_zero() {
                    let sub = factor.mul(&tab[leave_row][j]);
                    tab[r][j] = tab[r][j].sub(&sub);
                }
            }
        }
        basis[leave_row] = enter;
    }

    // Objective row maintains `z + sum(reduced_cost_j * x_j) = -obj_val`, so at optimum
    // `obj_val = -tab[m][rhs_col]`. System is feasible iff obj_val == 0.
    if !tab[m][rhs_col].is_zero() {
        return None;
    }

    // Extract exact rational `x_j = 1 + u_j` for each coordinate `0..dim` and clear denominators.
    let mut x_rat: Vec<BigRat> = vec![BigRat::one(); dim];
    for r in 0..m {
        let col = basis[r];
        if col < dim {
            x_rat[col] = BigRat::one().add(&tab[r][rhs_col]);
        }
    }
    let mut lcm_den = BigInt::from(1u8);
    for xr in &x_rat {
        let g = lcm_den.gcd(&xr.den);
        lcm_den = (&lcm_den / &g) * &xr.den;
    }
    let mut out: Vec<BigInt> = x_rat
        .iter()
        .map(|xr| &xr.num * (&lcm_den / &xr.den))
        .collect();
    normalize_big_vec(&mut out);
    Some(out)
}

/// Exact feasibility check for the shifted strict homogeneous system:
/// - `x_i >= 1` for `i in 0..dim` (encoded via `x_i = 1 + u_i`, `u_i >= 0`)
/// - `e · x == 0` for each `e in eq_rows`
/// - `h · x >= 1` for each `h in strict_gt`
pub fn is_feasible_big(dim: usize, eq_rows: &[Vec<BigInt>], strict_gt: &[Vec<BigInt>]) -> bool {
    find_interior_point_simplex_big(dim, eq_rows, strict_gt).is_some()
}

/// Convenience `i128` wrapper around `is_feasible_big`.
pub fn is_feasible_i128(dim: usize, eq_rows: &[Vec<i128>], strict_gt: &[Vec<i128>]) -> bool {
    let eq_big: Vec<Vec<BigInt>> = eq_rows
        .iter()
        .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
        .collect();
    let gt_big: Vec<Vec<BigInt>> = strict_gt
        .iter()
        .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
        .collect();
    is_feasible_big(dim, &eq_big, &gt_big)
}

/// Solve sign possibilities `(lt, eq, gt)` for `delta` under `(eq_rows, strict_gt)`
/// using exact Phase-I Simplex (2 LPs when unforced, 3 LPs when forced).
pub fn query_sign_simplex_big(
    dim: usize,
    eq_rows: &[Vec<BigInt>],
    strict_gt: &[Vec<BigInt>],
    delta: &[BigInt],
) -> SignPossibilities {
    let neg_delta: Vec<BigInt> = delta.iter().map(|v| -v).collect();
    let mut gt_with_lt = strict_gt.to_vec();
    gt_with_lt.push(neg_delta);
    let can_lt = is_feasible_big(dim, eq_rows, &gt_with_lt);

    let mut gt_with_gt = strict_gt.to_vec();
    gt_with_gt.push(delta.to_vec());
    let can_gt = is_feasible_big(dim, eq_rows, &gt_with_gt);

    if can_lt && can_gt {
        // Convexity of the strict feasible region guarantees EQ is also feasible.
        return SignPossibilities::ALL;
    }

    let mut eq_with_zero = eq_rows.to_vec();
    eq_with_zero.push(delta.to_vec());
    let can_eq = is_feasible_big(dim, &eq_with_zero, strict_gt);

    SignPossibilities {
        lt: can_lt,
        eq: can_eq,
        gt: can_gt,
    }
}

/// Convert path constraints `(delta, branch)` directly into `(eq_rows, strict_gt)` for Simplex.
pub fn split_path_for_simplex(path: &[(&[i128], Branch)]) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let mut eqs = Vec::new();
    let mut gts = Vec::new();
    for &(d, b) in path {
        match b {
            Branch::Eq => eqs.push(d.iter().map(|&v| BigInt::from(v)).collect()),
            Branch::Gt => gts.push(d.iter().map(|&v| BigInt::from(v)).collect()),
            Branch::Lt => gts.push(d.iter().map(|&v| -BigInt::from(v)).collect()),
        }
    }
    (eqs, gts)
}
