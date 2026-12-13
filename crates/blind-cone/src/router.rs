//! Exact linear image, canonical extreme-ray pruning, and H-rep inclusion for `PathCone`
//! (zero-float Rust replacement for `legacy_pid_system.domains.RationalCone.linear_image`).

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::arith::{dot_big, normalize_big_vec, BigRat};
use crate::PathCone;

/// Exact Phase-I Bland Simplex test: is `target` in the conic hull of `generators`
/// (`exists lambda >= 0 : sum_j lambda_j * gen[j] == target`)?
pub fn in_conic_hull_big(generators: &[Vec<BigInt>], target: &[BigInt]) -> bool {
    let dim = target.len();
    let ngen = generators.len();
    if target.iter().all(BigInt::is_zero) {
        return true;
    }
    if ngen == 0 {
        return false;
    }

    // Build rows `sum_j gen[j][r] * lambda_j = target[r]`, flipping any row with target[r] < 0.
    // Drop rows where all coefficients and rhs are 0.
    let mut rows: Vec<(Vec<BigRat>, BigRat)> = Vec::with_capacity(dim);
    for r in 0..dim {
        let mut rhs = target[r].clone();
        let mut coeffs: Vec<BigRat> = Vec::with_capacity(ngen);
        let flip = rhs.is_negative();
        if flip {
            rhs = -rhs;
        }
        let mut any_nz = !rhs.is_zero();
        for g in generators {
            let v = if flip { -&g[r] } else { g[r].clone() };
            if !v.is_zero() {
                any_nz = true;
            }
            coeffs.push(BigRat::from_bigint(v));
        }
        if any_nz {
            rows.push((coeffs, BigRat::from_bigint(rhs)));
        }
    }
    let m = rows.len();
    if m == 0 {
        return true;
    }

    let art_start = ngen;
    let total_vars = ngen + m;
    let rhs_col = total_vars;
    let mut tab: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); total_vars + 1]; m + 1];
    let mut basis: Vec<usize> = vec![0; m];

    for (r, (coeffs, rhs)) in rows.into_iter().enumerate() {
        tab[r][..ngen].clone_from_slice(&coeffs);
        let acol = art_start + r;
        tab[r][acol] = BigRat::one();
        tab[r][rhs_col] = rhs;
        basis[r] = acol;
    }

    for a in 0..m {
        tab[m][art_start + a] = BigRat::one();
    }
    for r in 0..m {
        for j in 0..=rhs_col {
            if !tab[r][j].is_zero() {
                tab[m][j] = tab[m][j].sub(&tab[r][j]);
            }
        }
    }

    while let Some(enter) = (0..total_vars).find(|&j| tab[m][j].is_negative()) {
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
            break;
        };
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

    tab[m][rhs_col].is_zero()
}

/// Remove zero, duplicate, and non-extreme (conic-combination) rays from a set of
/// pointed cone generators, returning the canonical sorted extreme rays.
pub fn canonical_extreme_rays(raw_rays: Vec<Vec<BigInt>>) -> Vec<Vec<BigInt>> {
    let mut norm: Vec<Vec<BigInt>> = Vec::with_capacity(raw_rays.len());
    for mut r in raw_rays {
        if r.iter().all(BigInt::is_zero) {
            continue;
        }
        normalize_big_vec(&mut r);
        norm.push(r);
    }
    norm.sort();
    norm.dedup();
    if norm.len() <= 2 {
        return norm;
    }
    let dim = norm[0].len();
    // Fast O(k) specialization for 2D non-negative cones: keep min and max slope rays.
    if dim == 2
        && norm
            .iter()
            .all(|r| !r[0].is_negative() && !r[1].is_negative())
    {
        // Order by slope r[0] / r[1] (with r[1]==0 treated as +infinity).
        norm.sort_by(|a, b| match (a[1].is_zero(), b[1].is_zero()) {
            (true, true) => std::cmp::Ordering::Equal,
            (true, false) => std::cmp::Ordering::Greater,
            (false, true) => std::cmp::Ordering::Less,
            (false, false) => (&a[0] * &b[1]).cmp(&(&b[0] * &a[1])),
        });
        let first = norm[0].clone();
        let last = norm[norm.len() - 1].clone();
        let mut out = if first == last {
            vec![first]
        } else {
            vec![first, last]
        };
        out.sort();
        return out;
    }

    // General exact pruning: drop ray i if it lies in conic_hull(kept \ {i}).
    let mut kept = norm;
    let mut idx = 0usize;
    while idx < kept.len() {
        let candidate = kept[idx].clone();
        let others: Vec<Vec<BigInt>> = kept
            .iter()
            .enumerate()
            .filter(|&(j, _)| j != idx)
            .map(|(_, r)| r.clone())
            .collect();
        if in_conic_hull_big(&others, &candidate) {
            kept.remove(idx);
        } else {
            idx += 1;
        }
    }
    kept.sort();
    kept
}

/// Apply an integer linear map `matrix` (`target_dim x source_dim`) to the extreme rays
/// of `cone`, returning the canonical extreme rays of the image cone `M(cone)`.
/// Returns `None` if `cone` is in Simplex fallback mode (no V-rep) or dimensions mismatch.
pub fn linear_image_rays(cone: &PathCone, matrix: &[&[i128]]) -> Option<Vec<Vec<BigInt>>> {
    let source_dim = cone.dim();
    let target_dim = matrix.len();
    if matrix.iter().any(|row| row.len() != source_dim) {
        return None;
    }
    if cone.is_empty() || target_dim == 0 {
        return Some(Vec::new());
    }
    let rays = cone.rays_big()?;
    let mat_big: Vec<Vec<BigInt>> = matrix
        .iter()
        .map(|row| row.iter().map(|&v| BigInt::from(v)).collect())
        .collect();
    let mut mapped: Vec<Vec<BigInt>> = Vec::with_capacity(rays.len());
    for r in &rays {
        let mut img = Vec::with_capacity(target_dim);
        for row in &mat_big {
            img.push(dot_big(row, r));
        }
        mapped.push(img);
    }
    Some(canonical_extreme_rays(mapped))
}

/// Exact check whether every ray in `rays` lies inside the H-rep cone
/// `{ x >= 0 : h · x >= 0 (or > 0 on relative interior) }`.
///
/// Specifically checks:
/// 1. Every ray satisfies `h · r >= 0` for every inequality `(h, strict)`.
/// 2. For every strict inequality `(h, true)`, at least one ray has `h · r > 0`
///    (guaranteeing `relint(cone(rays))` satisfies all strict inequalities).
pub fn rays_satisfy_hrep(rays: &[Vec<BigInt>], ineqs: &[(&[i128], bool)]) -> bool {
    if rays.is_empty() {
        return false;
    }
    for &(h, strict) in ineqs {
        let hb: Vec<BigInt> = h.iter().map(|&v| BigInt::from(v)).collect();
        let mut any_pos = false;
        for r in rays {
            let s = dot_big(&hb, r);
            if s.is_negative() {
                return false;
            }
            if s.is_positive() {
                any_pos = true;
            }
        }
        if strict && !any_pos {
            return false;
        }
    }
    true
}
