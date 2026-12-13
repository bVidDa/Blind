//! Exact linear image, canonical extreme-ray pruning, and H-rep inclusion for `PathCone`
//! (zero-float Rust replacement for `legacy_pid_system.domains.RationalCone.linear_image`).
//!
//! Fast paths (all 100% exact):
//! - Full-column-rank (`ker(M) == {0}`) injective map fast path: extreme rays map bijectively!
//! - `i128` linear-image mapping & normalization without `BigInt` allocation.
//! - Support-subset & `L1`-simplex extrema pre-filter for non-negative rays (`O(|R|)`).
//! - Direct 2-generator determinant solver (`O(dim)`).
//! - Fraction-free `i128` Phase-I Bland Simplex (`in_conic_hull_i128`) with lossless `BigRat` fallback.

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use smallvec::SmallVec;

use crate::arith::{checked_dot_i128, dot_big, gcd_u128, normalize_big_vec, BigRat};
use crate::PathCone;

/// Exact integer Gaussian elimination in `i128` checking whether `matrix` (`rows x cols`) has
/// full column rank (`rank == cols`, i.e., `ker(M) == {0}`).
/// Returns `false` conservatively on `i128` overflow (caller falls back to general pruning).
fn is_full_column_rank_i128(matrix: &[&[i128]], cols: usize) -> bool {
    let rows = matrix.len();
    if cols == 0 {
        return true;
    }
    if rows < cols {
        return false;
    }
    let mut mat: SmallVec<[SmallVec<[i128; 8]>; 8]> = SmallVec::with_capacity(rows);
    for row in matrix {
        mat.push(SmallVec::from_slice(row));
    }
    let mut piv_row = 0usize;
    for col in 0..cols {
        let Some(sel) = (piv_row..rows).find(|&r| mat[r][col] != 0) else {
            return false;
        };
        mat.swap(piv_row, sel);
        let p = mat[piv_row][col];
        for r in (piv_row + 1)..rows {
            let f = mat[r][col];
            if f == 0 {
                continue;
            }
            let g = gcd_u128(p.unsigned_abs(), f.unsigned_abs()) as i128;
            let ps = p / g;
            let fs = f / g;
            for c in col..cols {
                let (Some(t1), Some(t2)) =
                    (mat[r][c].checked_mul(ps), mat[piv_row][c].checked_mul(fs))
                else {
                    return false;
                };
                let Some(v) = t1.checked_sub(t2) else {
                    return false;
                };
                mat[r][c] = v;
            }
        }
        piv_row += 1;
    }
    true
}

/// Fraction-free `i128` Phase-I Bland Simplex test: is `target` in the conic hull of `generators`?
/// Uses positive integer row scaling (ZERO per-cell GCDs, stack-backed buffer for small systems).
/// Returns `None` only on `i128` overflow (caller falls back to `in_conic_hull_big`).
fn in_conic_hull_i128(generators: &[&[i128]], target: &[i128]) -> Option<bool> {
    let dim = target.len();
    let ngen = generators.len();
    if target.iter().all(|&v| v == 0) {
        return Some(true);
    }
    if ngen == 0 {
        return Some(false);
    }

    let mut active_rows: SmallVec<[(usize, bool); 16]> = SmallVec::with_capacity(dim);
    for (r, &tr) in target.iter().enumerate() {
        let flip = tr < 0;
        let mut any_nz = tr != 0;
        if !any_nz {
            for g in generators {
                if g[r] != 0 {
                    any_nz = true;
                    break;
                }
            }
        }
        if any_nz {
            active_rows.push((r, flip));
        }
    }
    let m = active_rows.len();
    if m == 0 {
        return Some(true);
    }

    let art_start = ngen;
    let total_vars = ngen + m;
    let rhs_col = total_vars;
    let stride = total_vars + 1;

    let mut tab: SmallVec<[i128; 256]> = SmallVec::with_capacity((m + 1) * stride);
    tab.resize((m + 1) * stride, 0);
    let mut basis: SmallVec<[usize; 16]> = SmallVec::with_capacity(m);

    for (row_idx, &(r, flip)) in active_rows.iter().enumerate() {
        let base = row_idx * stride;
        for (j, g) in generators.iter().enumerate() {
            tab[base + j] = if flip { g[r].checked_neg()? } else { g[r] };
        }
        let acol = art_start + row_idx;
        tab[base + acol] = 1;
        tab[base + rhs_col] = if flip {
            target[r].checked_neg()?
        } else {
            target[r]
        };
        basis.push(acol);
    }

    let obj_base = m * stride;
    for a in 0..m {
        tab[obj_base + art_start + a] = 1;
    }
    for r in 0..m {
        let rbase = r * stride;
        for j in 0..=rhs_col {
            let cell = tab[rbase + j];
            if cell != 0 {
                tab[obj_base + j] = tab[obj_base + j].checked_sub(cell)?;
            }
        }
    }

    while let Some(enter) = (0..total_vars).find(|&j| tab[obj_base + j] < 0) {
        let mut leave: Option<(usize, i128, i128)> = None; // (row, rhs >= 0, a > 0)
        for r in 0..m {
            let rbase = r * stride;
            let a = tab[rbase + enter];
            if a <= 0 {
                continue;
            }
            let rhs = tab[rbase + rhs_col];
            match leave {
                None => leave = Some((r, rhs, a)),
                Some((best_r, best_rhs, best_a)) => {
                    let lhs = rhs.checked_mul(best_a)?;
                    let cmp_rhs = best_rhs.checked_mul(a)?;
                    let ord = lhs.cmp(&cmp_rhs);
                    if ord == Ordering::Less || (ord == Ordering::Equal && basis[r] < basis[best_r])
                    {
                        leave = Some((r, rhs, a));
                    }
                }
            }
        }
        let Some((leave_row, _, _)) = leave else {
            break;
        };
        let lbase = leave_row * stride;
        let piv = tab[lbase + enter]; // strictly > 0

        for r in 0..=m {
            if r == leave_row {
                continue;
            }
            let rbase = r * stride;
            let f = tab[rbase + enter];
            if f == 0 {
                continue;
            }
            let g = gcd_u128(piv as u128, f.unsigned_abs()) as i128;
            let ps = piv / g; // > 0
            let fs = f / g;
            let mut max_abs: u128 = 0;
            for j in 0..=rhs_col {
                let lv = tab[lbase + j];
                let rv = tab[rbase + j];
                let val = if lv == 0 {
                    rv.checked_mul(ps)?
                } else {
                    rv.checked_mul(ps)?.checked_sub(lv.checked_mul(fs)?)?
                };
                tab[rbase + j] = val;
                let av = val.unsigned_abs();
                if av > max_abs {
                    max_abs = av;
                }
            }
            if max_abs > (1u128 << 32) {
                normalize_ray_i128(&mut tab[rbase..=rbase + rhs_col]);
            }
        }
        basis[leave_row] = enter;
    }

    Some(tab[obj_base + rhs_col] == 0)
}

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
                    if ord == Ordering::Less
                        || (ord == Ordering::Equal && basis[r] < basis[*best_r])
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

/// Normalize a signed `i128` ray by its GCD (keeping orientation).
#[inline]
fn normalize_ray_i128(r: &mut [i128]) {
    let mut g = 0u128;
    for &x in r.iter() {
        if x != 0 {
            g = gcd_u128(g, x.unsigned_abs());
            if g == 1 {
                return;
            }
        }
    }
    if g > 1 {
        let gi = g as i128;
        for x in r.iter_mut() {
            *x /= gi;
        }
    }
}

/// Exact `O(dim)` test for whether `target` is a non-negative combination of TWO distinct
/// non-proportional generators `g0, g1`. Returns `None` on `i128` overflow.
fn in_conic_hull_two_i128(g0: &[i128], g1: &[i128], target: &[i128]) -> Option<bool> {
    let dim = target.len();
    let mut piv = None;
    'find: for a in 0..dim {
        for b in (a + 1)..dim {
            let t1 = g0[a].checked_mul(g1[b])?;
            let t2 = g0[b].checked_mul(g1[a])?;
            let det = t1.checked_sub(t2)?;
            if det != 0 {
                piv = Some((a, b, det));
                break 'find;
            }
        }
    }
    let (a, b, mut det) = piv?;
    let mut n0 = target[a]
        .checked_mul(g1[b])?
        .checked_sub(target[b].checked_mul(g1[a])?)?;
    let mut n1 = g0[a]
        .checked_mul(target[b])?
        .checked_sub(g0[b].checked_mul(target[a])?)?;
    if det < 0 {
        det = det.checked_neg()?;
        n0 = n0.checked_neg()?;
        n1 = n1.checked_neg()?;
    }
    if n0 < 0 || n1 < 0 {
        return Some(false);
    }
    for c in 0..dim {
        let lhs = n0.checked_mul(g0[c])?.checked_add(n1.checked_mul(g1[c])?)?;
        let rhs = det.checked_mul(target[c])?;
        if lhs != rhs {
            return Some(false);
        }
    }
    Some(true)
}

/// Check whether non-negative `target` is strictly extremal in at least one coordinate
/// of the `L1`-normalized simplex relative to `others` (`O(|others| * dim)`).
fn is_l1_coordinate_extremal(
    target: &[i128],
    target_sum: i128,
    others: &[(&[i128], i128)],
) -> bool {
    let dim = target.len();
    for c in 0..dim {
        let tc = target[c];
        let mut strictly_max = tc > 0;
        let mut strictly_min = true;
        for &(g, gs) in others {
            let gc = g[c];
            let (Some(lhs), Some(rhs)) = (tc.checked_mul(gs), gc.checked_mul(target_sum)) else {
                strictly_max = false;
                strictly_min = false;
                break;
            };
            if lhs <= rhs {
                strictly_max = false;
            }
            if lhs >= rhs {
                strictly_min = false;
            }
            if !strictly_max && !strictly_min {
                break;
            }
        }
        if strictly_max || strictly_min {
            return true;
        }
    }
    false
}

/// Fast exact `i128` canonical extreme-ray pruning with support-subset & `L1`-extrema pre-filters
/// and `Rat128` Simplex (`BigRat` fallback only on `i128` overflow).
pub fn canonical_extreme_rays_i128(raw_rays: Vec<Vec<i128>>) -> Vec<Vec<i128>> {
    let mut norm: Vec<Vec<i128>> = Vec::with_capacity(raw_rays.len());
    for mut r in raw_rays {
        if r.iter().all(|&v| v == 0) {
            continue;
        }
        normalize_ray_i128(&mut r);
        norm.push(r);
    }
    norm.sort();
    norm.dedup();
    if norm.len() <= 2 {
        return norm;
    }
    let dim = norm[0].len();
    let all_nonneg = norm.iter().all(|r| r.iter().all(|&v| v >= 0));

    // O(k log k) specialization for 2D non-negative cones: keep min and max slope rays.
    if dim == 2 && all_nonneg {
        norm.sort_by(|a, b| match (a[1] == 0, b[1] == 0) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Greater,
            (false, true) => Ordering::Less,
            (false, false) => {
                if let (Some(l), Some(r)) = (
                    (a[0] as u128).checked_mul(b[1] as u128),
                    (b[0] as u128).checked_mul(a[1] as u128),
                ) {
                    l.cmp(&r)
                } else {
                    (BigInt::from(a[0]) * BigInt::from(b[1]))
                        .cmp(&(BigInt::from(b[0]) * BigInt::from(a[1])))
                }
            }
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

    // Precompute support bitmasks and L1 sums when non-negative and dim <= 128.
    let use_supp = all_nonneg && dim <= 128;
    let mut kept: Vec<(Vec<i128>, u128, Option<i128>)> = norm
        .into_iter()
        .map(|r| {
            let mut mask = 0u128;
            let mut sum: Option<i128> = Some(0);
            if use_supp {
                for (i, &v) in r.iter().enumerate() {
                    if v > 0 {
                        mask |= 1u128 << i;
                        sum = sum.and_then(|s| s.checked_add(v));
                    }
                }
            }
            (r, mask, sum)
        })
        .collect();

    let mut idx = 0usize;
    while idx < kept.len() {
        let redundant = {
            let (ref cand, cand_mask, cand_sum) = kept[idx];
            let mut valid_refs: SmallVec<[&[i128]; 32]> = SmallVec::with_capacity(kept.len());
            let mut valid_l1: SmallVec<[(&[i128], i128); 32]> = SmallVec::with_capacity(kept.len());

            if use_supp {
                let mut union_mask = 0u128;
                let mut all_sums_ok = cand_sum.is_some();
                for (j, (r, rmask, rsum)) in kept.iter().enumerate() {
                    if j == idx {
                        continue;
                    }
                    if (rmask & !cand_mask) == 0 {
                        valid_refs.push(r.as_slice());
                        union_mask |= rmask;
                        if let Some(s) = *rsum {
                            valid_l1.push((r.as_slice(), s));
                        } else {
                            all_sums_ok = false;
                        }
                    }
                }
                if valid_refs.len() < 2
                    || union_mask != cand_mask
                    || (all_sums_ok
                        && is_l1_coordinate_extremal(cand, cand_sum.unwrap(), &valid_l1))
                {
                    false
                } else if valid_refs.len() == 2 {
                    match in_conic_hull_two_i128(valid_refs[0], valid_refs[1], cand) {
                        Some(res) => res,
                        None => match in_conic_hull_i128(&valid_refs, cand) {
                            Some(res) => res,
                            None => {
                                let others_big: Vec<Vec<BigInt>> = valid_refs
                                    .iter()
                                    .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
                                    .collect();
                                let cand_big: Vec<BigInt> =
                                    cand.iter().map(|&v| BigInt::from(v)).collect();
                                in_conic_hull_big(&others_big, &cand_big)
                            }
                        },
                    }
                } else {
                    match in_conic_hull_i128(&valid_refs, cand) {
                        Some(res) => res,
                        None => {
                            let others_big: Vec<Vec<BigInt>> = valid_refs
                                .iter()
                                .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
                                .collect();
                            let cand_big: Vec<BigInt> =
                                cand.iter().map(|&v| BigInt::from(v)).collect();
                            in_conic_hull_big(&others_big, &cand_big)
                        }
                    }
                }
            } else {
                for (j, (r, _, _)) in kept.iter().enumerate() {
                    if j != idx {
                        valid_refs.push(r.as_slice());
                    }
                }
                match in_conic_hull_i128(&valid_refs, cand) {
                    Some(res) => res,
                    None => {
                        let others_big: Vec<Vec<BigInt>> = valid_refs
                            .iter()
                            .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
                            .collect();
                        let cand_big: Vec<BigInt> = cand.iter().map(|&v| BigInt::from(v)).collect();
                        in_conic_hull_big(&others_big, &cand_big)
                    }
                }
            }
        };
        if redundant {
            kept.remove(idx);
        } else {
            idx += 1;
        }
    }

    let mut out: Vec<Vec<i128>> = kept.into_iter().map(|(r, _, _)| r).collect();
    out.sort();
    out
}

/// Remove zero, duplicate, and non-extreme (conic-combination) rays from a set of
/// pointed cone generators, returning the canonical sorted extreme rays.
pub fn canonical_extreme_rays(raw_rays: Vec<Vec<BigInt>>) -> Vec<Vec<BigInt>> {
    // Fast lane: if every coordinate fits in i128, prune entirely in i128!
    let mut as_i128: Vec<Vec<i128>> = Vec::with_capacity(raw_rays.len());
    let mut fits_i128 = true;
    'check: for r in &raw_rays {
        let mut v = Vec::with_capacity(r.len());
        for x in r {
            if let Some(xi) = x.to_i128() {
                v.push(xi);
            } else {
                fits_i128 = false;
                break 'check;
            }
        }
        as_i128.push(v);
    }
    if fits_i128 {
        return canonical_extreme_rays_i128(as_i128)
            .into_iter()
            .map(|r| r.into_iter().map(BigInt::from).collect())
            .collect();
    }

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
    if dim == 2
        && norm
            .iter()
            .all(|r| !r[0].is_negative() && !r[1].is_negative())
    {
        norm.sort_by(|a, b| match (a[1].is_zero(), b[1].is_zero()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Greater,
            (false, true) => Ordering::Less,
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

    // Fast i128 lane: map rays and prune extreme rays without touching BigInt until output!
    if let Some(rays_i) = cone.rays_i128() {
        let mut mapped: Vec<Vec<i128>> = Vec::with_capacity(rays_i.len());
        let mut overflow = false;
        'outer: for r in &rays_i {
            let mut img = Vec::with_capacity(target_dim);
            for row in matrix {
                if let Some(dot) = checked_dot_i128(row, r) {
                    img.push(dot);
                } else {
                    overflow = true;
                    break 'outer;
                }
            }
            mapped.push(img);
        }
        if !overflow {
            let pruned = if is_full_column_rank_i128(matrix, source_dim) {
                // Injective linear map: extreme rays of a pointed cone map bijectively to extreme rays!
                for r in &mut mapped {
                    normalize_ray_i128(r);
                }
                mapped.sort();
                mapped.dedup();
                mapped
            } else {
                canonical_extreme_rays_i128(mapped)
            };
            return Some(
                pruned
                    .into_iter()
                    .map(|r| r.into_iter().map(BigInt::from).collect())
                    .collect(),
            );
        }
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
