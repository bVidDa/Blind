//! Exact zero-float Brion + Barvinok engine:
//! - Beneath-beyond triangulation of pointed polar cones `K_v^*`
//! - Exact rational LLL + Barvinok signed unimodular decomposition in polar space
//! - `GL_d(Z)` orbit transport of unimodular decompositions
//! - Univariate specialization `z_i = exp(lambda_i * t)` + Todd/Bernoulli Laurent extraction
//!   for both integral (polynomial) and rational (quasi-polynomial) polytopes.

use std::collections::BTreeMap;

use blind_bigint::{Nat, SignedInt};

use crate::polytope::{
    int_mat_det_and_adj, int_mat_inv_unimodular, rat_nullspace_int, rat_rows_rank,
    ProjectedPolytope,
};
use crate::{
    abs_nat, dot_rat_signed, dot_signed, lcm_nat, mat_vec_signed, signed_div_exact,
    transpose_signed, vec_gcd, EhrhartPoly, Rat,
};

/// Result of the Brion-Barvinok computation.
#[derive(Clone, Debug)]
pub struct BarvinokResult {
    pub poly: EhrhartPoly,
    pub unimodular_cones_per_orbit: Vec<usize>,
    pub total_unimodular_cones: usize,
    pub polar_cancellation_verified: bool,
}

/// A signed unimodular primal cone `(sign, u_cols)` where `u_cols[j]` is the j-th ray in `Z^d`.
#[derive(Clone, Debug)]
struct UnimodularCone {
    sign: i8,
    /// `d` primitive integer rays `u_0, ..., u_{d-1}` with `|det([u_0, ..., u_{d-1}])| == 1`.
    rays: Vec<Vec<SignedInt>>,
}

struct BoundaryFacet {
    /// Sorted indices of the `d - 1` rays spanning this boundary simplex.
    rays: Vec<usize>,
    /// Primitive outward normal satisfying `normal . r <= 0` for all inserted rays.
    normal: Vec<SignedInt>,
}

// ============================================================================
// Step 1: Beneath-Beyond Triangulation of Pointed Polar Cone K_v^*
// ============================================================================

fn triangulate_polar_cone(d: usize, rays: &[Vec<SignedInt>]) -> Result<Vec<Vec<Vec<SignedInt>>>, String> {
    let k = rays.len();
    if k < d {
        return Err(format!("polar cone has {k} rays < dim {d}"));
    }
    if k == d {
        return Ok(vec![rays.to_vec()]);
    }

    // Order rays by sparsity and bit size to keep initial simplex simple.
    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by_key(|&i| {
        let nnz = rays[i].iter().filter(|x| !x.is_zero()).count();
        let max_bits = rays[i]
            .iter()
            .map(|x| abs_nat(x).bit_len())
            .max()
            .unwrap_or(0);
        (nnz, max_bits, i)
    });

    // Greedily pick `d` linearly independent initial rays.
    let mut init_idx = Vec::with_capacity(d);
    let mut basis_rat: Vec<Vec<Rat>> = Vec::with_capacity(d);
    let mut remaining = Vec::with_capacity(k - d);

    for &idx in &order {
        if init_idx.len() == d {
            remaining.push(idx);
            continue;
        }
        let cand: Vec<Rat> = rays[idx]
            .iter()
            .map(|x| Rat::from_signed(x.clone()))
            .collect();
        let mut trial = basis_rat.clone();
        trial.push(cand.clone());
        if rat_rows_rank(&trial) > basis_rat.len() {
            basis_rat.push(cand);
            init_idx.push(idx);
        } else {
            remaining.push(idx);
        }
    }
    if init_idx.len() < d {
        return Err("polar cone is not full-dimensional".to_string());
    }
    init_idx.sort_unstable();

    // Strict interior point of the initial simplex (and hence of every subsequent hull).
    let mut interior_sum = vec![SignedInt::ZERO; d];
    for &idx in &init_idx {
        for c in 0..d {
            interior_sum[c] = interior_sum[c].add_ref(&rays[idx][c]);
        }
    }

    let mut simplices: Vec<Vec<usize>> = vec![init_idx.clone()];
    let mut boundary: Vec<BoundaryFacet> = Vec::with_capacity(d);
    for drop_pos in 0..d {
        let mut f_rays = Vec::with_capacity(d - 1);
        for (p, &idx) in init_idx.iter().enumerate() {
            if p != drop_pos {
                f_rays.push(idx);
            }
        }
        let normal = compute_outward_normal(d, rays, &f_rays, &interior_sum)?;
        boundary.push(BoundaryFacet {
            rays: f_rays,
            normal,
        });
    }

    // Insert each remaining ray via beneath-beyond.
    for new_idx in remaining {
        let mut visible_indices = Vec::new();
        let mut next_boundary = Vec::with_capacity(boundary.len());

        for (b_idx, facet) in boundary.iter().enumerate() {
            let dot = dot_signed(&facet.normal, &rays[new_idx]);
            if dot.is_positive() {
                visible_indices.push(b_idx);
            } else {
                next_boundary.push(BoundaryFacet {
                    rays: facet.rays.clone(),
                    normal: facet.normal.clone(),
                });
            }
        }

        if visible_indices.is_empty() {
            // Ray is already inside the current cone.
            continue;
        }

        let mut ridge_counts: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
        for &b_idx in &visible_indices {
            let f_rays = &boundary[b_idx].rays;
            let mut simp = Vec::with_capacity(d);
            simp.extend_from_slice(f_rays);
            simp.push(new_idx);
            simp.sort_unstable();
            simplices.push(simp);

            for drop_pos in 0..f_rays.len() {
                let mut ridge = Vec::with_capacity(f_rays.len() - 1);
                for (p, &r_idx) in f_rays.iter().enumerate() {
                    if p != drop_pos {
                        ridge.push(r_idx);
                    }
                }
                *ridge_counts.entry(ridge).or_insert(0) += 1;
            }
        }

        for (ridge, count) in ridge_counts {
            if count == 1 {
                let mut f_rays = ridge;
                f_rays.push(new_idx);
                f_rays.sort_unstable();
                let normal = compute_outward_normal(d, rays, &f_rays, &interior_sum)?;
                next_boundary.push(BoundaryFacet {
                    rays: f_rays,
                    normal,
                });
            }
        }
        boundary = next_boundary;
    }

    Ok(simplices
        .into_iter()
        .map(|simp| simp.into_iter().map(|i| rays[i].clone()).collect())
        .collect())
}

fn compute_outward_normal(
    d: usize,
    rays: &[Vec<SignedInt>],
    f_rays: &[usize],
    interior_sum: &[SignedInt],
) -> Result<Vec<SignedInt>, String> {
    let mat: Vec<Vec<Rat>> = f_rays
        .iter()
        .map(|&idx| {
            rays[idx]
                .iter()
                .map(|x| Rat::from_signed(x.clone()))
                .collect()
        })
        .collect();
    let null = rat_nullspace_int(&mat, d);
    let mut n = null
        .into_iter()
        .next()
        .ok_or_else(|| "degenerate boundary facet during triangulation".to_string())?;
    let s = dot_signed(&n, interior_sum);
    if s.is_positive() {
        for x in &mut n {
            *x = x.neg_ref();
        }
    }
    Ok(n)
}

// ============================================================================
// Step 2: Exact Rational LLL & Barvinok Signed Polar Cone Decomposition
// ============================================================================

/// Exact zero-float LLL reduction on columns of `b_cols` (`d` integer vectors in `Z^d`).
/// Returns `(reduced_cols, transform_cols)` where `reduced_cols[j] = B * transform_cols[j]`.
fn exact_lll_columns(
    b_cols: &[Vec<SignedInt>],
) -> (Vec<Vec<SignedInt>>, Vec<Vec<SignedInt>>) {
    let d = b_cols.len();
    let mut b: Vec<Vec<SignedInt>> = b_cols.to_vec();
    let mut t: Vec<Vec<SignedInt>> = (0..d)
        .map(|i| {
            let mut e = vec![SignedInt::ZERO; d];
            e[i] = SignedInt::ONE;
            e
        })
        .collect();

    if d <= 1 {
        return (b, t);
    }

    let delta = Rat::from_i64_pair(3, 4);
    let max_iters = 25 * d * d + 20;

    let compute_gs = |basis: &[Vec<SignedInt>]| -> (Vec<Vec<Rat>>, Vec<Rat>, Vec<Vec<Rat>>) {
        let mut b_star: Vec<Vec<Rat>> = Vec::with_capacity(d);
        let mut norm_sq: Vec<Rat> = Vec::with_capacity(d);
        let mut mu: Vec<Vec<Rat>> = vec![vec![Rat::ZERO; d]; d];

        for i in 0..d {
            let mut v: Vec<Rat> = basis[i]
                .iter()
                .map(|x| Rat::from_signed(x.clone()))
                .collect();
            for j in 0..i {
                if norm_sq[j].is_zero() {
                    continue;
                }
                let mut dot = Rat::ZERO;
                for c in 0..d {
                    if !basis[i][c].is_zero() && !b_star[j][c].is_zero() {
                        dot = dot.add_ref(&Rat::from_signed(basis[i][c].clone()).mul_ref(&b_star[j][c]));
                    }
                }
                let m_ij = dot.div_ref(&norm_sq[j]);
                mu[i][j] = m_ij.clone();
                if !m_ij.is_zero() {
                    for c in 0..d {
                        if !b_star[j][c].is_zero() {
                            v[c] = v[c].sub_ref(&m_ij.mul_ref(&b_star[j][c]));
                        }
                    }
                }
            }
            let mut nsq = Rat::ZERO;
            for x in &v {
                if !x.is_zero() {
                    nsq = nsq.add_ref(&x.mul_ref(x));
                }
            }
            b_star.push(v);
            norm_sq.push(nsq);
        }
        (b_star, norm_sq, mu)
    };

    let (_, mut norm_sq, mut mu) = compute_gs(&b);
    let mut k = 1usize;
    let mut iters = 0usize;

    while k < d && iters < max_iters {
        iters += 1;
        // Size reduction for j = k-1 down to 0.
        let mut changed = false;
        for j in (0..k).rev() {
            let q = mu[k][j].round_nearest();
            if !q.is_zero() {
                for c in 0..d {
                    let sub_b = q.mul_ref(&b[j][c]);
                    b[k][c] = b[k][c].sub_ref(&sub_b);
                    let sub_t = q.mul_ref(&t[j][c]);
                    t[k][c] = t[k][c].sub_ref(&sub_t);
                }
                changed = true;
                // Update mu[k][0..=j].
                let q_rat = Rat::from_signed(q);
                mu[k][j] = mu[k][j].sub_ref(&q_rat);
                for l in 0..j {
                    if !mu[j][l].is_zero() {
                        let sub = q_rat.mul_ref(&mu[j][l]);
                        mu[k][l] = mu[k][l].sub_ref(&sub);
                    }
                }
            }
        }
        let _ = changed;

        // Lovasz condition: norm_sq[k] >= (delta - mu[k][k-1]^2) * norm_sq[k-1].
        let mu_sq = mu[k][k - 1].mul_ref(&mu[k][k - 1]);
        let rhs = delta.sub_ref(&mu_sq).mul_ref(&norm_sq[k - 1]);
        if norm_sq[k] >= rhs {
            k += 1;
        } else {
            b.swap(k, k - 1);
            t.swap(k, k - 1);
            let (_, new_nsq, new_mu) = compute_gs(&b);
            norm_sq = new_nsq;
            mu = new_mu;
            if k > 1 {
                k -= 1;
            }
        }
    }

    (b, t)
}

/// Find a short integer vector `w` with `beta = adj(G)^T * w` satisfying `max_i |beta_i| < |det(G)|`.
fn find_barvinok_split_vector(
    g_rows: &[Vec<SignedInt>],
    det: &SignedInt,
    adj: &[Vec<SignedInt>],
) -> Result<(Vec<SignedInt>, Vec<SignedInt>), String> {
    let d = g_rows.len();
    let index = abs_nat(det);
    let b_mat = transpose_signed(adj); // B = adj(G)^T; columns of B are images of e_j.
    let g_t = transpose_signed(g_rows);

    let mut best: Option<(Nat, usize, Vec<SignedInt>, Vec<SignedInt>)> = None;

    let consider = |best: &mut Option<(Nat, usize, Vec<SignedInt>, Vec<SignedInt>)>,
                    mut w: Vec<SignedInt>,
                    mut beta: Vec<SignedInt>| {
        if beta.iter().all(SignedInt::is_zero) {
            return;
        }
        // Divide both w and beta by gcd(w) to keep w primitive and shrink beta.
        let gw = vec_gcd(&w);
        if !gw.is_zero() && !gw.is_one() {
            let gw_s = SignedInt::from_nat(&gw);
            w = w
                .iter()
                .map(|x| signed_div_exact(x, &gw_s).expect("gcd divides w"))
                .collect();
            beta = beta
                .iter()
                .map(|x| signed_div_exact(x, &gw_s).expect("gcd divides beta"))
                .collect();
        }
        let max_b = beta.iter().map(abs_nat).max().unwrap_or(Nat::ZERO);
        if max_b >= index {
            return;
        }
        let nnz = beta.iter().filter(|x| !x.is_zero()).count();
        let better = match best {
            None => true,
            Some((best_max, best_nnz, _, _)) => {
                max_b < *best_max || (max_b == *best_max && nnz < *best_nnz)
            }
        };
        if better {
            *best = Some((max_b, nnz, w, beta));
        }
    };

    // Candidate set A: columns of B reduced symmetrically mod det (GUARANTEED |beta_i| <= index/2!).
    let mut b_cols: Vec<Vec<SignedInt>> = Vec::with_capacity(d);
    for j in 0..d {
        let col_j: Vec<SignedInt> = (0..d).map(|r| b_mat[r][j].clone()).collect();
        let mut k_vec = vec![SignedInt::ZERO; d];
        let mut beta_red = vec![SignedInt::ZERO; d];
        for i in 0..d {
            let q = Rat::new(col_j[i].clone(), det.clone()).round_nearest();
            beta_red[i] = col_j[i].sub_ref(&q.mul_ref(det));
            k_vec[i] = q;
        }
        // w = e_j - G^T * k_vec
        let gt_k = mat_vec_signed(&g_t, &k_vec);
        let mut w_red: Vec<SignedInt> = (0..d).map(|r| gt_k[r].neg_ref()).collect();
        w_red[j] = w_red[j].add_ref(&SignedInt::ONE);
        consider(&mut best, w_red, beta_red);
        b_cols.push(col_j);
    }

    // If we already achieved index 1 with minimal branching (nnz == 2), skip LLL!
    let already_optimal = matches!(&best, Some((m, nnz, _, _)) if m.is_one() && *nnz <= 2);
    if !already_optimal {
        // Candidate set B: exact integer LLL on columns of B.
        let (lll_beta, lll_w) = exact_lll_columns(&b_cols);
        for j in 0..d {
            consider(&mut best, lll_w[j].clone(), lll_beta[j].clone());
        }
        for i in 0..d {
            for j in (i + 1)..d {
                let w_add: Vec<SignedInt> =
                    (0..d).map(|c| lll_w[i][c].add_ref(&lll_w[j][c])).collect();
                let b_add: Vec<SignedInt> = (0..d)
                    .map(|c| lll_beta[i][c].add_ref(&lll_beta[j][c]))
                    .collect();
                consider(&mut best, w_add, b_add);

                let w_sub: Vec<SignedInt> =
                    (0..d).map(|c| lll_w[i][c].sub_ref(&lll_w[j][c])).collect();
                let b_sub: Vec<SignedInt> = (0..d)
                    .map(|c| lll_beta[i][c].sub_ref(&lll_beta[j][c]))
                    .collect();
                consider(&mut best, w_sub, b_sub);
            }
        }
    }

    let (_, _, mut w, mut beta) = best.ok_or_else(|| {
        format!(
            "Barvinok split failed to find index-reducing vector for det={}",
            index.to_decimal_string()
        )
    })?;

    // Guarantee at least one alpha_i = beta_i / det is positive so cone identity holds cleanly.
    let det_neg = det.is_negative();
    let has_pos_alpha = beta
        .iter()
        .any(|b| !b.is_zero() && (b.is_negative() == det_neg));
    if !has_pos_alpha {
        for x in &mut w {
            *x = x.neg_ref();
        }
        for x in &mut beta {
            *x = x.neg_ref();
        }
    }

    Ok((w, beta))
}

/// Decompose a simplicial polar cone `G` (`d` primitive rows) into signed unimodular primal cones.
fn barvinok_decompose_polar_simplex(
    polar_simplex: Vec<Vec<SignedInt>>,
) -> Result<Vec<UnimodularCone>, String> {
    let d = polar_simplex.len();
    let mut stack: Vec<(i8, Vec<Vec<SignedInt>>)> = vec![(1i8, polar_simplex)];
    let mut out = Vec::new();

    while let Some((cur_sign, g_rows)) = stack.pop() {
        let (det, adj) = int_mat_det_and_adj(&g_rows)
            .ok_or_else(|| "singular polar cone during Barvinok decomposition".to_string())?;
        let index = abs_nat(&det);
        if index.is_one() {
            // Dualize unimodular polar cone G to unimodular primal cone W = -G^{-1}.
            // Since |det| == 1, W = -det * adj(G), and columns of W are the primal rays!
            let neg_det = det.is_negative();
            let mut primal_rays = Vec::with_capacity(d);
            for col in 0..d {
                let ray: Vec<SignedInt> = adj
                    .iter()
                    .take(d)
                    .map(|row| {
                        if neg_det {
                            row[col].clone()
                        } else {
                            row[col].neg_ref()
                        }
                    })
                    .collect();
                primal_rays.push(ray);
            }
            out.push(UnimodularCone {
                sign: cur_sign,
                rays: primal_rays,
            });
            continue;
        }

        let (w, beta) = find_barvinok_split_vector(&g_rows, &det, &adj)?;
        let det_neg = det.is_negative();
        for i in 0..d {
            if beta[i].is_zero() {
                continue;
            }
            let alpha_sign = if beta[i].is_negative() ^ det_neg {
                -1i8
            } else {
                1i8
            };
            let child_sign = cur_sign * alpha_sign;
            let mut child_g = g_rows.clone();
            child_g[i] = w.clone();
            stack.push((child_sign, child_g));
        }
    }

    Ok(out)
}

// ============================================================================
// Step 3: Univariate Todd/Bernoulli Laurent Series Specialization
// ============================================================================

/// Precompute `t_m = B_m / m!` for `m = 0..=max_deg`, where `x / (e^x - 1) = sum_{m>=0} t_m x^m`.
fn todd_series_coeffs(max_deg: usize) -> Vec<Rat> {
    // Standard recurrence for Bernoulli numbers B_m (with B_1 = -1/2):
    // sum_{j=0}^{m} C(m+1, j) * B_j = 0 for m >= 1.
    let mut b = vec![Rat::ZERO; max_deg + 1];
    b[0] = Rat::ONE;
    for m in 1..=max_deg {
        if m >= 3 && m % 2 == 1 {
            b[m] = Rat::ZERO;
            continue;
        }
        let mut sum = Rat::ZERO;
        let mut binom = SignedInt::ONE; // C(m+1, 0) = 1
        for (j, bj) in b.iter().enumerate().take(m) {
            if !bj.is_zero() {
                sum = sum.add_ref(&bj.mul_ref(&Rat::from_signed(binom.clone())));
            }
            // C(m+1, j+1) = C(m+1, j) * (m + 1 - j) / (j + 1)
            let num = binom.mul_ref(&SignedInt::from_i64((m + 1 - j) as i64));
            binom = num
                .div_exact((j + 1) as u64)
                .expect("exact binomial coefficient");
        }
        b[m] = sum.neg_ref().div_ref(&Rat::from_i64((m + 1) as i64));
    }

    let mut fact = SignedInt::ONE;
    let mut todd = Vec::with_capacity(max_deg + 1);
    for (m, bm) in b.iter().enumerate() {
        if m >= 2 {
            fact = fact.mul_ref(&SignedInt::from_i64(m as i64));
        }
        todd.push(bm.div_ref(&Rat::from_signed(fact.clone())));
    }
    todd
}

/// Choose a small integer vector `lambda in Z^d` not orthogonal to any ray in `all_cones`.
fn choose_specialization_lambda(d: usize, all_cones: &[(usize, UnimodularCone)]) -> Vec<SignedInt> {
    let is_valid = |lam: &[SignedInt]| -> bool {
        all_cones
            .iter()
            .all(|(_, c)| c.rays.iter().all(|u| !dot_signed(lam, u).is_zero()))
    };

    // First try small deterministic prime/coprime vectors.
    const SMALL_PRIMES: [i64; 16] = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    let mut cand: Vec<SignedInt> = (0..d)
        .map(|i| SignedInt::from_i64(SMALL_PRIMES[i % SMALL_PRIMES.len()] + (i / 16) as i64))
        .collect();
    if is_valid(&cand) {
        return cand;
    }

    // Deterministic integer LCG search with gradually growing small bounds.
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    for bound in [3i64, 5, 11, 23, 53, 127, 509, 2053, 16381] {
        let span = (2 * bound + 1) as u64;
        for _ in 0..128 {
            for cell in &mut cand {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let mut v = ((state >> 32) % span) as i64 - bound;
                if v == 0 {
                    v = 1;
                }
                *cell = SignedInt::from_i64(v);
            }
            if is_valid(&cand) {
                return cand;
            }
        }
    }

    // Fallback moment curve (1, p, p^2, ...) guaranteed to avoid any finite union of hyperplanes.
    let mut p = 2i64;
    loop {
        let p_s = SignedInt::from_i64(p);
        let mut pow = SignedInt::ONE;
        for cell in &mut cand {
            *cell = pow.clone();
            pow = pow.mul_ref(&p_s);
        }
        if is_valid(&cand) {
            return cand;
        }
        p += 1;
    }
}

/// Compute exact constant shift `s_{v, C}(r0) = U * ceil(U^{-1} * (r0 * v)) - r0 * v` for rational vertex `v`.
fn compute_rational_apex_shift(
    v: &[Rat],
    r0: usize,
    u_rays: &[Vec<SignedInt>],
    u_inv: &[Vec<SignedInt>],
) -> Vec<Rat> {
    let d = v.len();
    if r0 == 0 {
        return vec![Rat::ZERO; d];
    }
    let r0_rat = Rat::from_i64(r0 as i64);
    let rv: Vec<Rat> = v.iter().map(|x| x.mul_ref(&r0_rat)).collect();

    // gamma_ceil[j] = ceil((U^{-1} * (r0 * v))[j]).
    let mut gamma_ceil = Vec::with_capacity(d);
    for row in u_inv {
        let coord = dot_rat_signed(&rv, row);
        gamma_ceil.push(coord.ceil());
    }

    // apex = U * gamma_ceil = sum_j gamma_ceil[j] * u_rays[j].
    let mut apex = vec![SignedInt::ZERO; d];
    for j in 0..d {
        if gamma_ceil[j].is_zero() {
            continue;
        }
        for c in 0..d {
            if !u_rays[j][c].is_zero() {
                apex[c] = apex[c].add_ref(&gamma_ceil[j].mul_ref(&u_rays[j][c]));
            }
        }
    }

    (0..d)
        .map(|c| Rat::from_signed(apex[c].clone()).sub_ref(&rv[c]))
        .collect()
}

/// Compute the exact Ehrhart polynomial / quasi-polynomial of a projected full-dimensional polytope.
pub fn compute_ehrhart_projected(projected: &ProjectedPolytope) -> Result<BarvinokResult, String> {
    let d = projected.dim;
    if d == 0 {
        let q0 = projected.affine_denom;
        let mut constituents = vec![vec![Rat::ZERO]; q0];
        constituents[0] = vec![Rat::ONE];
        let mut poly = EhrhartPoly {
            dim: 0,
            period: q0,
            constituents,
        };
        poly.minimize_period();
        return Ok(BarvinokResult {
            poly,
            unimodular_cones_per_orbit: vec![1],
            total_unimodular_cones: 1,
            polar_cancellation_verified: true,
        });
    }

    // 1. Decompose ONLY one representative polar cone per symmetry orbit, then transport!
    let mut all_cones: Vec<(usize, UnimodularCone)> = Vec::new();
    let mut cones_per_orbit: Vec<usize> = Vec::with_capacity(projected.orbits.len());

    for orbit in &projected.orbits {
        let rep = &projected.vertices[orbit.rep];
        let simplices = triangulate_polar_cone(d, &rep.polar_rays)?;
        let mut rep_unimodular: Vec<UnimodularCone> = Vec::new();
        for simp in simplices {
            let decomp = barvinok_decompose_polar_simplex(simp)?;
            rep_unimodular.extend(decomp);
        }
        cones_per_orbit.push(rep_unimodular.len());

        for (v_idx, m_mat) in &orbit.members {
            if *v_idx == orbit.rep {
                for cone in &rep_unimodular {
                    all_cones.push((*v_idx, cone.clone()));
                }
            } else {
                for cone in &rep_unimodular {
                    let mapped_rays: Vec<Vec<SignedInt>> = cone
                        .rays
                        .iter()
                        .map(|u| mat_vec_signed(m_mat, u))
                        .collect();
                    all_cones.push((
                        *v_idx,
                        UnimodularCone {
                            sign: cone.sign,
                            rays: mapped_rays,
                        },
                    ));
                }
            }
        }
    }

    let total_unimodular_cones = all_cones.len();

    // 2. Determine vertex denominator LCM `q1`.
    let mut q1_nat = Nat::ONE;
    let mut vertex_is_int = Vec::with_capacity(projected.vertices.len());
    for v in &projected.vertices {
        let mut is_int = true;
        for coord in &v.coords {
            if !coord.is_integer() {
                is_int = false;
                q1_nat = lcm_nat(&q1_nat, &coord.den);
            }
        }
        vertex_is_int.push(is_int);
    }
    let q1 = q1_nat
        .to_usize()
        .ok_or_else(|| "vertex denominator LCM exceeds usize".to_string())?;

    // 3. Choose generic specialization vector lambda and precompute Todd & factorial tables.
    let lambda = choose_specialization_lambda(d, &all_cones);
    let todd = todd_series_coeffs(d);
    let mut inv_fact = Vec::with_capacity(d + 1);
    let mut fact = SignedInt::ONE;
    for k in 0..=d {
        if k >= 2 {
            fact = fact.mul_ref(&SignedInt::from_i64(k as i64));
        }
        inv_fact.push(Rat::new(SignedInt::ONE, fact.clone()));
    }

    // Precompute per-cone Todd product P_alpha(t), prefactor, a_alpha = lambda . v, and optional U^{-1}.
    struct PreparedCone {
        v_idx: usize,
        prefactor: Rat,
        p_todd: Vec<Rat>,
        a_val: Rat,
        u_inv: Option<Vec<Vec<SignedInt>>>,
    }

    let neg_one_pow_d = if d % 2 == 1 { -1i64 } else { 1i64 };
    let mut prepared = Vec::with_capacity(all_cones.len());

    for (v_idx, cone) in &all_cones {
        let mut prod_w = SignedInt::ONE;
        let mut p_poly = vec![Rat::ZERO; d + 1];
        p_poly[0] = Rat::ONE;

        for ray in &cone.rays {
            let w = dot_signed(&lambda, ray);
            prod_w = prod_w.mul_ref(&w);
            // Precompute t_m * w^m for m = 0..=d.
            let mut factor = Vec::with_capacity(d + 1);
            let mut w_pow = SignedInt::ONE;
            for t_m in &todd {
                factor.push(t_m.mul_ref(&Rat::from_signed(w_pow.clone())));
                w_pow = w_pow.mul_ref(&w);
            }
            // Truncated polynomial multiplication mod t^{d+1}.
            let mut next_p = vec![Rat::ZERO; d + 1];
            for i in 0..=d {
                if p_poly[i].is_zero() {
                    continue;
                }
                for j in 0..=(d - i) {
                    if !factor[j].is_zero() {
                        next_p[i + j] = next_p[i + j].add_ref(&p_poly[i].mul_ref(&factor[j]));
                    }
                }
            }
            p_poly = next_p;
        }

        let num_sign = SignedInt::from_i64(i64::from(cone.sign) * neg_one_pow_d);
        let prefactor = Rat::new(num_sign, prod_w);
        let a_val = dot_rat_signed(&projected.vertices[*v_idx].coords, &lambda);

        let u_inv = if q1 > 1 && !vertex_is_int[*v_idx] {
            // U has columns = cone.rays, so transpose(cone.rays) is U.
            let u_mat = transpose_signed(&cone.rays);
            Some(
                int_mat_inv_unimodular(&u_mat)
                    .ok_or_else(|| "unimodular cone unexpectedly non-unimodular".to_string())?,
            )
        } else {
            None
        };

        prepared.push(PreparedCone {
            v_idx: *v_idx,
            prefactor,
            p_todd: p_poly,
            a_val,
            u_inv,
        });
    }

    // 4. Extract exact rational Ehrhart coefficients for each residue class r0 in 0..q1.
    let mut constituents_prime = Vec::with_capacity(q1);
    let mut polar_cancellation_verified = true;

    for r0 in 0..q1 {
        let mut coeffs = vec![Rat::ZERO; d + 1];
        let mut polar_check = vec![Rat::ZERO; d];
        let r0_rat = Rat::from_i64(r0 as i64);

        for (idx, pc) in prepared.iter().enumerate() {
            let b_val = if r0 == 0 {
                Rat::ZERO
            } else if let Some(u_inv) = &pc.u_inv {
                let shift = compute_rational_apex_shift(
                    &projected.vertices[pc.v_idx].coords,
                    r0,
                    &all_cones[idx].1.rays,
                    u_inv,
                );
                dot_rat_signed(&shift, &lambda)
            } else {
                Rat::ZERO
            };

            // Precompute powers a^k / k! for k = 0..=d.
            let mut a_pows = Vec::with_capacity(d + 1);
            let mut ap = Rat::ONE;
            for inv_f in &inv_fact {
                a_pows.push(ap.mul_ref(inv_f));
                ap = ap.mul_ref(&pc.a_val);
            }

            if b_val.is_zero() {
                for k in 0..=d {
                    let term = pc.prefactor.mul_ref(&pc.p_todd[d - k]).mul_ref(&a_pows[k]);
                    if !term.is_zero() {
                        coeffs[k] = coeffs[k].add_ref(&term);
                    }
                }
            } else {
                let mut b_pows = Vec::with_capacity(d + 1);
                let mut bp = Rat::ONE;
                for inv_f in &inv_fact {
                    b_pows.push(bp.mul_ref(inv_f));
                    bp = bp.mul_ref(&b_val);
                }
                for k in 0..=d {
                    if a_pows[k].is_zero() {
                        continue;
                    }
                    let mut inner = Rat::ZERO;
                    for n in k..=d {
                        let t = pc.p_todd[d - n].mul_ref(&b_pows[n - k]);
                        if !t.is_zero() {
                            inner = inner.add_ref(&t);
                        }
                    }
                    let term = pc.prefactor.mul_ref(&a_pows[k]).mul_ref(&inner);
                    if !term.is_zero() {
                        coeffs[k] = coeffs[k].add_ref(&term);
                    }
                }
            }

            // Polar cancellation verification at r = r0: negative powers t^{deg - d} (deg < d) must sum to 0.
            let exp_val = pc.a_val.mul_ref(&r0_rat).add_ref(&b_val);
            let mut e_pows = Vec::with_capacity(d);
            let mut ep = Rat::ONE;
            for inv_f in &inv_fact[..d] {
                e_pows.push(ep.mul_ref(inv_f));
                ep = ep.mul_ref(&exp_val);
            }
            for deg in 0..d {
                let mut inner = Rat::ZERO;
                for n in 0..=deg {
                    let t = pc.p_todd[deg - n].mul_ref(&e_pows[n]);
                    if !t.is_zero() {
                        inner = inner.add_ref(&t);
                    }
                }
                let term = pc.prefactor.mul_ref(&inner);
                if !term.is_zero() {
                    polar_check[deg] = polar_check[deg].add_ref(&term);
                }
            }
        }

        if polar_check.iter().any(|x| !x.is_zero()) {
            polar_cancellation_verified = false;
        }
        constituents_prime.push(coeffs);
    }

    if !polar_cancellation_verified {
        return Err("Brion polar cancellation check failed (non-zero Laurent pole)".to_string());
    }

    // 5. Lift back through affine_denom q0 if q0 > 1.
    let q0 = projected.affine_denom;
    let constituents = if q0 == 1 {
        constituents_prime
    } else {
        let total_p = q0
            .checked_mul(q1)
            .ok_or_else(|| "quasi-polynomial period overflow".to_string())?;
        let mut lifted = vec![vec![Rat::ZERO; d + 1]; total_p];
        let q0_rat = Rat::from_i64(q0 as i64);
        let mut q0_pows = Vec::with_capacity(d + 1);
        let mut qp = Rat::ONE;
        for _ in 0..=d {
            q0_pows.push(qp.clone());
            qp = qp.mul_ref(&q0_rat);
        }
        for (j, cp) in constituents_prime.into_iter().enumerate() {
            let scaled: Vec<Rat> = cp
                .into_iter()
                .enumerate()
                .map(|(k, c)| c.div_ref(&q0_pows[k]))
                .collect();
            lifted[j * q0] = scaled;
        }
        lifted
    };

    let mut poly = EhrhartPoly {
        dim: d,
        period: constituents.len(),
        constituents,
    };
    poly.minimize_period();

    Ok(BarvinokResult {
        poly,
        unimodular_cones_per_orbit: cones_per_orbit,
        total_unimodular_cones,
        polar_cancellation_verified,
    })
}
