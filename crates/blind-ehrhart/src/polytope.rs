//! Exact zero-float polytope geometry:
//! - Column HNF unimodular lattice projection onto full-dimensional intrinsic `Z^d`
//! - Exact Double Description (Fukuda-Prodon combinatorial adjacency) vertex enumeration
//! - Implicit equality elimination & facet filtering
//! - Exact `GL_d(Z)` vertex-cone symmetry orbit grouping

use std::collections::{BTreeMap, BTreeSet};

use blind_bigint::{Nat, SignedInt};
use rustc_hash::FxHashSet;

use crate::{
    abs_nat, dot_rat_signed, dot_signed, lcm_nat, mat_vec_signed, primitive_vec,
    rat_vec_to_primitive_int, signed_div_exact, transpose_signed, vec_gcd, HPolytope, Rat,
};

/// Bitset supporting arbitrary numbers of inequalities/facets with fast inline ops.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct BitSet {
    words: Vec<u64>,
}

impl BitSet {
    pub(crate) fn new(bits: usize) -> Self {
        Self { words: vec![0u64; bits.div_ceil(64).max(1)] }
    }
    #[inline]
    pub(crate) fn set(&mut self, idx: usize) {
        self.words[idx / 64] |= 1u64 << (idx % 64);
    }
    #[inline]
    pub(crate) fn intersect(&self, other: &Self) -> Self {
        Self { words: self.words.iter().zip(&other.words).map(|(&a, &b)| a & b).collect() }
    }
    #[inline]
    pub(crate) fn intersect_count(&self, other: &Self) -> usize {
        self.words.iter().zip(&other.words).map(|(&a, &b)| (a & b).count_ones() as usize).sum()
    }
    #[inline]
    pub(crate) fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }
    #[inline]
    pub(crate) fn is_superset_of(&self, sub: &Self) -> bool {
        self.words.iter().zip(&sub.words).all(|(&s, &t)| (t & !s) == 0)
    }
}

/// One vertex of the projected full-dimensional polytope `P'`.
#[derive(Clone, Debug)]
pub struct VertexData {
    pub coords: Vec<Rat>,
    pub active_facets: Vec<usize>,
    pub polar_rays: Vec<Vec<SignedInt>>,
}

/// Symmetry orbit of vertices whose tangent cones are `GL_d(Z)`-isomorphic.
#[derive(Clone, Debug)]
pub struct VertexOrbit {
    pub rep: usize,
    pub members: Vec<(usize, Vec<Vec<SignedInt>>)>,
}

/// Full-dimensional projected polytope `P'` in intrinsic lattice `Z^d`.
#[derive(Clone, Debug)]
pub struct ProjectedPolytope {
    pub is_empty: bool,
    pub dim: usize,
    pub affine_denom: usize,
    pub facets_a: Vec<Vec<SignedInt>>,
    pub facets_b: Vec<SignedInt>,
    pub vertices: Vec<VertexData>,
    pub orbits: Vec<VertexOrbit>,
}

impl ProjectedPolytope {
    fn empty() -> Self {
        Self {
            is_empty: true,
            dim: 0,
            affine_denom: 1,
            facets_a: Vec::new(),
            facets_b: Vec::new(),
            vertices: Vec::new(),
            orbits: Vec::new(),
        }
    }
}

// ============================================================================
// Exact rational matrix helpers
// ============================================================================

/// Exact inverse and determinant of a square rational matrix.
pub(crate) fn rat_mat_inv_and_det(mat: &[Vec<Rat>]) -> Option<(Vec<Vec<Rat>>, Rat)> {
    let n = mat.len();
    if n == 0 {
        return Some((Vec::new(), Rat::ONE));
    }
    let mut aug: Vec<Vec<Rat>> = (0..n)
        .map(|i| {
            let mut row = Vec::with_capacity(2 * n);
            row.extend(mat[i].iter().cloned());
            for j in 0..n {
                row.push(if i == j { Rat::ONE } else { Rat::ZERO });
            }
            row
        })
        .collect();

    let mut det = Rat::ONE;
    for col in 0..n {
        let pivot = (col..n).find(|&r| !aug[r][col].is_zero())?;
        if pivot != col {
            aug.swap(pivot, col);
            det = det.neg_ref();
        }
        let piv_val = aug[col][col].clone();
        det = det.mul_ref(&piv_val);
        let inv_piv = piv_val.inv_ref();
        for cell in &mut aug[col][col..] {
            if !cell.is_zero() {
                *cell = cell.mul_ref(&inv_piv);
            }
        }
        for r in 0..n {
            if r == col || aug[r][col].is_zero() {
                continue;
            }
            let factor = aug[r][col].clone();
            for c in col..(2 * n) {
                if !aug[col][c].is_zero() {
                    let sub = factor.mul_ref(&aug[col][c]);
                    aug[r][c] = aug[r][c].sub_ref(&sub);
                }
            }
        }
    }
    Some((aug.into_iter().map(|row| row[n..].to_vec()).collect(), det))
}

/// Exact determinant and adjugate `det * A^{-1}` of a square integer matrix.
pub(crate) fn int_mat_det_and_adj(
    mat: &[Vec<SignedInt>],
) -> Option<(SignedInt, Vec<Vec<SignedInt>>)> {
    let rat_mat: Vec<Vec<Rat>> = mat
        .iter()
        .map(|row| row.iter().map(|x| Rat::from_signed(x.clone())).collect())
        .collect();
    let (inv, det_rat) = rat_mat_inv_and_det(&rat_mat)?;
    let det = det_rat.to_signed()?;
    let adj = inv
        .iter()
        .map(|row| {
            row.iter()
                .map(|x| x.mul_ref(&det_rat).to_signed().expect("adjugate is integer"))
                .collect()
        })
        .collect();
    Some((det, adj))
}

/// Exact integer inverse of a unimodular matrix (`|det| == 1`).
pub(crate) fn int_mat_inv_unimodular(mat: &[Vec<SignedInt>]) -> Option<Vec<Vec<SignedInt>>> {
    let (det, adj) = int_mat_det_and_adj(mat)?;
    if det == SignedInt::ONE {
        Some(adj)
    } else if det == SignedInt::from_i64(-1) {
        Some(adj.into_iter().map(|r| r.into_iter().map(|x| x.neg_ref()).collect()).collect())
    } else {
        None
    }
}

/// Exact reduced row-echelon form returning `(rref_matrix, pivot_cols)`.
fn rat_rref(rows: &[Vec<Rat>], d: usize) -> (Vec<Vec<Rat>>, Vec<usize>) {
    let mut m = rows.to_vec();
    let mut pivot_cols = Vec::new();
    let mut rank = 0;
    for col in 0..d {
        let Some(piv) = (rank..m.len()).find(|&r| !m[r][col].is_zero()) else {
            continue;
        };
        m.swap(rank, piv);
        let inv = m[rank][col].inv_ref();
        for cell in &mut m[rank][col..d] {
            if !cell.is_zero() {
                *cell = cell.mul_ref(&inv);
            }
        }
        for r in 0..m.len() {
            if r == rank || m[r][col].is_zero() {
                continue;
            }
            let f = m[r][col].clone();
            for c in col..d {
                if !m[rank][c].is_zero() {
                    let sub = f.mul_ref(&m[rank][c]);
                    m[r][c] = m[r][c].sub_ref(&sub);
                }
            }
        }
        pivot_cols.push(col);
        rank += 1;
        if rank == m.len() {
            break;
        }
    }
    (m, pivot_cols)
}

pub(crate) fn rat_rows_rank(rows: &[Vec<Rat>]) -> usize {
    if rows.is_empty() {
        return 0;
    }
    rat_rref(rows, rows[0].len()).1.len()
}

pub(crate) fn rat_nullspace_int(rows: &[Vec<Rat>], d: usize) -> Vec<Vec<SignedInt>> {
    let (m, pivot_cols) = rat_rref(rows, d);
    let is_pivot: Vec<bool> = (0..d).map(|c| pivot_cols.contains(&c)).collect();
    let mut basis = Vec::new();
    for free_col in 0..d {
        if is_pivot[free_col] {
            continue;
        }
        let mut vec_r = vec![Rat::ZERO; d];
        vec_r[free_col] = Rat::ONE;
        for (r_idx, &p_col) in pivot_cols.iter().enumerate() {
            vec_r[p_col] = m[r_idx][free_col].neg_ref();
        }
        basis.push(rat_vec_to_primitive_int(&vec_r));
    }
    basis
}

// ============================================================================
// Step 1: Column HNF lattice projection
// ============================================================================

struct HnfProjection {
    is_empty: bool,
    dim: usize,
    affine_denom: usize,
    ineq_a: Vec<Vec<SignedInt>>,
    ineq_b: Vec<SignedInt>,
}

fn eliminate_equalities(hpoly: &HPolytope) -> Result<HnfProjection, String> {
    let d_amb = hpoly.ambient_dim;
    let k = hpoly.eq_a.len();
    if k == 0 {
        return Ok(HnfProjection {
            is_empty: false,
            dim: d_amb,
            affine_denom: 1,
            ineq_a: hpoly.ineq_a.clone(),
            ineq_b: hpoly.ineq_b.clone(),
        });
    }

    let mut h = hpoly.eq_a.clone();
    let mut u: Vec<Vec<SignedInt>> = (0..d_amb)
        .map(|i| {
            let mut row = vec![SignedInt::ZERO; d_amb];
            row[i] = SignedInt::ONE;
            row
        })
        .collect();

    let mut pivot_col = 0usize;
    let mut pivot_rows = Vec::new();
    for row in 0..k {
        if pivot_col >= d_amb {
            break;
        }
        loop {
            let mut best_c = None;
            let mut best_abs = Nat::ZERO;
            let mut nonzero_count = 0usize;
            for (c, val) in h[row].iter().enumerate().skip(pivot_col) {
                if !val.is_zero() {
                    nonzero_count += 1;
                    let a = abs_nat(val);
                    if best_c.is_none() || a < best_abs {
                        best_c = Some(c);
                        best_abs = a;
                    }
                }
            }
            let Some(bc) = best_c else { break };
            if bc != pivot_col {
                for r_vec in &mut h { r_vec.swap(pivot_col, bc); }
                for r_vec in &mut u { r_vec.swap(pivot_col, bc); }
            }
            if h[row][pivot_col].is_negative() {
                for r_vec in &mut h { r_vec[pivot_col] = r_vec[pivot_col].neg_ref(); }
                for r_vec in &mut u { r_vec[pivot_col] = r_vec[pivot_col].neg_ref(); }
            }
            if nonzero_count == 1 {
                pivot_rows.push(row);
                pivot_col += 1;
                break;
            }
            let piv = h[row][pivot_col].clone();
            for c in (pivot_col + 1)..d_amb {
                if h[row][c].is_zero() {
                    continue;
                }
                let q = h[row][c].div_floor(&piv);
                if q.is_zero() {
                    continue;
                }
                for r_vec in &mut h {
                    if !r_vec[pivot_col].is_zero() {
                        let sub = q.mul_ref(&r_vec[pivot_col]);
                        r_vec[c] = r_vec[c].sub_ref(&sub);
                    }
                }
                for r_vec in &mut u {
                    if !r_vec[pivot_col].is_zero() {
                        let sub = q.mul_ref(&r_vec[pivot_col]);
                        r_vec[c] = r_vec[c].sub_ref(&sub);
                    }
                }
            }
        }
    }

    let rank = pivot_col;
    let mut y1 = vec![Rat::ZERO; rank];
    for j in 0..rank {
        let row = pivot_rows[j];
        let mut rhs = Rat::from_signed(hpoly.eq_b[row].clone());
        for t in 0..j {
            if !h[row][t].is_zero() {
                rhs = rhs.sub_ref(&Rat::from_signed(h[row][t].clone()).mul_ref(&y1[t]));
            }
        }
        y1[j] = rhs.div_ref(&Rat::from_signed(h[row][j].clone()));
    }
    for row in 0..k {
        let mut lhs = Rat::ZERO;
        for t in 0..rank {
            if !h[row][t].is_zero() {
                lhs = lhs.add_ref(&Rat::from_signed(h[row][t].clone()).mul_ref(&y1[t]));
            }
        }
        if lhs != Rat::from_signed(hpoly.eq_b[row].clone()) {
            return Ok(HnfProjection {
                is_empty: true, dim: 0, affine_denom: 1, ineq_a: Vec::new(), ineq_b: Vec::new(),
            });
        }
    }

    let mut q0_nat = Nat::ONE;
    for v in &y1 {
        q0_nat = lcm_nat(&q0_nat, &v.den);
    }
    let q0 = q0_nat.to_usize().ok_or_else(|| "affine hull denominator exceeds usize".to_string())?;
    let q0_signed = SignedInt::from_nat(&q0_nat);
    let q0_rat = Rat::from_signed(q0_signed.clone());
    let y1_scaled: Vec<SignedInt> = y1
        .iter()
        .map(|v| v.mul_ref(&q0_rat).to_signed().expect("q0 clears denominators"))
        .collect();

    let mut x0_scaled = vec![SignedInt::ZERO; d_amb];
    for r in 0..d_amb {
        let mut acc = SignedInt::ZERO;
        for t in 0..rank {
            if !u[r][t].is_zero() && !y1_scaled[t].is_zero() {
                acc = acc.add_ref(&u[r][t].mul_ref(&y1_scaled[t]));
            }
        }
        x0_scaled[r] = acc;
    }

    let d = d_amb - rank;
    let mut ineq_a = Vec::with_capacity(hpoly.ineq_a.len());
    let mut ineq_b = Vec::with_capacity(hpoly.ineq_b.len());
    for (row, rhs) in hpoly.ineq_a.iter().zip(&hpoly.ineq_b) {
        let mut new_row = vec![SignedInt::ZERO; d];
        for j in 0..d {
            let mut acc = SignedInt::ZERO;
            for r in 0..d_amb {
                if !row[r].is_zero() && !u[r][rank + j].is_zero() {
                    acc = acc.add_ref(&row[r].mul_ref(&u[r][rank + j]));
                }
            }
            new_row[j] = acc;
        }
        let new_b = rhs.mul_ref(&q0_signed).sub_ref(&dot_signed(row, &x0_scaled));
        ineq_a.push(new_row);
        ineq_b.push(new_b);
    }

    Ok(HnfProjection { is_empty: false, dim: d, affine_denom: q0, ineq_a, ineq_b })
}

enum CleanResult {
    Empty,
    ImplicitEqualities(Vec<(Vec<SignedInt>, SignedInt)>),
    Clean(Vec<Vec<SignedInt>>, Vec<SignedInt>),
}

fn clean_inequalities(a: &[Vec<SignedInt>], b: &[SignedInt]) -> CleanResult {
    let mut by_dir: BTreeMap<Vec<SignedInt>, (Nat, SignedInt)> = BTreeMap::new();
    let mut dir_order: Vec<Vec<SignedInt>> = Vec::new();

    for (row, rhs) in a.iter().zip(b) {
        let g = vec_gcd(row);
        if g.is_zero() {
            if rhs.is_negative() {
                return CleanResult::Empty;
            }
            continue;
        }
        let g_s = SignedInt::from_nat(&g);
        let dir: Vec<SignedInt> = row.iter().map(|x| signed_div_exact(x, &g_s).expect("gcd")).collect();
        let g2 = g.gcd(&abs_nat(rhs));
        let (k_red, _) = g.div_rem(&g2);
        let b_red = signed_div_exact(rhs, &SignedInt::from_nat(&g2)).expect("g2");

        if let Some((old_k, old_b)) = by_dir.get_mut(&dir) {
            if b_red.mul_ref(&SignedInt::from_nat(old_k)) < old_b.mul_ref(&SignedInt::from_nat(&k_red)) {
                *old_k = k_red;
                *old_b = b_red;
            }
        } else {
            dir_order.push(dir.clone());
            by_dir.insert(dir, (k_red, b_red));
        }
    }

    let mut implicit_eqs = Vec::new();
    let mut seen_opp: BTreeSet<Vec<SignedInt>> = BTreeSet::new();
    for dir in &dir_order {
        if seen_opp.contains(dir) {
            continue;
        }
        let neg_dir: Vec<SignedInt> = dir.iter().map(SignedInt::neg_ref).collect();
        if let (Some((k1, b1)), Some((k2, b2))) = (by_dir.get(dir), by_dir.get(&neg_dir)) {
            seen_opp.insert(dir.clone());
            seen_opp.insert(neg_dir);
            let sum = b1.mul_ref(&SignedInt::from_nat(k2)).add_ref(&b2.mul_ref(&SignedInt::from_nat(k1)));
            if sum.is_negative() {
                return CleanResult::Empty;
            }
            if sum.is_zero() {
                let k1_s = SignedInt::from_nat(k1);
                implicit_eqs.push((dir.iter().map(|x| x.mul_ref(&k1_s)).collect(), b1.clone()));
            }
        }
    }
    if !implicit_eqs.is_empty() {
        return CleanResult::ImplicitEqualities(implicit_eqs);
    }

    let mut out_a = Vec::with_capacity(dir_order.len());
    let mut out_b = Vec::with_capacity(dir_order.len());
    for dir in dir_order {
        let (k, rhs) = &by_dir[&dir];
        let k_s = SignedInt::from_nat(k);
        out_a.push(dir.iter().map(|x| x.mul_ref(&k_s)).collect());
        out_b.push(rhs.clone());
    }
    CleanResult::Clean(out_a, out_b)
}

// ============================================================================
// Step 2: Exact Double Description (Fukuda-Prodon)
// ============================================================================

fn enumerate_vertices_dd(
    d: usize,
    a: &[Vec<SignedInt>],
    b: &[SignedInt],
) -> Result<Vec<Vec<Rat>>, String> {
    let m = a.len();
    let dh = d + 1;
    let total_ineqs = m + 1;

    let mut c_rows: Vec<Vec<SignedInt>> = Vec::with_capacity(total_ineqs);
    for i in 0..m {
        let mut r: Vec<SignedInt> = a[i].iter().map(SignedInt::neg_ref).collect();
        r.push(b[i].clone());
        c_rows.push(r);
    }
    let mut h_row = vec![SignedInt::ZERO; dh];
    h_row[d] = SignedInt::ONE;
    c_rows.push(h_row);

    let mut order: Vec<usize> = (0..m).collect();
    order.sort_by_key(|&i| {
        let nnz = c_rows[i].iter().filter(|x| !x.is_zero()).count();
        let max_bits = c_rows[i].iter().map(|x| abs_nat(x).bit_len()).max().unwrap_or(0);
        (nnz, max_bits, i)
    });

    let mut init_rows = vec![m];
    let mut basis_rat: Vec<Vec<Rat>> =
        vec![c_rows[m].iter().map(|x| Rat::from_signed(x.clone())).collect()];
    for &idx in &order {
        if init_rows.len() == dh {
            break;
        }
        let cand: Vec<Rat> = c_rows[idx].iter().map(|x| Rat::from_signed(x.clone())).collect();
        let mut trial = basis_rat.clone();
        trial.push(cand.clone());
        if rat_rows_rank(&trial) > basis_rat.len() {
            basis_rat.push(cand);
            init_rows.push(idx);
        }
    }
    if init_rows.len() < dh {
        return Err("polytope is unbounded (inequalities do not have full rank)".to_string());
    }

    let (inv, _) = rat_mat_inv_and_det(&basis_rat)
        .ok_or_else(|| "DD initial basis unexpectedly singular".to_string())?;
    let mut rays: Vec<Vec<SignedInt>> = Vec::with_capacity(dh);
    let mut zero_sets: Vec<BitSet> = Vec::with_capacity(dh);
    for col in 0..dh {
        let col_vec: Vec<Rat> = inv.iter().take(dh).map(|row| row[col].clone()).collect();
        rays.push(rat_vec_to_primitive_int(&col_vec));
        let mut zs = BitSet::new(total_ineqs);
        for (j, &r_idx) in init_rows.iter().enumerate() {
            if j != col {
                zs.set(r_idx);
            }
        }
        zero_sets.push(zs);
    }

    let init_set: FxHashSet<usize> = init_rows.iter().copied().collect();
    let mut remaining: Vec<usize> = (0..total_ineqs).filter(|i| !init_set.contains(i)).collect();

    while !remaining.is_empty() {
        let mut best_pos = 0usize;
        let mut best_score = usize::MAX;
        let mut best_vals: Vec<SignedInt> = Vec::new();
        for (pos, &r_idx) in remaining.iter().enumerate() {
            let row = &c_rows[r_idx];
            let (mut n_pos, mut n_neg) = (0usize, 0usize);
            let mut vals = Vec::with_capacity(rays.len());
            for ray in &rays {
                let v = dot_signed(row, ray);
                if v.is_positive() { n_pos += 1; } else if v.is_negative() { n_neg += 1; }
                vals.push(v);
            }
            if n_neg == 0 {
                best_pos = pos;
                best_vals = vals;
                break;
            }
            let score = n_pos.saturating_mul(n_neg);
            if score < best_score {
                best_score = score;
                best_pos = pos;
                best_vals = vals;
            }
        }

        let r_idx = remaining.swap_remove(best_pos);
        let (mut pos_idx, mut zero_idx, mut neg_idx) = (Vec::new(), Vec::new(), Vec::new());
        for (k, v) in best_vals.iter().enumerate() {
            if v.is_positive() { pos_idx.push(k); }
            else if v.is_negative() { neg_idx.push(k); }
            else { zero_idx.push(k); }
        }
        if neg_idx.is_empty() {
            for &k in &zero_idx { zero_sets[k].set(r_idx); }
            continue;
        }
        if pos_idx.is_empty() && zero_idx.is_empty() {
            return Ok(Vec::new());
        }

        let num_rays = rays.len();
        let mut next_rays = Vec::with_capacity(pos_idx.len() + zero_idx.len());
        let mut next_zsets = Vec::with_capacity(pos_idx.len() + zero_idx.len());
        for &k in &pos_idx {
            next_rays.push(rays[k].clone());
            next_zsets.push(zero_sets[k].clone());
        }
        for &k in &zero_idx {
            let mut zs = zero_sets[k].clone();
            zs.set(r_idx);
            next_rays.push(rays[k].clone());
            next_zsets.push(zs);
        }
        for &i in &pos_idx {
            for &j in &neg_idx {
                let common = zero_sets[i].intersect(&zero_sets[j]);
                if common.count_ones() + 2 < dh {
                    continue;
                }
                let adjacent = zero_sets
                    .iter()
                    .enumerate()
                    .take(num_rays)
                    .all(|(k, zk)| k == i || k == j || !zk.is_superset_of(&common));
                if adjacent {
                    let (wp, wn) = (&best_vals[i], best_vals[j].neg_ref());
                    let combined: Vec<SignedInt> = (0..dh)
                        .map(|c| wn.mul_ref(&rays[i][c]).add_ref(&wp.mul_ref(&rays[j][c])))
                        .collect();
                    let mut zs = common;
                    zs.set(r_idx);
                    next_rays.push(primitive_vec(&combined));
                    next_zsets.push(zs);
                }
            }
        }
        rays = next_rays;
        zero_sets = next_zsets;
    }

    let mut vertices = Vec::new();
    let mut has_recession = false;
    for ray in &rays {
        let h = &ray[d];
        if h.is_zero() {
            if ray.iter().any(|x| !x.is_zero()) {
                has_recession = true;
            }
        } else {
            vertices.push((0..d).map(|c| Rat::new(ray[c].clone(), h.clone())).collect());
        }
    }
    if vertices.is_empty() {
        return Ok(Vec::new());
    }
    if has_recession {
        return Err("polytope is unbounded (recession ray detected)".to_string());
    }
    Ok(vertices)
}

// ============================================================================
// Step 3: Exact GL_d(Z) Vertex-Cone Symmetry Orbit Grouping
// ============================================================================

struct IsoCtx<'a> {
    d: usize,
    rep: usize,
    target: usize,
    vertices: &'a [VertexData],
    pair_inter: &'a [Vec<usize>],
    sigs: &'a [(usize, Vec<usize>)],
    target_polar: &'a BTreeSet<Vec<SignedInt>>,
}

impl IsoCtx<'_> {
    fn search(
        &self,
        mapped_src: &mut Vec<usize>,
        mapped_dst: &mut Vec<usize>,
        basis_src: &mut Vec<Vec<Rat>>,
        basis_dst: &mut Vec<Vec<Rat>>,
        used_dst: &mut [bool],
        nodes_left: &mut usize,
    ) -> Option<Vec<Vec<SignedInt>>> {
        if *nodes_left == 0 {
            return None;
        }
        *nodes_left -= 1;

        if basis_src.len() == self.d {
            let b_src_mat: Vec<Vec<Rat>> = (0..self.d)
                .map(|r| (0..self.d).map(|c| basis_src[c][r].clone()).collect())
                .collect();
            let (b_src_inv, _) = rat_mat_inv_and_det(&b_src_mat)?;
            let mut m_int = vec![vec![SignedInt::ZERO; self.d]; self.d];
            for r in 0..self.d {
                for c in 0..self.d {
                    let mut acc = Rat::ZERO;
                    for k in 0..self.d {
                        acc = acc.add_ref(&basis_dst[k][r].mul_ref(&b_src_inv[k][c]));
                    }
                    m_int[r][c] = acc.to_signed()?;
                }
            }
            let m_inv = int_mat_inv_unimodular(&m_int)?;
            let m_inv_t = transpose_signed(&m_inv);
            let ok = self.vertices[self.rep]
                .polar_rays
                .iter()
                .all(|g| self.target_polar.contains(&mat_vec_signed(&m_inv_t, g)));
            return ok.then_some(m_int);
        }

        let n = self.vertices.len();
        let cur_rank = basis_src.len();
        let mut best_u = None;
        let mut best_cands: Vec<usize> = Vec::new();

        for u in 0..n {
            if mapped_src.contains(&u) {
                continue;
            }
            let diff_u: Vec<Rat> = (0..self.d)
                .map(|c| self.vertices[u].coords[c].sub_ref(&self.vertices[self.rep].coords[c]))
                .collect();
            let mut trial = basis_src.clone();
            trial.push(diff_u);
            if rat_rows_rank(&trial) <= cur_rank {
                continue;
            }
            let cands: Vec<usize> = (0..n)
                .filter(|&u_dst| {
                    !used_dst[u_dst]
                        && self.sigs[u_dst] == self.sigs[u]
                        && mapped_src
                            .iter()
                            .zip(mapped_dst.iter())
                            .all(|(&s, &t)| self.pair_inter[u][s] == self.pair_inter[u_dst][t])
                })
                .collect();
            if cands.is_empty() {
                return None;
            }
            if best_u.is_none() || cands.len() < best_cands.len() {
                best_u = Some(u);
                best_cands = cands;
                if best_cands.len() == 1 {
                    break;
                }
            }
        }

        let u = best_u?;
        let diff_u: Vec<Rat> = (0..self.d)
            .map(|c| self.vertices[u].coords[c].sub_ref(&self.vertices[self.rep].coords[c]))
            .collect();

        for u_dst in best_cands {
            let diff_dst: Vec<Rat> = (0..self.d)
                .map(|c| self.vertices[u_dst].coords[c].sub_ref(&self.vertices[self.target].coords[c]))
                .collect();
            let mut trial_dst = basis_dst.clone();
            trial_dst.push(diff_dst.clone());
            if rat_rows_rank(&trial_dst) <= cur_rank {
                continue;
            }
            mapped_src.push(u);
            mapped_dst.push(u_dst);
            basis_src.push(diff_u.clone());
            basis_dst.push(diff_dst);
            used_dst[u_dst] = true;
            if let Some(ans) = self.search(mapped_src, mapped_dst, basis_src, basis_dst, used_dst, nodes_left) {
                return Some(ans);
            }
            used_dst[u_dst] = false;
            basis_dst.pop();
            basis_src.pop();
            mapped_dst.pop();
            mapped_src.pop();
        }
        None
    }
}

fn group_vertex_orbits(d: usize, vertices: &[VertexData], num_facets: usize) -> Vec<VertexOrbit> {
    let n = vertices.len();
    if n == 0 {
        return Vec::new();
    }
    let identity: Vec<Vec<SignedInt>> = (0..d)
        .map(|i| {
            let mut row = vec![SignedInt::ZERO; d];
            row[i] = SignedInt::ONE;
            row
        })
        .collect();
    if d == 0 || n == 1 {
        return vec![VertexOrbit { rep: 0, members: vec![(0, identity)] }];
    }

    let zsets: Vec<BitSet> = vertices
        .iter()
        .map(|v| {
            let mut bs = BitSet::new(num_facets);
            for &f in &v.active_facets { bs.set(f); }
            bs
        })
        .collect();
    let mut pair_inter = vec![vec![0usize; n]; n];
    for i in 0..n {
        pair_inter[i][i] = vertices[i].active_facets.len();
        for j in (i + 1)..n {
            let c = zsets[i].intersect_count(&zsets[j]);
            pair_inter[i][j] = c;
            pair_inter[j][i] = c;
        }
    }
    let sigs: Vec<(usize, Vec<usize>)> = (0..n)
        .map(|i| {
            let mut hist = pair_inter[i].clone();
            hist.sort_unstable();
            (vertices[i].active_facets.len(), hist)
        })
        .collect();
    let polar_sets: Vec<BTreeSet<Vec<SignedInt>>> =
        vertices.iter().map(|v| v.polar_rays.iter().cloned().collect()).collect();

    let mut orbits: Vec<VertexOrbit> = Vec::new();
    for v_idx in 0..n {
        let mut matched = false;
        for orbit in &mut orbits {
            if sigs[orbit.rep] != sigs[v_idx] {
                continue;
            }
            let ctx = IsoCtx {
                d, rep: orbit.rep, target: v_idx, vertices,
                pair_inter: &pair_inter, sigs: &sigs, target_polar: &polar_sets[v_idx],
            };
            let mut used = vec![false; n];
            used[v_idx] = true;
            let mut nodes = 400usize;
            if let Some(m_mat) = ctx.search(
                &mut vec![orbit.rep], &mut vec![v_idx],
                &mut Vec::with_capacity(d), &mut Vec::with_capacity(d),
                &mut used, &mut nodes,
            ) {
                orbit.members.push((v_idx, m_mat));
                matched = true;
                break;
            }
        }
        if !matched {
            orbits.push(VertexOrbit { rep: v_idx, members: vec![(v_idx, identity.clone())] });
        }
    }
    orbits
}

// ============================================================================
// Top-level projection & analysis pipeline
// ============================================================================

/// Project an H-representation polytope onto its full-dimensional intrinsic lattice `Z^d`,
/// enumerate all exact rational vertices & active facet cones, and group symmetry orbits.
pub fn project_and_analyze(hpoly: &HPolytope) -> Result<ProjectedPolytope, String> {
    let mut cur = hpoly.clone();
    let mut total_affine_denom = 1usize;

    loop {
        let proj = eliminate_equalities(&cur)?;
        if proj.is_empty {
            return Ok(ProjectedPolytope::empty());
        }
        total_affine_denom = total_affine_denom
            .checked_mul(proj.affine_denom)
            .ok_or_else(|| "affine denominator overflow".to_string())?;

        if proj.dim == 0 {
            if !proj.ineq_b.iter().all(|b| !b.is_negative()) {
                return Ok(ProjectedPolytope::empty());
            }
            return Ok(ProjectedPolytope {
                is_empty: false,
                dim: 0,
                affine_denom: total_affine_denom,
                facets_a: Vec::new(),
                facets_b: Vec::new(),
                vertices: vec![VertexData {
                    coords: Vec::new(), active_facets: Vec::new(), polar_rays: Vec::new(),
                }],
                orbits: vec![VertexOrbit { rep: 0, members: vec![(0, Vec::new())] }],
            });
        }

        let (clean_a, clean_b) = match clean_inequalities(&proj.ineq_a, &proj.ineq_b) {
            CleanResult::Empty => return Ok(ProjectedPolytope::empty()),
            CleanResult::ImplicitEqualities(eqs) => {
                cur = HPolytope {
                    ambient_dim: proj.dim,
                    ineq_a: proj.ineq_a,
                    ineq_b: proj.ineq_b,
                    eq_a: eqs.iter().map(|(r, _)| r.clone()).collect(),
                    eq_b: eqs.iter().map(|(_, rhs)| rhs.clone()).collect(),
                };
                continue;
            }
            CleanResult::Clean(ca, cb) => (ca, cb),
        };

        let d = proj.dim;
        let raw_vertices = enumerate_vertices_dd(d, &clean_a, &clean_b)?;
        if raw_vertices.is_empty() {
            return Ok(ProjectedPolytope::empty());
        }

        let diffs: Vec<Vec<Rat>> = raw_vertices[1..]
            .iter()
            .map(|v| (0..d).map(|c| v[c].sub_ref(&raw_vertices[0][c])).collect())
            .collect();
        if rat_rows_rank(&diffs) < d {
            let normals = rat_nullspace_int(&diffs, d);
            let mut eq_a = Vec::with_capacity(normals.len());
            let mut eq_b = Vec::with_capacity(normals.len());
            for n_vec in normals {
                let rhs_rat = dot_rat_signed(&raw_vertices[0], &n_vec);
                let den_s = SignedInt::from_nat(&rhs_rat.den);
                eq_a.push(n_vec.iter().map(|x| x.mul_ref(&den_s)).collect());
                eq_b.push(rhs_rat.num);
            }
            cur = HPolytope { ambient_dim: d, ineq_a: clean_a, ineq_b: clean_b, eq_a, eq_b };
            continue;
        }

        let mut facets_a = Vec::new();
        let mut facets_b = Vec::new();
        let mut facets_prim = Vec::new();
        let mut tight_per_facet: Vec<Vec<usize>> = Vec::new();
        for (row, rhs) in clean_a.iter().zip(&clean_b) {
            let rhs_rat = Rat::from_signed(rhs.clone());
            let tight: Vec<usize> = raw_vertices
                .iter()
                .enumerate()
                .filter(|(_, v)| dot_rat_signed(v, row) == rhs_rat)
                .map(|(vi, _)| vi)
                .collect();
            if tight.len() < d {
                continue;
            }
            let f_diffs: Vec<Vec<Rat>> = tight[1..]
                .iter()
                .map(|&vi| (0..d).map(|c| raw_vertices[vi][c].sub_ref(&raw_vertices[tight[0]][c])).collect())
                .collect();
            if rat_rows_rank(&f_diffs) == d - 1 {
                facets_prim.push(primitive_vec(row));
                facets_a.push(row.clone());
                facets_b.push(rhs.clone());
                tight_per_facet.push(tight);
            }
        }

        let mut active_per_vert: Vec<Vec<usize>> = vec![Vec::new(); raw_vertices.len()];
        for (f_idx, tight) in tight_per_facet.iter().enumerate() {
            for &v_idx in tight { active_per_vert[v_idx].push(f_idx); }
        }
        let vertices: Vec<VertexData> = raw_vertices
            .into_iter()
            .zip(active_per_vert)
            .map(|(coords, active_facets)| {
                let polar_rays = active_facets.iter().map(|&f| facets_prim[f].clone()).collect();
                VertexData { coords, active_facets, polar_rays }
            })
            .collect();
        let orbits = group_vertex_orbits(d, &vertices, facets_a.len());

        return Ok(ProjectedPolytope {
            is_empty: false, dim: d, affine_denom: total_affine_denom,
            facets_a, facets_b, vertices, orbits,
        });
    }
}
