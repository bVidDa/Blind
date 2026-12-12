use blind_bigint::{BitBudget, Nat, SignedInt};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::sync::Arc;

mod cached;
pub(crate) use cached::CachedPlan;

use crate::d0::budget_bound::check_matrix_power_budget;
use crate::d0::matrix::{
    apply_functional_power, combine_cayley_vec, faddeev_leverrier_char_poly, peel_zero_axes,
    poly_pow_mod_t, scatter_vec, step_mul_vec, NatMatrix,
};
use crate::d0::scc::try_apply_scc_power;
pub use crate::d0::unipotent::{try_apply_unipotent_power, SparseEdges, UnipotentPlan};
use crate::d0::MatrixHash;
use crate::types::EvalError;

/// Active-coordinate reduction stripping variables whose row AND column are all zero.
#[derive(Clone, Debug)]
pub struct PreparedMatrix {
    pub full_width: usize,
    pub active_map: Vec<usize>,
    pub core: NatMatrix,
}

impl PreparedMatrix {
    #[must_use]
    pub fn from_matrix(mat: &NatMatrix) -> Option<Self> {
        let n = mat.rows;
        if n == 0 || n != mat.cols {
            return None;
        }
        let active_map: Vec<usize> = (0..n)
            .filter(|&i| (0..n).any(|c| !mat.get(i, c).is_zero() || !mat.get(c, i).is_zero()))
            .collect();
        if active_map.len() == n {
            return None;
        }
        let core = if active_map.is_empty() {
            NatMatrix::zeros(0, 0)
        } else {
            mat.submatrix(&active_map)
        };
        Some(Self {
            full_width: n,
            active_map,
            core,
        })
    }

    pub fn apply_with<F>(&self, x: &[Nat], eval_core: F) -> Result<Vec<Nat>, EvalError>
    where
        F: FnOnce(&NatMatrix, &[Nat]) -> Result<Vec<Nat>, EvalError>,
    {
        if self.active_map.is_empty() {
            return Ok(vec![Nat::ZERO; self.full_width]);
        }
        let sub_x: Vec<Nat> = self.active_map.iter().map(|&i| x[i].clone()).collect();
        Ok(scatter_vec(
            self.full_width,
            &self.active_map,
            eval_core(&self.core, &sub_x)?,
        ))
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>() + self.active_map.capacity() * 8 + self.core.approx_bytes()
    }
}

/// Cached transient prefix (`M^{row_depth}[alive, :]`) and sink suffix (`M_alive^{col_depth}[:, core]`).
#[derive(Clone, Debug)]
pub struct TransientPeelPlan {
    pub width: usize,
    pub row_depth: usize,
    pub alive: Vec<usize>,
    pub prefix_mat: Option<NatMatrix>,
    pub sub_alive: Option<NatMatrix>,
    pub col_depth: usize,
    pub core: Vec<usize>,
    pub suffix_mat: Option<NatMatrix>,
    pub core_mat: NatMatrix,
}

impl TransientPeelPlan {
    #[must_use]
    pub fn detect(mat: &NatMatrix, budget: &BitBudget, build_mats: bool) -> Option<Self> {
        let n = mat.rows;
        if n == 0 || n != mat.cols {
            return None;
        }
        let (perm_zero, row_depth) = peel_zero_axes(n, |r, c| mat.get(r, c).is_zero());
        let alive: Vec<usize> = (0..n).filter(|&i| !perm_zero[i]).collect();
        let prefix_mat = (build_mats && !alive.is_empty() && row_depth > 0)
            .then(|| {
                let seed = mat.submatrix_rows(&alive);
                (1..row_depth).try_fold(seed, |a, _| a.mul_mat(mat, budget).ok())
            })
            .flatten();
        let sub_alive = (!alive.is_empty()).then(|| {
            if row_depth > 0 {
                mat.submatrix(&alive)
            } else {
                mat.clone()
            }
        });
        let (dead_col, col_depth) = match sub_alive {
            Some(ref sa) => peel_zero_axes(alive.len(), |c, r| sa.get(r, c).is_zero()),
            None => (Vec::new(), 0),
        };
        if !alive.is_empty() && row_depth == 0 && col_depth == 0 {
            return None;
        }
        let core: Vec<usize> = (0..alive.len()).filter(|&i| !dead_col[i]).collect();
        let (suffix_mat, core_mat) = match sub_alive {
            Some(ref sa) if !core.is_empty() && col_depth > 0 => {
                let sm = build_mats
                    .then(|| {
                        let seed = sa.submatrix_cols(&core);
                        (1..col_depth).try_fold(seed, |a, _| sa.mul_mat(&a, budget).ok())
                    })
                    .flatten();
                (sm, sa.submatrix(&core))
            }
            Some(ref sa) if !core.is_empty() => (None, sa.clone()),
            _ => (None, NatMatrix::zeros(0, 0)),
        };
        Some(Self {
            width: n,
            row_depth,
            alive,
            prefix_mat,
            sub_alive,
            col_depth,
            core,
            suffix_mat,
            core_mat,
        })
    }

    pub fn apply_with<F>(
        &self,
        orig: &NatMatrix,
        x: &[Nat],
        steps: &Nat,
        budget: &BitBudget,
        eval_core: F,
    ) -> Result<Option<Vec<Nat>>, EvalError>
    where
        F: FnOnce(&NatMatrix, &[Nat], &Nat) -> Result<Vec<Nat>, EvalError>,
    {
        if let Some(t) = steps.to_u64().filter(|&t| t < self.row_depth as u64) {
            return (t <= 64)
                .then(|| step_mul_vec(orig, x, t as usize, budget))
                .transpose();
        }
        if self.alive.is_empty() {
            return Ok(Some(vec![Nat::ZERO; self.width]));
        }
        let alive_x = if self.row_depth == 0 {
            x.to_vec()
        } else if let Some(ref pm) = self.prefix_mat {
            pm.mul_vec(x, budget)?
        } else {
            let cur = step_mul_vec(orig, x, self.row_depth, budget)?;
            self.alive.iter().map(|&i| cur[i].clone()).collect()
        };
        let rem = steps.sub_u64_checked(self.row_depth as u64).unwrap();
        if rem.is_zero() {
            return Ok(Some(scatter_vec(self.width, &self.alive, alive_x)));
        }
        let sub_a = self.sub_alive.as_ref().unwrap_or(orig);
        let alive_res = if self.col_depth == 0 {
            eval_core(&self.core_mat, &alive_x, &rem)?
        } else if let Some(t) = rem.to_u64().filter(|&t| t < self.col_depth as u64) {
            let s = (t <= 64)
                .then(|| step_mul_vec(sub_a, &alive_x, t as usize, budget))
                .transpose()?;
            return Ok(s.map(|v| scatter_vec(self.width, &self.alive, v)));
        } else if self.core.is_empty() {
            vec![Nat::ZERO; self.alive.len()]
        } else {
            let cs = rem.sub_u64_checked(self.col_depth as u64).unwrap();
            let cx: Vec<Nat> = self.core.iter().map(|&i| alive_x[i].clone()).collect();
            let cres = if cs.is_zero() {
                cx
            } else {
                eval_core(&self.core_mat, &cx, &cs)?
            };
            if let Some(ref sm) = self.suffix_mat {
                sm.mul_vec(&cres, budget)?
            } else {
                let sv = scatter_vec(self.alive.len(), &self.core, cres);
                step_mul_vec(sub_a, &sv, self.col_depth, budget)?
            }
        };
        Ok(Some(scatter_vec(self.width, &self.alive, alive_res)))
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let m = |o: &Option<NatMatrix>| o.as_ref().map_or(0, NatMatrix::approx_bytes);
        core::mem::size_of::<Self>()
            + (self.alive.capacity() + self.core.capacity()) * 8
            + (m(&self.prefix_mat) + m(&self.sub_alive) + m(&self.suffix_mat))
            + self.core_mat.approx_bytes()
    }
}

#[inline]
pub(crate) fn max_entry_bits(mat: &NatMatrix) -> u64 {
    mat.data.iter().map(Nat::bit_len).max().unwrap_or(0)
}

#[must_use]
pub fn should_use_cayley_hamilton(n: usize, steps: &Nat, max_entry_bits: u64) -> bool {
    if !(2..=16).contains(&n) {
        return false;
    }
    if n <= 4 {
        return *steps > Nat::from_u64(4);
    }
    if n * (max_entry_bits as usize) > 16_384 {
        return false;
    }
    let thresh = if n <= 6 {
        64
    } else if max_entry_bits > 8 {
        512
    } else {
        2048
    };
    *steps >= Nat::from_u64(thresh)
}

fn signed_div_exact(num: &SignedInt, den: &SignedInt) -> Option<SignedInt> {
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some(SignedInt::ZERO);
    }
    let q = num.div_floor(den);
    (q.mul_ref(den) == *num).then_some(q)
}

fn solve_annihilating_deg(
    basis: &[Vec<SignedInt>],
    target: &[SignedInt],
) -> Option<Vec<SignedInt>> {
    let (d, len) = (basis.len(), target.len());
    let mut pivots: Vec<(usize, Vec<SignedInt>)> = Vec::with_capacity(d);
    for i in 0..len {
        let mut row = Vec::with_capacity(d + 1);
        for b in basis {
            row.push(b[i].clone());
        }
        row.push(target[i].clone());
        for (p_col, p_row) in &pivots {
            if !row[*p_col].is_zero() {
                let pv = &p_row[*p_col];
                let factor = row[*p_col].clone();
                for c in 0..=d {
                    row[c] = row[c].mul_ref(pv).sub_ref(&p_row[c].mul_ref(&factor));
                }
            }
        }
        if let Some(new_col) = (0..d).find(|&c| !row[c].is_zero()) {
            pivots.push((new_col, row));
            if pivots.len() == d {
                break;
            }
        } else if !row[d].is_zero() {
            return None;
        }
    }
    let mut a = vec![SignedInt::ZERO; d];
    for (p_col, p_row) in pivots.iter().rev() {
        let mut rhs = p_row[d].clone();
        for c in 0..d {
            if c != *p_col && !p_row[c].is_zero() && !a[c].is_zero() {
                rhs = rhs.sub_ref(&p_row[c].mul_ref(&a[c]));
            }
        }
        a[*p_col] = signed_div_exact(&rhs, &p_row[*p_col])?;
    }
    for i in 0..len {
        let mut lhs = SignedInt::ZERO;
        for (j, aj) in a.iter().enumerate() {
            if !aj.is_zero() && !basis[j][i].is_zero() {
                lhs = lhs.add_ref(&aj.mul_ref(&basis[j][i]));
            }
        }
        if lhs != target[i] {
            return None;
        }
    }
    let mut poly: Vec<SignedInt> = a.into_iter().map(|v| v.neg_ref()).collect();
    poly.push(SignedInt::ONE);
    Some(poly)
}

/// Search for a low-degree monic integer annihilating polynomial (`deg in 2..=max_deg`)
/// on active cores of width `5..=16` before falling back to full degree-`n` Faddeev-LeVerrier.
#[must_use]
pub fn try_low_degree_min_poly(mat: &NatMatrix, max_deg: usize) -> Option<Vec<SignedInt>> {
    let n = mat.rows;
    let cap = max_deg.min(n.saturating_sub(1));
    if n < 5 || n != mat.cols || cap < 2 {
        return None;
    }
    let local_budget = BitBudget {
        max_value_bits: Some(4096),
        max_matrix_bits: 1 << 20,
        ..BitBudget::default()
    };
    let to_signed =
        |m: &NatMatrix| -> Vec<SignedInt> { m.data.iter().map(SignedInt::from_nat).collect() };
    let mut basis = Vec::with_capacity(cap);
    basis.push(to_signed(&NatMatrix::identity(n)));
    basis.push(to_signed(mat));
    let mut cur = mat.clone();
    for d in 2..=cap {
        cur = cur.mul_mat(mat, &local_budget).ok()?;
        let target = to_signed(&cur);
        if let Some(poly) = solve_annihilating_deg(&basis, &target) {
            return Some(poly);
        }
        if d < cap {
            basis.push(target);
        }
    }
    None
}

/// Cached Cayley-Hamilton / minimal annihilating polynomial and binary poly-doubling ladder (`2 <= dim <= 16`).
#[derive(Clone, Debug)]
pub struct CayleyHamiltonPlan {
    pub n: usize,
    pub char_poly: Vec<SignedInt>,
    pub poly_ladder: Vec<Vec<SignedInt>>,
    pub mat_basis: Vec<NatMatrix>,
}

impl CayleyHamiltonPlan {
    #[must_use]
    pub fn new(mat: &NatMatrix) -> Self {
        let dim = mat.rows;
        debug_assert!((2..=16).contains(&dim) && dim == mat.cols);
        let (deg, char_poly) = if dim >= 5 {
            if let Some(min_poly) = try_low_degree_min_poly(mat, 4) {
                (min_poly.len() - 1, min_poly)
            } else {
                let m: Vec<SignedInt> = mat.data.iter().map(SignedInt::from_nat).collect();
                (dim, faddeev_leverrier_char_poly(&m, dim))
            }
        } else {
            let m: Vec<SignedInt> = mat.data.iter().map(SignedInt::from_nat).collect();
            (dim, faddeev_leverrier_char_poly(&m, dim))
        };
        let mut t_poly = vec![SignedInt::ZERO; deg];
        t_poly[1] = SignedInt::ONE;
        Self {
            n: deg,
            char_poly,
            poly_ladder: vec![t_poly],
            mat_basis: Vec::new(),
        }
    }

    pub fn coeffs_for(
        &mut self,
        steps: &Nat,
        budget: &BitBudget,
    ) -> Result<Vec<SignedInt>, EvalError> {
        if self.poly_ladder.is_empty() {
            let mut t_poly = vec![SignedInt::ZERO; self.n];
            t_poly[1] = SignedInt::ONE;
            self.poly_ladder.push(t_poly);
        }
        poly_pow_mod_t(
            steps,
            &self.char_poly,
            self.n,
            &mut self.poly_ladder,
            budget,
        )
    }

    pub fn materialize(
        &mut self,
        mat: &NatMatrix,
        steps: &Nat,
        budget: &BitBudget,
    ) -> Result<NatMatrix, EvalError> {
        let coeffs = self.coeffs_for(steps, budget)?;
        let (dim, deg) = (mat.rows, self.n);
        if self.mat_basis.is_empty() {
            self.mat_basis.push(NatMatrix::identity(dim));
            self.mat_basis.push(mat.clone());
            for k in 2..deg {
                self.mat_basis
                    .push(mat.mul_mat(&self.mat_basis[k - 1], budget)?);
            }
        }
        let (mut out, mut total_bits) = (vec![Nat::ZERO; dim * dim], 0u64);
        for (cell, dst) in out.iter_mut().enumerate() {
            let sum = (0..deg).fold(SignedInt::ZERO, |acc, k| {
                let b = &self.mat_basis[k].data[cell];
                if !coeffs[k].is_zero() && !b.is_zero() {
                    acc.add_ref(&coeffs[k].mul_ref(&SignedInt::from_nat(b)))
                } else {
                    acc
                }
            });
            let nat = sum
                .to_nat()
                .expect("Cayley-Hamilton matrix power must be nonnegative");
            budget.check_value_bits(nat.bit_len())?;
            total_bits = total_bits.saturating_add(nat.bit_len());
            *dst = nat;
        }
        budget.check_matrix_bits(total_bits)?;
        Ok(NatMatrix::from_dense(dim, dim, out))
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let sb = |s: &SignedInt| match s {
            SignedInt::Small(_) => core::mem::size_of::<SignedInt>(),
            SignedInt::Big(b) => {
                core::mem::size_of::<SignedInt>() + 32 + (b.bits().div_ceil(8) as usize).max(8)
            }
        };
        let mb: usize = self
            .mat_basis
            .iter()
            .skip(2)
            .map(NatMatrix::approx_bytes)
            .sum();
        core::mem::size_of::<Self>()
            + self.char_poly.iter().map(sb).sum::<usize>()
            + self.poly_ladder.iter().flatten().map(sb).sum::<usize>()
            + mb
    }
}

pub fn apply_cayley_hamilton(
    mat: &NatMatrix,
    x: &[Nat],
    steps: &Nat,
    budget: &BitBudget,
) -> Result<Vec<Nat>, EvalError> {
    check_matrix_power_budget(mat, x, steps, budget)?;
    let mut plan = CayleyHamiltonPlan::new(mat);
    let coeffs = plan.coeffs_for(steps, budget)?;
    combine_cayley_vec(mat, x, steps, &coeffs, budget)
}

/// Per-matrix power plan retaining structural reductions, CH ladder, and binary doubling ladder.
#[derive(Clone, Debug)]
pub struct MatrixPowerPlan {
    pub prepared: Option<PreparedMatrix>,
    pub transient: Option<TransientPeelPlan>,
    pub unipotent: Option<UnipotentPlan>,
    pub ch: Option<CayleyHamiltonPlan>,
    pub doubling_ladder: Vec<Arc<NatMatrix>>,
}

impl MatrixPowerPlan {
    #[must_use]
    pub fn new(mat: &NatMatrix, budget: &BitBudget, max_plan_bytes: usize) -> Self {
        let prepared = PreparedMatrix::from_matrix(mat);
        let work = prepared.as_ref().map_or(mat, |p| &p.core);
        let detected = UnipotentPlan::detect(work);
        let is_jordan = detected.is_some();
        let mut unipotent = detected.filter(|u| u.scalar.is_one());
        if let Some(ref mut u) = unipotent {
            u.build_powers(budget, max_plan_bytes / 2);
        }
        let transient = (!is_jordan && work.as_functional_graph().is_none())
            .then(|| TransientPeelPlan::detect(work, budget, true))
            .flatten();
        Self {
            prepared,
            transient,
            unipotent,
            ch: None,
            doubling_ladder: Vec::new(),
        }
    }

    pub fn apply_vec(
        &mut self,
        mat: &NatMatrix,
        x: &[Nat],
        steps: &Nat,
        budget: &BitBudget,
        max_b: usize,
    ) -> Result<Vec<Nat>, EvalError> {
        let Self {
            prepared,
            transient,
            unipotent,
            ch,
            doubling_ladder,
        } = self;
        let mut eval_work = |w: &NatMatrix, wx: &[Nat]| -> Result<Vec<Nat>, EvalError> {
            if let Some(ref u) = unipotent {
                return u.apply_vec(wx, steps, budget);
            }
            if !w.data.is_empty() && !w.get(0, 0).is_zero() && !w.get(0, 0).is_one() {
                if let Some(res) = try_apply_unipotent_power(w, wx, steps, budget)? {
                    return Ok(res);
                }
            }
            if let Some(edges) = w.as_functional_graph() {
                return apply_functional_power(&edges, wx, steps, budget);
            }
            // Peeling zero rows/columns removes only zero eigenvalues. If
            // every core diagonal entry is positive, its trace is at least
            // its dimension. A spectrum of unit roots could then contain
            // only ones, so the period >= 2 probe cannot succeed.
            if steps.bit_len() > 24
                && w.rows <= 12
                && !transient.as_ref().is_some_and(|t| {
                    let core = &t.core_mat;
                    (0..core.rows).all(|i| !core.get(i, i).is_zero())
                })
            {
                if let Some(res) =
                    crate::l0::rational_spectrum::try_eval_cyclotomic_power(w, wx, steps, budget)?
                {
                    return Ok(res);
                }
            }
            check_matrix_power_budget(w, wx, steps, budget)?;
            if let Some(ref tp) = transient {
                if let Some(res) = tp.apply_with(w, wx, steps, budget, |c, cx, cs| {
                    c.apply_power(cx, cs, budget)
                })? {
                    return Ok(res);
                }
            }
            if w.rows > 4 && *steps >= Nat::from_u64(8) {
                if let Some(scc_res) = try_apply_scc_power(w, wx, steps, budget)? {
                    return Ok(scc_res);
                }
            }
            if should_use_cayley_hamilton(w.rows, steps, max_entry_bits(w)) {
                let coeffs = ch
                    .get_or_insert_with(|| CayleyHamiltonPlan::new(w))
                    .coeffs_for(steps, budget)?;
                return combine_cayley_vec(w, wx, steps, &coeffs, budget);
            }
            if !doubling_ladder.is_empty() || (w.rows <= 32 && steps.bit_len() > 4) {
                return fold_ladder(
                    doubling_ladder,
                    w,
                    steps,
                    budget,
                    max_b,
                    wx.to_vec(),
                    |m, v| m.mul_vec(&v, budget),
                );
            }
            w.apply_binary_power_vec(wx, steps, budget)
        };
        match prepared {
            Some(prep) => prep.apply_with(x, |cm, sx| eval_work(cm, sx)),
            None => eval_work(mat, x),
        }
    }

    pub fn pow_matrix(
        &mut self,
        mat: &NatMatrix,
        steps: &Nat,
        budget: &BitBudget,
        max_b: usize,
    ) -> Result<Option<NatMatrix>, EvalError> {
        let work = self.prepared.as_ref().map_or(mat, |p| &p.core);
        let uni_work = !work.data.is_empty()
            && !work.get(0, 0).is_zero()
            && !work.get(0, 0).is_one()
            && UnipotentPlan::detect(work).is_some();
        let uni_core = self
            .transient
            .as_ref()
            .is_some_and(|t| UnipotentPlan::detect(&t.core_mat).is_some());
        if self.unipotent.is_some() || uni_work || uni_core {
            return Ok(None);
        }
        let n = mat.rows;
        if (2..=16).contains(&n) && should_use_cayley_hamilton(n, steps, max_entry_bits(mat)) {
            return self
                .ch
                .get_or_insert_with(|| CayleyHamiltonPlan::new(mat))
                .materialize(mat, steps, budget)
                .map(Some);
        }
        if steps.bit_len() <= 1 || steps.bit_len() > 64 || n > 32 {
            return Ok(None);
        }
        fold_ladder(
            &mut self.doubling_ladder,
            mat,
            steps,
            budget,
            max_b,
            None,
            |m, acc: Option<NatMatrix>| {
                Ok(Some(match acc {
                    None => m.clone(),
                    Some(a) => m.mul_mat(&a, budget)?,
                }))
            },
        )
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let (p, t) = (&self.prepared, &self.transient);
        let (u, c) = (&self.unipotent, &self.ch);
        let b = p.as_ref().map_or(0, PreparedMatrix::approx_bytes)
            + t.as_ref().map_or(0, TransientPeelPlan::approx_bytes)
            + u.as_ref().map_or(0, UnipotentPlan::approx_bytes)
            + c.as_ref().map_or(0, CayleyHamiltonPlan::approx_bytes);
        core::mem::size_of::<Self>()
            + b
            + self
                .doubling_ladder
                .iter()
                .map(|m| m.approx_bytes())
                .sum::<usize>()
    }
}

fn fold_ladder<T: Clone>(
    ladder: &mut Vec<Arc<NatMatrix>>,
    mat: &NatMatrix,
    steps: &Nat,
    budget: &BitBudget,
    max_b: usize,
    init: T,
    mut step: impl FnMut(&NatMatrix, T) -> Result<T, EvalError>,
) -> Result<T, EvalError> {
    let (bytes, total_bits) = (steps.to_le_bytes(), steps.bit_len() as usize);
    let mut cur = if (bytes[0] & 1) == 1 {
        step(mat, init)?
    } else {
        init
    };
    let mut prev = Arc::new(mat.clone());
    let mut lb: usize = ladder.iter().map(|m| m.approx_bytes()).sum();
    for bit_idx in 1..total_bits {
        let slot = bit_idx - 1;
        let cp = if slot < ladder.len() {
            Arc::clone(&ladder[slot])
        } else {
            let next = Arc::new(prev.mul_mat(&prev, budget)?);
            let b = next.approx_bytes();
            if lb + b <= max_b && slot == ladder.len() {
                lb += b;
                ladder.push(Arc::clone(&next));
            }
            next
        };
        if ((bytes[bit_idx / 8] >> (bit_idx % 8)) & 1) == 1 {
            cur = step(&cp, cur)?;
        }
        prev = cp;
    }
    Ok(cur)
}

#[derive(Clone, Debug)]
pub struct PowerPlanEntry<P = MatrixPowerPlan> {
    pub plan: P,
    pub bytes: usize,
    pub last_used: u64,
}

#[derive(Clone, Debug)]
pub struct PowerProductEntry {
    pub id: u64,
    pub matrix: Arc<NatMatrix>,
    pub bytes: usize,
    pub last_used: u64,
}
#[derive(Clone, Copy, Debug)]
pub enum PowerTouch {
    Plan(MatrixHash, u64),
    Product(u64, u64),
}

/// Cache of `MatrixPowerPlan`s and materialized `(MatrixHash, steps) -> Arc<NatMatrix>` products.
#[derive(Debug, Default)]
pub struct MatrixPowerCache {
    pub(crate) plans: FxHashMap<MatrixHash, PowerPlanEntry<CachedPlan>>,
    pub(crate) products: FxHashMap<(MatrixHash, Nat), PowerProductEntry>,
    pub(crate) product_ids: FxHashMap<u64, (MatrixHash, Nat)>,
    next_product_id: u64,
    pub plan_hits: u64,
    pub plan_misses: u64,
    pub product_hits: u64,
    pub product_misses: u64,
}

impl MatrixPowerCache {
    pub fn remove_plan(&mut self, h: &MatrixHash) -> usize {
        self.plans.remove(h).map_or(0, |e| e.bytes)
    }
    pub fn remove_product_by_id(&mut self, id: u64) -> usize {
        self.product_ids
            .remove(&id)
            .map_or(0, |k| self.products.remove(&k).map_or(0, |e| e.bytes))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn eval_power(
        &mut self,
        mat: &NatMatrix,
        x: &[Nat],
        steps: &Nat,
        budget: &BitBudget,
        max_ram_bytes: usize,
        now: u64,
        tracked_bytes: &mut usize,
    ) -> Result<(Vec<Nat>, Vec<PowerTouch>), EvalError> {
        let mut touches = Vec::new();
        if steps.is_zero() || mat.is_identity() {
            return Ok((x.to_vec(), touches));
        }
        if steps.is_one() {
            return Ok((mat.mul_vec(x, budget)?, touches));
        }
        if mat.is_zero() {
            return Ok((vec![Nat::ZERO; mat.rows], touches));
        }
        if let Some(t) = steps
            .to_u64()
            .filter(|&t| t <= 8 || (t <= 32 && mat.rows >= 16))
        {
            return Ok((step_mul_vec(mat, x, t as usize, budget)?, touches));
        }
        let prod_key = (mat.hash, steps.clone());
        if let Some(pe) = self.products.get_mut(&prod_key) {
            pe.last_used = now;
            self.product_hits += 1;
            touches.push(PowerTouch::Product(pe.id, now));
            return Ok((pe.matrix.mul_vec(x, budget)?, touches));
        }
        if let Some(edges) = mat.as_functional_graph() {
            return Ok((apply_functional_power(&edges, x, steps, budget)?, touches));
        }
        let max_b = max_ram_bytes / 4;
        if max_b < 128 {
            return Ok((mat.apply_power(x, steps, budget)?, touches));
        }
        let mhash = mat.hash;
        let pe = match self.plans.entry(mhash) {
            Entry::Occupied(e) => {
                self.plan_hits += 1;
                let pe = e.into_mut();
                if matches!(&pe.plan, CachedPlan::Matrix(plan) if plan.unipotent.is_none()) {
                    check_matrix_power_budget(mat, x, steps, budget)?;
                }
                pe.last_used = now;
                pe
            }
            Entry::Vacant(e) => {
                check_matrix_power_budget(mat, x, steps, budget)?;
                self.plan_misses += 1;
                let plan = CachedPlan::new(mat, budget, max_b);
                let bytes = plan.approx_bytes();
                if bytes > max_b {
                    return Ok((mat.apply_power(x, steps, budget)?, touches));
                }
                *tracked_bytes += bytes;
                e.insert(PowerPlanEntry {
                    plan,
                    bytes,
                    last_used: now,
                })
            }
        };
        if matches!(&pe.plan, CachedPlan::Periodic(_)) {
            let out = pe.eval_periodic(mat, x, steps, budget, max_b, tracked_bytes)?;
            touches.push(PowerTouch::Plan(mhash, now));
            return Ok((out, touches));
        }
        let CachedPlan::Matrix(plan) = &mut pe.plan else {
            unreachable!()
        };
        let old_b = pe.bytes;
        let try_mat = plan.unipotent.is_none() && mat.rows <= 16 && *steps > Nat::from_u64(8);
        let mut mat_prod = None;
        if try_mat {
            self.product_misses += 1;
            mat_prod = plan.pow_matrix(mat, steps, budget, max_b).ok().flatten();
        }
        let out = match mat_prod {
            Some(ref p) => p.mul_vec(x, budget),
            None => plan.apply_vec(mat, x, steps, budget, max_b),
        };
        // Even a failed multiplication can leave a newly extended ladder.
        pe.bytes = pe.plan.approx_bytes();
        *tracked_bytes = tracked_bytes.saturating_sub(old_b) + pe.bytes;
        let out = out?;
        touches.push(PowerTouch::Plan(mhash, now));
        if let Some(prod) = mat_prod {
            let bytes = prod.approx_bytes() + core::mem::size_of::<PowerProductEntry>() + 32;
            if bytes <= max_b {
                self.next_product_id = self.next_product_id.wrapping_add(1);
                let id = self.next_product_id;
                *tracked_bytes += bytes;
                self.product_ids.insert(id, prod_key.clone());
                let matrix = Arc::new(prod);
                let entry = PowerProductEntry {
                    id,
                    matrix,
                    bytes,
                    last_used: now,
                };
                self.products.insert(prod_key, entry);
                touches.push(PowerTouch::Product(id, now));
            }
        }
        Ok((out, touches))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn nv(vals: &[u64]) -> Vec<Nat> {
        vals.iter().copied().map(Nat::from_u64).collect()
    }
    fn ev(c: &mut MatrixPowerCache, m: &NatMatrix, x: &[Nat], s: &Nat, ts: u64) -> Vec<Nat> {
        let mut tr = 0;
        c.eval_power(m, x, s, &BitBudget::default(), 1 << 20, ts, &mut tr)
            .unwrap()
            .0
    }

    #[test]
    fn cayley_hamilton_n5_to_16_matches_binary_power() {
        let budget = BitBudget::default();
        for n in 5usize..=16 {
            let mut d = vec![0u64; n * n];
            for i in 0..n {
                (d[((i + 1) % n) * n + i], d[i * n + i]) = (1, 1);
            }
            (d[0], d[n - 1], d[n * (n - 1)]) = (2, 1, 1);
            let mat = NatMatrix::from_dense(n, n, nv(&d));
            let x0: Vec<Nat> = (1..=n as u64).map(Nat::from_u64).collect();
            for t in [0u64, 1, 3, n as u64 - 1, n as u64, 19, 128] {
                let s = Nat::from_u64(t);
                let got = apply_cayley_hamilton(&mat, &x0, &s, &budget).unwrap();
                assert_eq!(got, mat.apply_binary_power_vec(&x0, &s, &budget).unwrap());
            }
        }
    }

    #[test]
    fn prepared_and_transient_prefix_peeling_parity() {
        let budget = BitBudget::default();
        let mut d = vec![0u64; 100];
        for i in [20, 32, 33, 34, 44, 45, 53, 55, 63, 76, 97] {
            d[i] = 1;
        }
        (d[20], d[32], d[63], d[97]) = (2, 3, 2, 4);
        let mat = NatMatrix::from_dense(10, 10, nv(&d));
        let prep = PreparedMatrix::from_matrix(&mat).unwrap();
        assert_eq!(prep.active_map, vec![0, 2, 3, 4, 5, 6, 7, 9]);
        let tp = TransientPeelPlan::detect(&prep.core, &budget, true).unwrap();
        assert_eq!((tp.row_depth, tp.col_depth), (2, 3));
        assert!(tp.prefix_mat.is_some() && tp.suffix_mat.is_some());
        let x0 = nv(&[3, 99, 5, 1, 2, 4, 7, 8, 42, 6]);
        let mut cache = MatrixPowerCache::default();
        for t in [0u64, 1, 2, 3, 4, 5, 6, 17, 64] {
            let s = Nat::from_u64(t);
            let exp = mat.apply_binary_power_vec(&x0, &s, &budget).unwrap();
            assert_eq!(mat.apply_power(&x0, &s, &budget).unwrap(), exp);
            assert_eq!(ev(&mut cache, &mat, &x0, &s, t + 1), exp);
        }
    }

    #[test]
    fn power_cache_warm_hits_on_fib_and_scc_12var() {
        let budget = BitBudget::default();
        let mut cache = MatrixPowerCache::default();
        let fib = NatMatrix::from_dense(2, 2, nv(&[1, 1, 1, 0]));
        let (xf, t200) = (nv(&[1, 1]), Nat::from_u64(200));
        let r1 = ev(&mut cache, &fib, &xf, &t200, 1);
        let r2 = ev(&mut cache, &fib, &xf, &t200, 2);
        assert_eq!(r1, r2);
        assert_eq!(r1, fib.apply_binary_power_vec(&xf, &t200, &budget).unwrap());
        assert!(cache.product_hits >= 1);
        let mut scc_d = vec![0u64; 144];
        for blk in 0..3 {
            let b = blk * 4;
            for j in 0..4 {
                scc_d[(b + (j + 1) % 4) * 12 + (b + j)] = 1;
            }
            if blk < 2 {
                scc_d[(b + 4) * 12 + (b + 3)] = 1;
            }
        }
        let scc = NatMatrix::from_dense(12, 12, nv(&scc_d));
        let mut xs = vec![Nat::ZERO; 12];
        (xs[0], xs[4], xs[8]) = (Nat::from_u64(2), Nat::ONE, Nat::from_u64(3));
        let t1e9 = Nat::from_u64(1_000_000_000);
        let s1 = ev(&mut cache, &scc, &xs, &t1e9, 3);
        let hb = cache.product_hits;
        let s2 = ev(&mut cache, &scc, &xs, &t1e9, 4);
        assert_eq!((&s1, cache.product_hits), (&s2, hb + 1));
        assert_eq!(s1, scc.apply_binary_power_vec(&xs, &t1e9, &budget).unwrap());
    }

    #[test]
    fn low_degree_minimal_poly_width_8_to_12_matches_binary_power() {
        let budget = BitBudget::default();
        // 1. 8x8 block-diagonal of 4 Fibonacci blocks -> minimal poly deg 2 (t^2 - t - 1).
        let mut d8 = vec![0u64; 64];
        for blk in 0..4 {
            let b = blk * 2;
            (d8[b * 8 + b], d8[b * 8 + b + 1], d8[(b + 1) * 8 + b]) = (1, 1, 1);
        }
        let m8 = NatMatrix::from_dense(8, 8, nv(&d8));
        let mut plan8 = CayleyHamiltonPlan::new(&m8);
        assert_eq!(plan8.n, 2);
        let x8: Vec<Nat> = (1..=8).map(Nat::from_u64).collect();
        for t in [0u64, 1, 2, 15, 64] {
            let s = Nat::from_u64(t);
            let exp = m8.apply_binary_power_vec(&x8, &s, &budget).unwrap();
            assert_eq!(apply_cayley_hamilton(&m8, &x8, &s, &budget).unwrap(), exp);
            if t >= 2 {
                let pm = plan8.materialize(&m8, &s, &budget).unwrap();
                assert_eq!(pm.mul_vec(&x8, &budget).unwrap(), exp);
            }
        }

        // 2. 9x9 block-diagonal of 3 Tribonacci blocks -> minimal poly deg 3 (t^3 - t^2 - t - 1).
        let mut d9 = vec![0u64; 81];
        for blk in 0..3 {
            let b = blk * 3;
            d9[b * 9 + b] = 1;
            d9[b * 9 + b + 1] = 1;
            d9[b * 9 + b + 2] = 1;
            d9[(b + 1) * 9 + b] = 1;
            d9[(b + 2) * 9 + b + 1] = 1;
        }
        let m9 = NatMatrix::from_dense(9, 9, nv(&d9));
        let plan9 = CayleyHamiltonPlan::new(&m9);
        assert_eq!(plan9.n, 3);
        let x9: Vec<Nat> = (1..=9).map(Nat::from_u64).collect();
        let s30 = Nat::from_u64(30);
        assert_eq!(
            apply_cayley_hamilton(&m9, &x9, &s30, &budget).unwrap(),
            m9.apply_binary_power_vec(&x9, &s30, &budget).unwrap()
        );

        // 3. 12x12 direct sum of Fib (t^2-t-1) + Pell (t^2-2t-1) blocks -> minimal poly deg 4.
        let mut d12 = vec![0u64; 144];
        for blk in 0..6 {
            let b = blk * 2;
            d12[b * 12 + b] = if blk % 2 == 0 { 1 } else { 2 };
            d12[b * 12 + b + 1] = 1;
            d12[(b + 1) * 12 + b] = 1;
        }
        let m12 = NatMatrix::from_dense(12, 12, nv(&d12));
        let mut plan12 = CayleyHamiltonPlan::new(&m12);
        assert_eq!(plan12.n, 4);
        let x12: Vec<Nat> = (1..=12).map(Nat::from_u64).collect();
        let exp12 = m12.apply_binary_power_vec(&x12, &s30, &budget).unwrap();
        assert_eq!(
            apply_cayley_hamilton(&m12, &x12, &s30, &budget).unwrap(),
            exp12
        );
        let mat12 = plan12.materialize(&m12, &s30, &budget).unwrap();
        assert_eq!(mat12.mul_vec(&x12, &budget).unwrap(), exp12);
    }
}
