use blind_bigint::{BitBudget, Nat, SignedInt};

mod cached;
pub(crate) use cached::CachedPlan;
#[path = "power_eval.rs"]
mod power_eval;
pub use power_eval::{
    MatrixPowerCache, MatrixPowerPlan, PowerPlanEntry, PowerProductEntry, PowerTouch,
};

use crate::d0::budget_bound::check_matrix_power_budget;
use crate::d0::matrix::{combine_cayley_vec, poly_pow_mod_t, scatter_vec, step_mul_vec, NatMatrix};
pub use crate::d0::unipotent::{try_apply_unipotent_power, SparseEdges, UnipotentPlan};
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

pub(crate) fn peel_zero_axes(
    m: usize,
    is_zero: impl Fn(usize, usize) -> bool,
) -> (Vec<bool>, usize) {
    let (mut dead, mut depth) = (vec![false; m], 0usize);
    loop {
        let layer: Vec<usize> = (0..m)
            .filter(|&a| !dead[a] && (0..m).all(|b| dead[b] || is_zero(a, b)))
            .collect();
        if layer.is_empty() {
            return (dead, depth);
        }
        layer.into_iter().for_each(|a| dead[a] = true);
        depth += 1;
    }
}

pub(crate) fn faddeev_leverrier_char_poly(m: &[SignedInt], n: usize) -> Vec<SignedInt> {
    let (mut c, mut b) = (vec![SignedInt::ZERO; n + 1], vec![SignedInt::ZERO; n * n]);
    c[n] = SignedInt::ONE;
    (0..n).for_each(|i| b[i * n + i] = SignedInt::ONE);
    for k in 1..=n {
        let mut mb = vec![SignedInt::ZERO; n * n];
        for r in 0..n {
            for t in 0..n {
                let mrt = &m[r * n + t];
                if mrt.is_zero() {
                    continue;
                }
                for col in 0..n {
                    let btc = &b[t * n + col];
                    if !btc.is_zero() {
                        mb[r * n + col] = mb[r * n + col].add_ref(&mrt.mul_ref(btc));
                    }
                }
            }
        }
        let ck = (0..n)
            .fold(SignedInt::ZERO, |acc, i| acc.add_ref(&mb[i * n + i]))
            .neg_ref()
            .div_exact(k as u64)
            .expect("exact trace");
        c[n - k] = ck.clone();
        if k < n {
            (0..n).for_each(|i| mb[i * n + i] = mb[i * n + i].add_ref(&ck));
            b = mb;
        }
    }
    c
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
