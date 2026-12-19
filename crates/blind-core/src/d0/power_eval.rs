use blind_bigint::{BitBudget, Nat};
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::sync::Arc;

use super::{
    max_entry_bits, should_use_cayley_hamilton, CachedPlan, CayleyHamiltonPlan, PreparedMatrix,
    TransientPeelPlan,
};
use crate::d0::budget_bound::check_matrix_power_budget;
use crate::d0::matrix::{apply_functional_power, combine_cayley_vec, step_mul_vec, NatMatrix};
use crate::d0::scc::try_apply_scc_power;
use crate::d0::unipotent::{try_apply_unipotent_power, UnipotentPlan};
use crate::d0::MatrixHash;
use crate::types::EvalError;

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
            if w.rows >= 2 && *steps >= Nat::from_u64(8) {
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
    let total_bits = steps.bit_len() as usize;
    let mut cur = if steps.bit(0) { step(mat, init)? } else { init };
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
        if steps.bit(bit_idx as u64) {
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
    pub ephemeral: bool,
}

#[derive(Clone, Debug)]
pub struct PowerProductEntry {
    pub id: u64,
    pub matrix: Arc<NatMatrix>,
    pub bytes: usize,
    pub last_used: u64,
    pub ephemeral: bool,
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
        self.eval_power_opt(
            mat,
            x,
            steps,
            budget,
            max_ram_bytes,
            now,
            tracked_bytes,
            true,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn eval_power_opt(
        &mut self,
        mat: &NatMatrix,
        x: &[Nat],
        steps: &Nat,
        budget: &BitBudget,
        max_ram_bytes: usize,
        now: u64,
        tracked_bytes: &mut usize,
        persist: bool,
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
            if persist {
                pe.ephemeral = false;
            }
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
                if persist {
                    pe.ephemeral = false;
                }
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
                    ephemeral: !persist,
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
        let try_mat = plan.unipotent.is_none()
            && mat.rows <= 12
            && (mat.rows <= 4 || steps.bit_len() <= 64)
            && *steps > Nat::from_u64(8);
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
                    ephemeral: !persist,
                };
                self.products.insert(prod_key, entry);
                touches.push(PowerTouch::Product(id, now));
            }
        }
        Ok((out, touches))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn pow_matrix_cached(
        &mut self,
        mat: &NatMatrix,
        steps: &Nat,
        budget: &BitBudget,
        max_ram_bytes: usize,
        now: u64,
        tracked_bytes: &mut usize,
        persist: bool,
    ) -> Result<(NatMatrix, Vec<PowerTouch>), EvalError> {
        let mut touches = Vec::new();
        if steps.is_zero() {
            return Ok((NatMatrix::identity(mat.rows), touches));
        }
        if steps.is_one() || mat.is_identity() {
            return Ok((mat.clone(), touches));
        }
        if mat.is_zero() {
            return Ok((NatMatrix::zeros(mat.rows, mat.cols), touches));
        }
        let prod_key = (mat.hash, steps.clone());
        if let Some(pe) = self.products.get_mut(&prod_key) {
            pe.last_used = now;
            if persist {
                pe.ephemeral = false;
            }
            self.product_hits += 1;
            touches.push(PowerTouch::Product(pe.id, now));
            return Ok(((*pe.matrix).clone(), touches));
        }
        let max_b = max_ram_bytes / 4;
        if max_b < 128 || mat.rows > 32 {
            return Ok((mat.pow(steps, budget)?, touches));
        }
        let mhash = mat.hash;
        let pe = match self.plans.entry(mhash) {
            Entry::Occupied(e) => {
                self.plan_hits += 1;
                let pe = e.into_mut();
                pe.last_used = now;
                if persist {
                    pe.ephemeral = false;
                }
                pe
            }
            Entry::Vacant(e) => {
                self.plan_misses += 1;
                let plan = CachedPlan::new(mat, budget, max_b);
                let bytes = plan.approx_bytes();
                if bytes > max_b {
                    return Ok((mat.pow(steps, budget)?, touches));
                }
                *tracked_bytes += bytes;
                e.insert(PowerPlanEntry {
                    plan,
                    bytes,
                    last_used: now,
                    ephemeral: !persist,
                })
            }
        };
        let prod = match &mut pe.plan {
            CachedPlan::Matrix(plan) => {
                let old_b = pe.bytes;
                let built = plan.pow_matrix(mat, steps, budget, max_b);
                pe.bytes = pe.plan.approx_bytes();
                *tracked_bytes = tracked_bytes.saturating_sub(old_b) + pe.bytes;
                match built? {
                    Some(p) => p,
                    None => mat.pow(steps, budget)?,
                }
            }
            CachedPlan::Periodic(_) => mat.pow(steps, budget)?,
        };
        touches.push(PowerTouch::Plan(mhash, now));
        let bytes = prod.approx_bytes() + core::mem::size_of::<PowerProductEntry>() + 32;
        if bytes <= max_b {
            self.next_product_id = self.next_product_id.wrapping_add(1);
            let id = self.next_product_id;
            *tracked_bytes += bytes;
            self.product_ids.insert(id, prod_key.clone());
            let entry = PowerProductEntry {
                id,
                matrix: Arc::new(prod.clone()),
                bytes,
                last_used: now,
                ephemeral: !persist,
            };
            self.products.insert(prod_key, entry);
            touches.push(PowerTouch::Product(id, now));
        }
        Ok((prod, touches))
    }
}

#[cfg(test)]
mod tests {
    use super::super::apply_cayley_hamilton;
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
