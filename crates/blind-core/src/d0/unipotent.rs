use blind_bigint::{BitBudget, Nat};

use crate::d0::matrix::{u128_bit_len, NatMatrix};
use crate::types::EvalError;

type Res<T> = Result<T, EvalError>;

/// Row-major sparse non-zero off-diagonal entries `(row, col, coeff)`.
#[derive(Clone, Debug)]
pub enum SparseEdges {
    U64(Vec<(u32, u32, u64)>),
    Nat(Vec<(u32, u32, Nat)>),
}

/// Exact repeated-root Jordan binomial solver: `M = rI + N` with `r >= 1` and nilpotent `N`
/// (`N^{d+1} = 0`, `d < width`). Classical unipotent matrices are the `scalar == 1` special case.
#[derive(Clone, Debug)]
pub struct UnipotentPlan {
    pub width: usize,
    pub degree: usize,
    pub scalar: Nat,
    pub nilpotent: NatMatrix,
    pub powers: Vec<NatMatrix>,
    pub active_rows: Vec<u32>,
    pub active_sources: Vec<u32>,
    pub edges: SparseEdges,
}

impl UnipotentPlan {
    #[must_use]
    pub fn from_parts(width: usize, degree: usize, nilpotent: NatMatrix) -> Self {
        Self::from_parts_with_scalar(width, degree, Nat::ONE, nilpotent)
    }

    #[must_use]
    pub fn from_parts_with_scalar(
        width: usize,
        degree: usize,
        scalar: Nat,
        nilpotent: NatMatrix,
    ) -> Self {
        let all_u64 = nilpotent.data.iter().all(|v| v.to_u64().is_some());
        let (mut active_rows, mut active_sources) = (Vec::new(), Vec::new());
        let mut edges = match all_u64 {
            true => SparseEdges::U64(Vec::new()),
            false => SparseEdges::Nat(Vec::new()),
        };
        for (i, v) in nilpotent.data.iter().enumerate() {
            if v.is_zero() {
                continue;
            }
            let (r, c) = ((i / width) as u32, (i % width) as u32);
            if active_rows.last() != Some(&r) {
                active_rows.push(r);
            }
            active_sources.push(c);
            match &mut edges {
                SparseEdges::U64(e) => e.push((r, c, v.to_u64().unwrap())),
                SparseEdges::Nat(e) => e.push((r, c, v.clone())),
            }
        }
        active_sources.sort_unstable();
        active_sources.dedup();
        Self {
            width,
            degree,
            scalar,
            nilpotent,
            powers: Vec::new(),
            active_rows,
            active_sources,
            edges,
        }
    }

    #[must_use]
    pub fn detect(mat: &NatMatrix) -> Option<Self> {
        let n = mat.rows;
        if n == 0 || n != mat.cols {
            return None;
        }
        let scalar = mat.get(0, 0);
        if scalar.is_zero() || (1..n).any(|i| mat.get(i, i) != scalar) {
            return None;
        }
        let (mut adj, mut indeg) = (vec![Vec::new(); n], vec![0usize; n]);
        for (i, v) in mat.data.iter().enumerate() {
            let (r, c) = (i / n, i % n);
            if r != c && !v.is_zero() {
                adj[c].push(r);
                indeg[r] += 1;
            }
        }
        let mut q: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
        let (mut dist, mut head, mut max_d) = (vec![0usize; n], 0usize, 0usize);
        while let Some(&c) = q.get(head) {
            head += 1;
            max_d = max_d.max(dist[c]);
            for &r in &adj[c] {
                dist[r] = dist[r].max(dist[c] + 1);
                indeg[r] -= 1;
                if indeg[r] == 0 {
                    q.push(r);
                }
            }
        }
        if head != n {
            return None;
        }
        let mut nd = mat.data.clone();
        (0..n).for_each(|i| nd[i * n + i] = Nat::ZERO);
        Some(Self::from_parts_with_scalar(
            n,
            max_d,
            scalar.clone(),
            NatMatrix::from_dense(n, n, nd),
        ))
    }

    pub fn build_powers(&mut self, b: &BitBudget, max_bytes: usize) {
        let mut used = self.nilpotent.approx_bytes();
        if self.degree == 0 || !self.powers.is_empty() || used > max_bytes {
            return;
        }
        self.powers.push(self.nilpotent.clone());
        while self.powers.len() < self.degree {
            match self.powers.last().unwrap().mul_mat(&self.nilpotent, b) {
                Ok(nxt) if used + nxt.approx_bytes() <= max_bytes => {
                    used += nxt.approx_bytes();
                    self.powers.push(nxt);
                }
                _ => break,
            }
        }
    }

    fn mul_n(&self, cur: &[Nat], next: &mut [Nat], b: &BitBudget) -> Res<bool> {
        let mut nz = false;
        match &self.edges {
            SparseEdges::U64(es) => {
                for row in es.chunk_by(|a, b| a.0 == b.0) {
                    let v = mul_row_u64(row, cur, b)?;
                    nz |= !v.is_zero();
                    next[row[0].0 as usize] = v;
                }
            }
            SparseEdges::Nat(es) => {
                for row in es.chunk_by(|a, b| a.0 == b.0) {
                    let mut acc = Nat::ZERO;
                    for (_, c, cf) in row {
                        add_prod(&mut acc, cf, &cur[*c as usize], b)?;
                    }
                    nz |= !acc.is_zero();
                    next[row[0].0 as usize] = acc;
                }
            }
        }
        Ok(nz)
    }

    pub fn apply_vec(&self, x: &[Nat], steps: &Nat, b: &BitBudget) -> Res<Vec<Nat>> {
        if steps.is_zero() {
            return Ok(x.to_vec());
        }
        if !self.scalar.is_one() {
            return self.apply_vec_scaled(x, steps, b);
        }
        if self.degree == 0 {
            return Ok(x.to_vec());
        }
        for v in x {
            b.check_value_bits(v.bit_len())?;
        }
        if self.active_sources.iter().all(|&c| x[c as usize].is_zero()) {
            return Ok(x.to_vec());
        }
        let d = self.degree;
        let max_k = steps.to_u64().map_or(d, |t| (t as usize).min(d));
        let (mut out, mut cur, mut next) = (x.to_vec(), x.to_vec(), vec![Nat::ZERO; self.width]);
        let mut binom = Nat::ONE;
        let mut factor = steps.clone();
        for k in 1..=max_k {
            if !self.mul_n(&cur, &mut next, b)? {
                break;
            }
            step_binomial_in_place(steps, k, &mut factor, &mut binom, b)?;
            for &r in &self.active_rows {
                add_prod(&mut out[r as usize], &binom, &next[r as usize], b)?;
            }
            if k < max_k {
                core::mem::swap(&mut cur, &mut next);
                if k == 1 {
                    next.fill(Nat::ZERO);
                }
            }
        }
        Ok(out)
    }

    fn apply_vec_scaled(&self, x: &[Nat], steps: &Nat, b: &BitBudget) -> Res<Vec<Nat>> {
        if x.iter().all(Nat::is_zero) {
            return Ok(vec![Nat::ZERO; self.width]);
        }
        for v in x {
            b.check_value_bits(v.bit_len())?;
        }
        match steps.to_u64() {
            Some(t) => b.check_pow_bits(self.scalar.bit_len(), t)?,
            None => {
                let _ = self.scalar.pow_nat_budget(steps, b)?;
            }
        }
        if self.degree == 0 || self.active_sources.iter().all(|&c| x[c as usize].is_zero()) {
            let rt = self.scalar.pow_nat_budget(steps, b)?;
            let mut out = Vec::with_capacity(self.width);
            for v in x {
                out.push(v.checked_mul_budget(&rt, b)?);
            }
            return Ok(out);
        }
        let max_k = steps
            .to_u64()
            .map_or(self.degree, |t| (t as usize).min(self.degree));
        let mut n_vecs: Vec<Vec<Nat>> = Vec::with_capacity(max_k + 1);
        n_vecs.push(x.to_vec());
        for _ in 1..=max_k {
            let mut next = vec![Nat::ZERO; self.width];
            if !self.mul_n(n_vecs.last().unwrap(), &mut next, b)? {
                break;
            }
            n_vecs.push(next);
        }
        let m = n_vecs.len() - 1;
        let mut r_pows: Vec<Nat> = Vec::with_capacity(m + 1);
        r_pows.push(Nat::ONE);
        for _ in 1..=m {
            let nxt = r_pows.last().unwrap().checked_mul_budget(&self.scalar, b)?;
            r_pows.push(nxt);
        }
        let base_exp = steps.sub_u64_checked(m as u64).expect("steps >= m");
        let r_base = self.scalar.pow_nat_budget(&base_exp, b)?;

        let mut acc = vec![Nat::ZERO; self.width];
        let mut binom = Nat::ONE;
        let mut factor = steps.clone();
        for (k, vk) in n_vecs.iter().enumerate() {
            if k > 0 {
                step_binomial_in_place(steps, k, &mut factor, &mut binom, b)?;
            }
            let weight = binom.checked_mul_budget(&r_pows[m - k], b)?;
            if k == 0 {
                for (dst, v) in acc.iter_mut().zip(vk.iter()) {
                    add_prod(dst, &weight, v, b)?;
                }
            } else {
                for &r in &self.active_rows {
                    add_prod(&mut acc[r as usize], &weight, &vk[r as usize], b)?;
                }
            }
        }
        if !r_base.is_one() {
            for v in &mut acc {
                if !v.is_zero() {
                    *v = v.checked_mul_budget(&r_base, b)?;
                }
            }
        }
        Ok(acc)
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let pb: usize = self.powers.iter().map(NatMatrix::approx_bytes).sum();
        let eb = match &self.edges {
            SparseEdges::U64(e) => e.capacity() * 16,
            SparseEdges::Nat(e) => {
                e.capacity() * 32 + e.iter().map(|(_, _, v)| v.heap_bytes()).sum::<usize>()
            }
        };
        let meta = (self.active_rows.capacity() + self.active_sources.capacity()) * 4;
        core::mem::size_of::<Self>()
            + self.scalar.heap_bytes()
            + self.nilpotent.approx_bytes()
            + pb
            + eb
            + meta
    }
}

#[inline]
pub(super) fn add_prod(acc: &mut Nat, a: &Nat, b: &Nat, budget: &BitBudget) -> Res<()> {
    if !a.is_zero() && !b.is_zero() {
        if let Some(bv) = b.to_u64() {
            let min_bits = a
                .bit_len()
                .saturating_add((64 - bv.leading_zeros()) as u64)
                .saturating_sub(1);
            budget.check_value_bits(min_bits)?;
            acc.add_mul_u64_assign(a, bv);
        } else if let Some(av) = a.to_u64() {
            let min_bits = b
                .bit_len()
                .saturating_add((64 - av.leading_zeros()) as u64)
                .saturating_sub(1);
            budget.check_value_bits(min_bits)?;
            acc.add_mul_u64_assign(b, av);
        } else {
            acc.add_assign_val(a.checked_mul_budget(b, budget)?);
        }
        budget.check_value_bits(acc.bit_len())?;
    }
    Ok(())
}

fn mul_row_u64(row: &[(u32, u32, u64)], cur: &[Nat], b: &BitBudget) -> Res<Nat> {
    let mut acc: u128 = 0;
    for &(_, c, cf) in row {
        let xv = cur[c as usize].to_u64();
        if let Some(s) = xv.and_then(|x| acc.checked_add(cf as u128 * x as u128)) {
            acc = s;
            continue;
        }
        return row.iter().try_fold(Nat::ZERO, |mut ex, &(_, col, c2)| {
            add_prod(&mut ex, &cur[col as usize], &Nat::from_u64(c2), b)?;
            Ok(ex)
        });
    }
    if acc > 0 {
        b.check_value_bits(u128_bit_len(acc))?;
    }
    Ok(Nat::from_u128(acc))
}

#[inline]
fn check_binomial_budget(s: &Nat, k: usize, b: &BitBudget) -> Res<()> {
    if let Some(lim) = b.max_value_bits {
        if s.bit_len().saturating_mul(k as u64) > lim {
            let ke = s.sub_u64_checked(k as u64).unwrap_or(Nat::ZERO);
            let ke = ke.to_u64().map_or(k as u64, |r| r.min(k as u64));
            if ke >= 1 {
                let qb = s.div_rem_u64(ke).0.bit_len();
                if qb >= 2 {
                    b.check_value_bits(ke.saturating_mul(qb - 1).saturating_add(1))?;
                }
            }
        }
    }
    Ok(())
}

pub(super) fn step_binomial_in_place(
    s: &Nat,
    k: usize,
    factor: &mut Nat,
    binom: &mut Nat,
    b: &BitBudget,
) -> Res<()> {
    if k == 1 {
        b.check_value_bits(s.bit_len())?;
        *binom = s.clone();
        return Ok(());
    }
    check_binomial_budget(s, k, b)?;
    factor.sub_u64_assign(1);
    binom.mul_assign_ref(factor);
    binom.div_u64_assign(k as u64);
    b.check_value_bits(binom.bit_len())?;
    Ok(())
}

pub fn try_apply_unipotent_power(
    m: &NatMatrix,
    x: &[Nat],
    s: &Nat,
    b: &BitBudget,
) -> Res<Option<Vec<Nat>>> {
    UnipotentPlan::detect(m)
        .map(|p| p.apply_vec(x, s, b))
        .transpose()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unipotent_12var_and_bigint_parity() {
        let (b, mut d, n) = (BitBudget::default(), vec![Nat::ZERO; 144], Nat::from_u64);
        (0..12).for_each(|i| d[i * 12 + i] = Nat::ONE);
        (0..11).for_each(|i| d[(i + 1) * 12 + i] = n((i as u64 % 3) + 1));
        (0..10).for_each(|i| d[(i + 2) * 12 + i] = Nat::ONE);
        let mat = NatMatrix::from_dense(12, 12, d);
        let x0: Vec<Nat> = (1..=12).map(n).collect();
        let plan = UnipotentPlan::detect(&mat).unwrap();
        assert_eq!((plan.width, plan.degree), (12, 11));
        assert!(matches!(plan.edges, SparseEdges::U64(_)));
        for t in [1u64, 2, 10] {
            let exp = mat.apply_binary_power_vec(&x0, &n(t), &b).unwrap();
            assert_eq!(plan.apply_vec(&x0, &n(t), &b).unwrap(), exp);
            assert_eq!(mat.apply_power(&x0, &n(t), &b).unwrap(), exp);
        }
        let p2 = |k| n(2).pow_u64_budget(k, &b).unwrap();
        let (t96, t512) = (p2(96).add_u64(19), p2(512).add_u64(7));
        let r96 = plan.apply_vec(&x0, &t96, &b).unwrap();
        let r512 = plan.apply_vec(&x0, &t512, &b).unwrap();
        let c2 = t96.mul_ref(&t96.sub_u64_checked(1).unwrap()).div_rem_u64(2);
        let t5 = t96.mul_ref(&n(5));
        let exp2 = n(3).add_ref(&t5).add_ref(&c2.0.mul_ref(&n(2)));
        assert_eq!((&r96[0], &r96[1]), (&Nat::ONE, &t96.add_u64(2)));
        assert_eq!((&r96[2], &r512[0]), (&exp2, &Nat::ONE));
        assert_eq!(&r512[1], &t512.add_u64(2));
        assert!(r512[11].bit_len() > 5000);
        let tight = BitBudget {
            max_value_bits: Some(1024),
            ..b
        };
        assert!(plan.apply_vec(&x0, &t512, &tight).is_err());

        let (big, mut bd) = (Nat::from_u128(u64::MAX as u128 + 99), vec![Nat::ZERO; 16]);
        (0..4).for_each(|i| bd[i * 4 + i] = Nat::ONE);
        (bd[4], bd[9], bd[14]) = (big.clone(), n(3), big);
        let (bmat, bx) = (NatMatrix::from_dense(4, 4, bd), [2, 5, 7, 11].map(n));
        let bplan = UnipotentPlan::detect(&bmat).unwrap();
        assert!(matches!(bplan.edges, SparseEdges::Nat(_)));
        let exp = bmat.apply_binary_power_vec(&bx, &n(10), &b).unwrap();
        assert_eq!(bplan.apply_vec(&bx, &n(10), &b).unwrap(), exp);

        // Warm timing on exact compare_a3 `unipotent_12var_T2p96` / `T2p512` 11x11 Jordan core
        let mut jd = vec![Nat::ZERO; 121];
        for i in 0..11 {
            jd[i * 11 + i] = Nat::ONE;
            if i + 1 < 11 {
                jd[(i + 1) * 11 + i] = Nat::ONE;
            }
        }
        let jplan = UnipotentPlan::detect(&NatMatrix::from_dense(11, 11, jd)).unwrap();
        let jx = vec![Nat::ONE; 11];
        let iters = 500u32;
        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            let out = jplan.apply_vec(&jx, &t96, &b).unwrap();
            std::hint::black_box(out);
        }
        let us96 = t0.elapsed().as_nanos() as u64 / (u64::from(iters) * 1000);
        let t1 = std::time::Instant::now();
        for _ in 0..iters {
            let out = jplan.apply_vec(&jx, &t512, &b).unwrap();
            std::hint::black_box(out);
        }
        let us512 = t1.elapsed().as_nanos() as u64 / (u64::from(iters) * 1000);
        eprintln!("[wave19-bigint] unipotent_12var_T2p96={us96}us, T2p512={us512}us");
    }

    #[test]
    fn repeated_root_jordan_r2_r3_and_budget_enforcement() {
        let (b, n) = (BitBudget::default(), Nat::from_u64);
        for r in [2u64, 3u64] {
            let mut d = vec![Nat::ZERO; 36];
            for i in 0..6 {
                d[i * 6 + i] = n(r);
                if i + 1 < 6 {
                    d[(i + 1) * 6 + i] = n((i as u64 % 2) + 1);
                }
                if i + 2 < 6 {
                    d[(i + 2) * 6 + i] = Nat::ONE;
                }
            }
            let mat = NatMatrix::from_dense(6, 6, d);
            let plan = UnipotentPlan::detect(&mat).expect("must detect rI + N");
            assert_eq!((plan.width, plan.degree, &plan.scalar), (6, 5, &n(r)));
            let x0: Vec<Nat> = (1..=6).map(n).collect();
            for t in [0u64, 1, 2, 3, 5, 10, 25] {
                let st = n(t);
                let exp = mat.apply_binary_power_vec(&x0, &st, &b).unwrap();
                assert_eq!(plan.apply_vec(&x0, &st, &b).unwrap(), exp);
                assert_eq!(mat.apply_power(&x0, &st, &b).unwrap(), exp);
            }
            // Active-source-zero vector scales cleanly as r^T * x.
            let x_sink = vec![Nat::ZERO, Nat::ZERO, Nat::ZERO, Nat::ZERO, Nat::ZERO, n(7)];
            let exp_sink = mat.apply_binary_power_vec(&x_sink, &n(20), &b).unwrap();
            assert_eq!(plan.apply_vec(&x_sink, &n(20), &b).unwrap(), exp_sink);
            // Zero vector stays zero even under tight budget.
            let tight = BitBudget {
                max_value_bits: Some(64),
                ..b
            };
            assert_eq!(
                plan.apply_vec(&vec![Nat::ZERO; 6], &n(200), &tight)
                    .unwrap(),
                vec![Nat::ZERO; 6]
            );
            // Tight budget rejects r^T before allocating (both u64 and huge BigInt T).
            assert!(plan.apply_vec(&x0, &n(200), &tight).is_err());
            let huge_t = n(2).pow_u64_budget(96, &b).unwrap();
            assert!(plan.apply_vec(&x0, &huge_t, &b).is_err());
        }
        // MatrixPowerCache parity on (2I + N)^T.
        let mut d4 = vec![Nat::ZERO; 16];
        (0..4).for_each(|i| d4[i * 4 + i] = n(2));
        (d4[4], d4[9], d4[14]) = (Nat::ONE, n(3), Nat::ONE);
        let m4 = NatMatrix::from_dense(4, 4, d4);
        let x4 = [1, 2, 3, 4].map(n);
        let mut cache = crate::d0::power::MatrixPowerCache::default();
        let mut tracked = 0;
        let got = cache
            .eval_power(&m4, &x4, &n(30), &b, 1 << 20, 1, &mut tracked)
            .unwrap()
            .0;
        assert_eq!(got, m4.apply_binary_power_vec(&x4, &n(30), &b).unwrap());
    }
}
