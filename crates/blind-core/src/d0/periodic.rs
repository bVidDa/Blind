//! Exact periodic powers on the image of a binary transition matrix.
//!
//! After one step all zero rows stay zero. On the remaining coordinates
//! we certify M^p = I + N over the naturals, with N nilpotent. Then for
//! T = r + p*q, 1 <= r <= p, M^T x = sum_k binom(q,k) N^k (M^r x).
//! The first step must include even the inputs whose rows disappear.

use super::matrix::NatMatrix;
use super::unipotent::{add_prod, step_binomial_in_place};
use blind_bigint::{BitBudget, Nat};

#[derive(Clone, Debug)]
pub(crate) struct SparsePeriod {
    period: u64,
    degree: usize,
    // Binary rows of M followed by the rows of N, in one allocation.
    rows: Box<[u64]>,
}

impl SparsePeriod {
    pub(super) fn detect(mat: &NatMatrix) -> Option<Self> {
        let n = mat.rows;
        // Leave small matrices with the existing product cache.
        if !(17..=64).contains(&n) || n != mat.cols {
            return None;
        }
        let mut rows = [0u64; 64];
        let mut live = 0u64;
        for (i, row) in mat.data.chunks_exact(n).enumerate() {
            for (j, v) in row.iter().enumerate() {
                if v.is_one() {
                    rows[i] |= 1 << j;
                } else if !v.is_zero() {
                    return None;
                }
            }
            if rows[i] != 0 {
                live |= 1 << i;
            }
        }
        if live == 0 || live.count_ones() as usize == n {
            return None;
        }

        let mut power = rows;
        // Bound miss cost independently of the horizon. An overlap means
        // the corresponding integer coefficient would exceed one.
        for period in 1..=8 {
            if period > 1 {
                let prev = power;
                for (i, &row) in rows[..n].iter().enumerate() {
                    let mut mask = row;
                    let mut sum = 0;
                    while mask != 0 {
                        let term = prev[mask.trailing_zeros() as usize];
                        if sum & term != 0 {
                            return None;
                        }
                        sum |= term;
                        mask &= mask - 1;
                    }
                    power[i] = sum;
                }
            }
            if (0..n).any(|i| live & !power[i] & (1 << i) != 0) {
                continue;
            }
            for (i, row) in power[..n].iter_mut().enumerate() {
                *row &= live & !(1 << i);
            }
            let degree = nilpotent_degree(&power[..n], live)?;
            return Some(Self {
                period,
                degree,
                rows: [&rows[..n], &power[..n]].concat().into_boxed_slice(),
            });
        }
        None
    }

    pub(super) fn heap_bytes(&self) -> usize {
        size_of_val(&*self.rows)
    }

    pub(super) fn apply(&self, x: &[Nat], steps: &Nat, b: &BitBudget) -> Option<Vec<Nat>> {
        let t = steps.to_u64()?.checked_sub(1)?;
        let q = t / self.period;
        let r = t % self.period + 1;
        let degree = q.min(self.degree as u64) as usize;
        let n = self.rows.len() / 2;
        if x.len() != n {
            return None;
        }

        // Every M^r row sums <=64 inputs, each N application costs <=6
        // bits, binom(q,k) <= q^k, and we sum at most 64 such terms.
        // On tight budgets use the ordinary path, preserving its errors.
        let growth = 12 + degree as u64 * (6 + u64::from(64 - q.leading_zeros()));
        let input = x.iter().map(Nat::bit_len).max()?;
        b.check_value_bits(input.checked_add(growth)?).ok()?;
        let cells = b.check_matrix_dims(n, n).ok()?;
        b.check_matrix_bits((1 + growth) * cells as u64).ok()?;

        let (step, nilpotent) = self.rows.split_at(n);
        let mut cur: Vec<_> = step.iter().map(|&row| sum_row(row, x)).collect();
        let mut next = vec![Nat::ZERO; n];
        for _ in 1..r {
            for (dst, &row) in next.iter_mut().zip(step) {
                *dst = sum_row(row, &cur);
            }
            std::mem::swap(&mut cur, &mut next);
        }
        let mut out = cur.clone();
        let q = Nat::from_u64(q);
        let mut factor = q.clone();
        let mut binomial = Nat::ONE;
        for k in 1..=degree {
            step_binomial_in_place(&q, k, &mut factor, &mut binomial, b).ok()?;
            let mut active = false;
            for ((dst, &row), acc) in next.iter_mut().zip(nilpotent).zip(&mut out) {
                *dst = sum_row(row, &cur);
                if !dst.is_zero() {
                    active = true;
                    add_prod(acc, &binomial, dst, b).ok()?;
                }
            }
            if !active {
                break;
            }
            std::mem::swap(&mut cur, &mut next);
        }
        Some(out)
    }
}

fn sum_row(mut row: u64, x: &[Nat]) -> Nat {
    let mut sum = Nat::ZERO;
    while row != 0 {
        sum.add_assign_ref(&x[row.trailing_zeros() as usize]);
        row &= row - 1;
    }
    sum
}

// The nonzero rows of N^k shrink monotonically. A fixed nonempty set
// witnesses a cycle, while an empty set proves nilpotence over N.
fn nilpotent_degree(rows: &[u64], mut active: u64) -> Option<usize> {
    for degree in 0..rows.len() {
        let mut next = 0;
        for (i, row) in rows.iter().enumerate() {
            if row & active != 0 {
                next |= 1 << i;
            }
        }
        if next == 0 {
            return Some(degree);
        }
        if next == active {
            return None;
        }
        active = next;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::d0::{MatrixPowerCache, MatrixPowerPlan};
    use crate::Pool;

    // Linked cycles. Each full turn sends a copy to the next cycle.
    // The highest coordinate feeds cycle zero and then disappears.
    fn cycles(period: usize, count: usize) -> NatMatrix {
        let n = period * count + 1;
        let mut data = vec![Nat::ZERO; n * n];
        for i in 0..n - 1 {
            let dst = if (i + 1) % period == 0 {
                i + 1 - period
            } else {
                i + 1
            };
            data[dst * n + i] = Nat::ONE;
            if (i + 1) % period == 0 && i + 1 < n - 1 {
                data[(i + 1) * n + i] = Nat::ONE;
            }
        }
        data[n - 1] = Nat::ONE;
        NatMatrix::from_dense(n, n, data)
    }

    #[test]
    fn exact_full_states_after_transient_including_jordan_chain() {
        let budget = BitBudget::default();
        for (period, count) in [
            (1, 18),
            (1, 47),
            (2, 8),
            (3, 21),
            (4, 5),
            (5, 4),
            (6, 3),
            (7, 3),
            (8, 2),
        ] {
            let mat = cycles(period, count);
            let plan = SparsePeriod::detect(&mat).unwrap();
            assert_eq!((plan.period, plan.degree), (period as u64, count - 1));
            let mut x: Vec<_> = (0..mat.rows)
                .map(|i| Nat::from_u64((i % 5) as u64))
                .collect();
            x[mat.rows - 1] = Nat::from_u128(1 << 112);
            for t in [1, 2, 7, 8, 31, 32, 33, 64, 127, 1 << 24, u64::MAX] {
                let s = Nat::from_u64(t);
                let actual = plan.apply(&x, &s, &budget).unwrap();
                let expected = mat.apply_binary_power_vec(&x, &s, &budget).unwrap();
                assert_eq!(actual, expected, "p={period}, count={count}, t={t}");
            }
        }
    }

    #[test]
    fn rejects_weighted_overlapping_or_cyclic_powers() {
        assert!(SparsePeriod::detect(&cycles(3, 5)).is_none());
        assert!(SparsePeriod::detect(&cycles(8, 8)).is_none());
        assert!(SparsePeriod::detect(&cycles(9, 2)).is_none());
        let mut weighted = cycles(2, 8);
        weighted.data[1] = Nat::from_u64(2);
        assert!(SparsePeriod::detect(&weighted).is_none());
        let mut overlap = cycles(2, 8);
        overlap.data[3 * overlap.cols] = Nat::ONE;
        // The extra 0 -> 3 path and 0 -> 1 both reach 2 after two steps.
        assert!(SparsePeriod::detect(&overlap).is_none());
        let mut cycle = cycles(1, 16);
        cycle.data[1] = Nat::ONE;
        assert!(SparsePeriod::detect(&cycle).is_none());
    }

    #[test]
    fn shifted_quadratic_reduction_matches_binary_powers() {
        use crate::d0::power::CayleyHamiltonPlan;

        // A Fibonacci block with 0..=2 transient inputs. Off-diagonal
        // couplings force the complete vector to participate in the jump.
        let budget = BitBudget::default();
        for n in 2..=4 {
            let mut cells = vec![Nat::ZERO; n * n];
            cells[0] = Nat::ONE;
            cells[1] = Nat::ONE;
            cells[n] = Nat::ONE;
            for j in 2..n {
                cells[(j - 1) * n + j] = Nat::ONE;
            }
            let m = NatMatrix::from_dense(n, n, cells);
            let mut plan = CayleyHamiltonPlan::new(&m);
            let x = vec![Nat::ONE; n];
            for t in [256, 257, 2000, 20000, 255, 200] {
                let t = Nat::from_u64(t);
                let actual = plan
                    .materialize(&m, &t, &budget)
                    .unwrap()
                    .mul_vec(&x, &budget);
                assert_eq!(actual, m.apply_binary_power_vec(&x, &t, &budget));
                if t >= Nat::from_u64(256) {
                    assert_eq!(plan.poly_ladder.len(), 1);
                } else {
                    assert_eq!(plan.poly_ladder.len(), 8);
                }
            }
        }
    }

    #[test]
    fn cache_bounds_and_dense_fallback() {
        let m = cycles(4, 5);
        let x = vec![Nat::ONE; m.rows];
        let b = BitBudget::default();
        let ram = 1 << 22;
        let t = Nat::from_u64(1_000_000_003);
        let large = Nat::from_u128(1 << 93);
        let plan = SparsePeriod::detect(&m).unwrap();
        let mut cache = MatrixPowerCache::default();
        let mut bytes = 0;
        let mut dense = MatrixPowerPlan::new(&m, &b, ram / 4);
        let (out, _) = cache
            .eval_power(&m, &x, &t, &b, ram, 1, &mut bytes)
            .unwrap();
        assert_eq!(out, dense.apply_vec(&m, &x, &t, &b, ram / 4).unwrap());
        assert!(bytes > 0 && bytes < dense.approx_bytes());
        assert_eq!(cache.remove_plan(&m.hash), bytes);
        for (s, limit) in [
            (
                &t,
                BitBudget {
                    max_value_bits: Some(8),
                    ..b
                },
            ),
            (
                &t,
                BitBudget {
                    max_matrix_cells: 16,
                    ..b
                },
            ),
            (
                &t,
                BitBudget {
                    max_matrix_bits: 64,
                    ..b
                },
            ),
            (&large, b),
        ] {
            let mut used = 0;
            let mut cache = MatrixPowerCache::default();
            assert!(plan.apply(&x, s, &limit).is_none());
            let mut promoted = false;
            for (steps, b) in [(&t, &b), (s, &limit), (s, &limit), (&t, &b)] {
                let expected = dense.apply_vec(&m, &x, steps, b, ram / 4);
                let actual = cache
                    .eval_power(&m, &x, steps, b, ram, 1, &mut used)
                    .map(|r| r.0);
                assert_eq!(actual, expected);
                promoted |= actual.is_ok() && plan.apply(&x, steps, b).is_none();
            }
            assert_eq!((cache.plan_misses, cache.plan_hits), (1, 3));
            if promoted {
                assert!(used >= dense.approx_bytes());
            } else {
                assert_eq!(used, bytes);
            }
            assert_eq!(cache.remove_plan(&m.hash), used);
        }
        let mut tiny = 0;
        let (out, touches) = cache
            .eval_power(&m, &x, &t, &b, 4 * (bytes - 1), 2, &mut tiny)
            .unwrap();
        assert_eq!(out, m.apply_binary_power_vec(&x, &t, &b).unwrap());
        assert!(touches.is_empty());
        assert_eq!(tiny, 0);

        let mut pool = Pool::default();
        let hash = m.hash;
        pool.insert_loaded_matrix(m);
        let before = pool.stats().tracked_bytes;
        pool.insert_loaded_power_plan(hash, dense);
        assert_eq!(pool.stats().tracked_bytes - before, bytes);
        assert_eq!(pool.power_plan_entries().count(), 0);
        assert!(!pool.has_dirty());
    }
}
