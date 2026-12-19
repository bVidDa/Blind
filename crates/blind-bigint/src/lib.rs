pub mod limits;
pub mod nat;
pub(crate) mod ntt;
pub mod signed;

pub use limits::{BitBudget, LimitError};
pub use nat::Nat;
pub use signed::SignedInt;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_big_normalization_and_arithmetic() {
        let max = Nat::from_u64(u64::MAX);
        assert_eq!(max.to_u64(), Some(u64::MAX));
        assert_eq!(max.heap_bytes(), 0);

        let one_more = max.add_u64(1);
        assert_eq!(one_more.to_u64(), None);
        assert_eq!(one_more.to_u128(), Some(u64::MAX as u128 + 1));

        let back = one_more.sub_u64_checked(1).unwrap();
        assert_eq!(back, max);
        assert_eq!(back.to_u64(), Some(u64::MAX));
        assert_eq!(back.heap_bytes(), 0);
    }

    #[test]
    fn decimal_and_le_roundtrip() {
        let cases = [
            "0",
            "1",
            "18446744073709551615",
            "18446744073709551616",
            "340282366920938463463374607431768211456",
        ];
        for s in cases {
            let n = Nat::from_decimal_str(s).unwrap();
            assert_eq!(n.to_decimal_string(), s);
            let bytes = n.to_le_bytes();
            let decoded = Nat::from_le_bytes(&bytes);
            assert_eq!(decoded, n);
        }
    }

    #[test]
    fn pow_respects_budget_before_allocating() {
        let budget = BitBudget {
            max_value_bits: Some(1024),
            ..BitBudget::default()
        };
        let two = Nat::from_u64(2);
        let ok = two.pow_u64_budget(1023, &budget).unwrap();
        assert_eq!(ok.bit_len(), 1024);

        let err = two.pow_u64_budget(1024, &budget).unwrap_err();
        assert!(matches!(err, LimitError::ValueBitsExceeded { .. }));

        let huge_err = Nat::from_u64(3)
            .pow_u64_budget(10_000_000_000, &budget)
            .unwrap_err();
        assert!(matches!(huge_err, LimitError::ValueBitsExceeded { .. }));
    }

    #[test]
    fn newton_polynomial_exact() {
        // Triangular numbers T(k) = k*(k+1)/2 = 0 + 1*C(k,1) + 1*C(k,2)
        let diffs = [
            SignedInt::from_i64(0),
            SignedInt::from_i64(1),
            SignedInt::from_i64(1),
        ];
        for k in 0u64..20 {
            let val = SignedInt::eval_newton(&diffs, &Nat::from_u64(k));
            assert_eq!(val, SignedInt::from_i64((k * (k + 1) / 2) as i64));
        }
    }

    #[test]
    fn div_rem_u64_and_in_place_boundaries() {
        let budget = BitBudget::default();
        let big512 = Nat::from_u64(2)
            .pow_u64_budget(512, &budget)
            .unwrap()
            .add_u64(0xDEAD_BEEF_CAFE_BABE);
        let nums = [
            Nat::ZERO,
            Nat::ONE,
            Nat::from_u64(u32::MAX as u64),
            Nat::from_u64(u64::MAX),
            Nat::from_u128(u64::MAX as u128 + 1),
            Nat::from_u128(u128::MAX),
            big512,
        ];
        let divs = [
            1u64,
            2,
            3,
            7,
            11,
            64,
            1u64 << 32,
            u32::MAX as u64,
            (u32::MAX as u64) + 1,
            (u32::MAX as u64) + 15,
            1u64 << 63,
            u64::MAX - 58,
            u64::MAX,
        ];
        for n in &nums {
            for &d in &divs {
                let (q, r) = n.div_rem_u64(d);
                assert!(r < d);
                // Reconstruct: q * d + r == n
                let check = q.mul_ref(&Nat::from_u64(d)).add_u64(r);
                assert_eq!(check, *n, "div_rem_u64 failed for d={d}");
                // Normalization invariant: q <= u64::MAX MUST be Small
                if q <= Nat::from_u64(u64::MAX) {
                    assert!(q.to_u64().is_some(), "Big not demoted to Small");
                }
                // div_rem(&Nat::Small(d)) matches
                let (q2, r2) = n.div_rem(&Nat::from_u64(d));
                assert_eq!((&q2, &r2), (&q, &Nat::from_u64(r)));
                // In-place div_rem_u64_assign matches
                let mut n_mut = n.clone();
                let r3 = n_mut.div_rem_u64_assign(d);
                assert_eq!((&n_mut, r3), (&q, r));
                if n_mut <= Nat::from_u64(u64::MAX) {
                    assert!(n_mut.to_u64().is_some());
                }
                // In-place div_u64_assign matches
                let mut n_mut2 = n.clone();
                n_mut2.div_u64_assign(d);
                assert_eq!(n_mut2, q);
            }
        }
    }

    #[test]
    fn in_place_add_sub_mul_and_fused_mul_add_boundaries() {
        let vals = [
            Nat::ZERO,
            Nat::ONE,
            Nat::from_u64(2),
            Nat::from_u64(u64::MAX - 1),
            Nat::from_u64(u64::MAX),
            Nat::from_u128(u64::MAX as u128 + 1),
            Nat::from_u128(u128::MAX),
        ];
        for a in &vals {
            for b in &vals {
                let exp_add = a.add_ref(b);
                let mut x1 = a.clone();
                x1.add_assign_owned(b);
                assert_eq!(x1, exp_add);
                let mut x2 = a.clone();
                x2.add_assign_ref(b);
                assert_eq!(x2, exp_add);
                let mut x3 = a.clone();
                x3.add_assign_val(b.clone());
                assert_eq!(x3, exp_add);

                let exp_mul = a.mul_ref(b);
                let mut m1 = a.clone();
                m1.mul_assign_ref(b);
                assert_eq!(m1, exp_mul);

                if a >= b {
                    let exp_sub = a.sub_checked(b).unwrap();
                    let mut s1 = a.clone();
                    s1.sub_assign_ref(b);
                    assert_eq!(s1, exp_sub);
                    if s1 <= Nat::from_u64(u64::MAX) {
                        assert!(s1.to_u64().is_some());
                    }
                }
            }
            for f in [0u64, 1, 2, 3, 7, u64::MAX] {
                for base in &vals {
                    let exp = a.add_ref(&base.mul_ref(&Nat::from_u64(f)));
                    let mut got = a.clone();
                    got.add_mul_u64_assign(base, f);
                    assert_eq!(got, exp, "add_mul_u64_assign mismatch f={f}");
                    if got <= Nat::from_u64(u64::MAX) {
                        assert!(got.to_u64().is_some());
                    }
                }
            }
        }
        // Explicitly test Big -> Small demotion on sub_u64_assign
        let mut edge = Nat::from_u128(u64::MAX as u128 + 5);
        edge.sub_u64_assign(5);
        assert_eq!(edge.to_u64(), Some(u64::MAX));
    }

    #[test]
    fn ntt_constants_primes_and_parity_512_to_8192_limbs() {
        use num_bigint::BigUint;
        // Verify exact 31-bit prime bounds & CRT constants at compile time and runtime.
        const {
            assert!(ntt::P1 < (1u32 << 31));
            assert!(ntt::P2 < (1u32 << 31));
            assert!(ntt::P3 < (1u32 << 31));
            assert!(ntt::P1_P2 == 2_009_731_336_725_594_113);
            assert!(((ntt::P1 as u64) * (ntt::INV_P1_MOD_P2 as u64)) % (ntt::P2 as u64) == 1);
            assert!(
                ((ntt::P1_P2 % (ntt::P3 as u64)) * (ntt::INV_P1P2_MOD_P3 as u64))
                    % (ntt::P3 as u64)
                    == 1
            );
        }
        // Verify primitive roots have full multiplicative order p - 1.
        let mod_pow_u64 = |mut base: u64, mut exp: u64, m: u64| {
            let mut acc = 1u64;
            base %= m;
            while exp > 0 {
                if (exp & 1) == 1 {
                    acc = (acc * base) % m;
                }
                base = (base * base) % m;
                exp >>= 1;
            }
            acc
        };
        for &(p, g, factors) in &[
            (ntt::P1, ntt::G1, &[2u32, 7, 17][..]),
            (ntt::P2, ntt::G2, &[2u32, 3, 5][..]),
            (ntt::P3, ntt::G3, &[2u32, 127][..]),
        ] {
            assert_eq!(mod_pow_u64(g as u64, (p - 1) as u64, p as u64), 1);
            for &q in factors {
                assert_ne!(mod_pow_u64(g as u64, ((p - 1) / q) as u64, p as u64), 1);
            }
        }

        // Deterministic PRNG helper for fuzz parity across 512..=8192 limbs.
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next_limbs = |len: usize| -> BigUint {
            let mut v = Vec::with_capacity(len);
            for _ in 0..len {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                v.push((seed >> 16) as u32);
            }
            if let Some(last) = v.last_mut() {
                *last |= 1;
            }
            BigUint::new(v)
        };

        for &(la, lb) in &[
            (512usize, 512usize),
            (513, 777),
            (1024, 1024),
            (2049, 1500),
            (4096, 4096),
            (8192, 512),
            (8192, 8192),
        ] {
            let a = next_limbs(la);
            let b = next_limbs(lb);
            let got_mul = ntt::mul_biguint(&a, &b);
            let exp_mul = &a * &b;
            assert_eq!(got_mul, exp_mul, "NTT mul mismatch at ({la}, {lb})");

            let got_sqr = ntt::sqr_biguint(&a);
            let exp_sqr = &a * &a;
            assert_eq!(got_sqr, exp_sqr, "NTT sqr mismatch at {la}");

            // Also verify Nat::sqr_ref and SignedInt::mul_ref routing.
            let na = Nat::from_biguint(a.clone());
            let nb = Nat::from_biguint(b.clone());
            assert_eq!(na.sqr_ref(), Nat::from_biguint(exp_sqr));
            assert_eq!(na.mul_ref(&nb), Nat::from_biguint(exp_mul.clone()));
            let sa = SignedInt::from_nat(&na).neg_ref();
            let sb = SignedInt::from_nat(&nb);
            assert_eq!(
                sa.mul_ref(&sb),
                SignedInt::from_nat(&Nat::from_biguint(exp_mul)).neg_ref()
            );
        }

        // Worst-case all-0xFFFF_FFFF limbs (maximum convolution coefficient carry stress).
        let max_a = BigUint::new(vec![u32::MAX; 1024]);
        let max_b = BigUint::new(vec![u32::MAX; 1025]);
        assert_eq!(ntt::mul_biguint(&max_a, &max_b), &max_a * &max_b);
        assert_eq!(ntt::sqr_biguint(&max_a), &max_a * &max_a);

        // 1M-bit (32,768 u32 limbs) exact parity + speedup measurement vs num-bigint Toom-3.
        let a1m = next_limbs(32_768);
        let b1m = next_limbs(32_768);
        let t0 = std::time::Instant::now();
        let ref_mul = &a1m * &b1m;
        let toom_mul_us = t0.elapsed().as_micros();
        let t1 = std::time::Instant::now();
        let ntt_mul = ntt::mul_biguint(&a1m, &b1m);
        let ntt_mul_us = t1.elapsed().as_micros();
        assert_eq!(ntt_mul, ref_mul);

        let t2 = std::time::Instant::now();
        let ref_sqr = &a1m * &a1m;
        let toom_sqr_us = t2.elapsed().as_micros();
        let t3 = std::time::Instant::now();
        let ntt_sqr = ntt::sqr_biguint(&a1m);
        let ntt_sqr_us = t3.elapsed().as_micros();
        assert_eq!(ntt_sqr, ref_sqr);
        let mul_x100 = (toom_mul_us * 100) / ntt_mul_us.max(1);
        let sqr_x100 = (toom_sqr_us * 100) / ntt_sqr_us.max(1);
        eprintln!(
            "[1M-bit NTT] mul: ntt={ntt_mul_us}us vs toom3={toom_mul_us}us ({}.{:02}x); sqr: ntt={ntt_sqr_us}us vs toom3={toom_sqr_us}us ({}.{:02}x)",
            mul_x100 / 100,
            mul_x100 % 100,
            sqr_x100 / 100,
            sqr_x100 % 100,
        );
    }

    #[test]
    fn nat_zero_alloc_le_bytes_bit_and_signed_ref_ops() {
        let budget = BitBudget::default();
        let mut vals = vec![
            Nat::ZERO,
            Nat::ONE,
            Nat::from_u64(0xFF),
            Nat::from_u64(0x100),
            Nat::from_u64(0x0102_0304_0506_0708),
            Nat::from_u64(u64::MAX),
            Nat::from_u128(u64::MAX as u128 + 1),
            Nat::from_u128(u128::MAX),
        ];
        for shift in [65u64, 71, 72, 73, 95, 96, 97, 127, 128, 255, 256, 260] {
            vals.push(
                Nat::from_u64(2)
                    .pow_u64_budget(shift, &budget)
                    .unwrap()
                    .add_u64(0xABCD_1234),
            );
        }
        for n in &vals {
            let expected = n.to_le_bytes();
            assert_eq!(n.le_byte_len(), expected.len());
            let mut got = Vec::new();
            n.write_le_bytes(|chunk| got.extend_from_slice(chunk));
            assert_eq!(got, expected);
            for bit_idx in 0..(n.bit_len() + 8) {
                let b = (bit_idx / 8) as usize;
                let exp_bit = b < expected.len() && ((expected[b] >> (bit_idx % 8)) & 1) == 1;
                assert_eq!(n.bit(bit_idx), exp_bit, "bit({bit_idx}) mismatch for {n}");
            }
        }

        // SignedInt ref-ref ops & bit_len edge cases (including i128::MIN and BigInt boundaries).
        let big_pos = SignedInt::from_nat(&Nat::from_u64(2).pow_u64_budget(140, &budget).unwrap())
            .add_ref(&SignedInt::from_i64(77));
        let big_neg = big_pos.neg_ref();
        let big_2_127 =
            SignedInt::from_nat(&Nat::from_u64(2).pow_u64_budget(127, &budget).unwrap());
        let signed_vals = [
            SignedInt::ZERO,
            SignedInt::ONE,
            SignedInt::from_i64(-1),
            SignedInt::from_i128(i128::MAX),
            SignedInt::from_i128(i128::MIN),
            big_2_127,
            big_pos,
            big_neg,
        ];
        for a in &signed_vals {
            assert_eq!(a.bit_len(), a.to_bigint().bits());
            for b in &signed_vals {
                assert_eq!(a.add_ref(b).to_bigint(), a.to_bigint() + b.to_bigint());
                assert_eq!(a.sub_ref(b).to_bigint(), a.to_bigint() - b.to_bigint());
                assert_eq!(a.mul_ref(b).to_bigint(), a.to_bigint() * b.to_bigint());
                if !b.is_zero() {
                    use num_integer::Integer;
                    assert_eq!(
                        a.div_floor(b).to_bigint(),
                        a.to_bigint().div_floor(&b.to_bigint()),
                        "div_floor({a}, {b}) mismatch"
                    );
                }
            }
            for d in [1u64, 2, 3, 7, 64, 1 << 32, u64::MAX] {
                let got = a.div_exact(d);
                let (q, r) =
                    num_integer::Integer::div_rem(&a.to_bigint(), &num_bigint::BigInt::from(d));
                let exp = num_traits::Zero::is_zero(&r).then(|| SignedInt::from_bigint(q));
                assert_eq!(got, exp, "div_exact({a}, {d}) mismatch");
            }
        }
    }
}
