use super::*;

fn cyclotomic_poly_raw(d: u32) -> &'static [i64] {
    match d {
        3 => &[1, 1, 1],
        4 => &[1, 0, 1],
        5 => &[1, 1, 1, 1, 1],
        6 => &[1, -1, 1],
        7 => &[1, 1, 1, 1, 1, 1, 1],
        8 => &[1, 0, 0, 0, 1],
        9 => &[1, 0, 0, 1, 0, 0, 1],
        10 => &[1, -1, 1, -1, 1],
        12 => &[1, 0, -1, 0, 1],
        14 => &[1, -1, 1, -1, 1, -1, 1],
        15 => &[1, -1, 0, 1, -1, 1, 0, -1, 1],
        16 => &[1, 0, 0, 0, 0, 0, 0, 0, 1],
        18 => &[1, 0, 0, -1, 0, 0, 1],
        20 => &[1, 0, -1, 0, 1, 0, -1, 0, 1],
        24 => &[1, 0, 0, 0, -1, 0, 0, 0, 1],
        _ => &[],
    }
}

fn certify_subdominant_circle(
    p: &[SignedInt],
    is_sqfree: bool,
    all_roots: &[DyadicInterval],
    dom_idx: usize,
) -> Option<(Dyadic, Dyadic)> {
    let k = p.len() - 1;
    let dom = &all_roots[dom_idx];
    let r_min = d_min(&dom.lo.abs(), &dom.hi.abs());
    if !r_min.num.is_positive() {
        return None;
    }
    let zero_mult = p.iter().take_while(|c| c.is_zero()).count();
    if k == 1 || zero_mult == k - 1 {
        return Some((Dyadic::from_i64(0), Dyadic::from_i64(1)));
    }
    // Strategy A: All roots are real & simple.
    if is_sqfree && all_roots.len() == k {
        let mut max_m = Dyadic::from_i64(0);
        let others: Vec<Dyadic> = all_roots
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != dom_idx)
            .map(|(_, iv)| {
                let m = d_max(&iv.lo.abs(), &iv.hi.abs());
                max_m = d_max(&max_m, &m);
                m
            })
            .collect();
        if max_m.cmp_dyadic(&r_min) == Ordering::Less {
            let mu = dyadic_reduce(max_m.midpoint(&r_min));
            let delta = others
                .iter()
                .fold(Dyadic::from_i64(1), |a, m| dyadic_reduce(a.mul(&mu.sub(m))));
            return delta.num.is_positive().then_some((mu, delta));
        }
        return None;
    }
    // Strategy B: Exact Vieta modulus bound for single complex pair (square-free, deg <= 5).
    let (p_nz, k_nz) = (&p[zero_mult..], p.len() - 1 - zero_mult);
    let nz_reals: Vec<&DyadicInterval> = all_roots
        .iter()
        .enumerate()
        .filter(|&(i, iv)| i != dom_idx && !(iv.lo.num.is_zero() && iv.hi.num.is_zero()))
        .map(|(_, iv)| iv)
        .collect();
    if is_sqfree && k_nz <= 5 && nz_reals.len() + 3 == k_nz {
        let (mut prod_min, mut real_max, mut ok) = (r_min.clone(), Dyadic::from_i64(0), true);
        for iv in &nz_reals {
            if !iv.is_strictly_positive() && !iv.is_strictly_negative() {
                ok = false;
                break;
            }
            prod_min = dyadic_reduce(prod_min.mul(&d_min(&iv.lo.abs(), &iv.hi.abs())));
            real_max = d_max(&real_max, &d_max(&iv.lo.abs(), &iv.hi.abs()));
        }
        let c0 = Dyadic::from_signed(SignedInt::from_nat(&abs_nat(&p_nz[0])));
        if ok
            && real_max.cmp_dyadic(&r_min) == Ordering::Less
            && r_min.pow_u32(2).mul(&prod_min).cmp_dyadic(&c0) == Ordering::Greater
        {
            let (mut lo, mut hi) = (Dyadic::from_i64(0), r_min.clone());
            for _ in 0..16 {
                let mid = dyadic_reduce(lo.midpoint(&hi));
                if mid.pow_u32(2).mul(&prod_min).cmp_dyadic(&c0) == Ordering::Greater {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            let max_sub = d_max(&hi, &real_max);
            if max_sub.cmp_dyadic(&r_min) == Ordering::Less {
                let mu = dyadic_reduce(max_sub.midpoint(&r_min));
                let dc = mu.sub(&hi);
                let delta = nz_reals.iter().fold(
                    dyadic_reduce(mu.pow_u32(zero_mult as u32).mul(&dc).mul(&dc)),
                    |a, iv| dyadic_reduce(a.mul(&mu.sub(&d_max(&iv.lo.abs(), &iv.hi.abs())))),
                );
                if delta.num.is_positive() {
                    return Some((mu, delta));
                }
            }
        }
    }
    // Strategy C: Peel integer/cyclotomic subdominant roots, then synthetic-division interval Rouché.
    let (mut rem_poly, mut radii) = (
        p[zero_mult..].to_vec(),
        vec![Dyadic::from_i64(0); zero_mult],
    );
    let (one_d, spec) = (
        Dyadic::from_i64(1),
        factor_rational_spectrum(rem_poly.clone()),
    );
    if r_min.cmp_dyadic(&one_d) == Ordering::Greater {
        for &d in &spec.cyclotomic_orders {
            let raw = cyclotomic_poly_raw(d);
            if raw.len() >= 2 {
                let phi: Vec<SignedInt> = raw.iter().map(|&c| SignedInt::from_i64(c)).collect();
                while let Some(q) = poly_div_exact_monic(&rem_poly, &phi) {
                    rem_poly = q;
                    radii.extend(std::iter::repeat_n(one_d.clone(), raw.len() - 1));
                }
            }
        }
    }
    for (r, sgn) in spec
        .pos_int_roots
        .iter()
        .map(|&(r, _)| (r, -1i64))
        .chain(spec.neg_int_roots.iter().map(|&(r, _)| (r, 1i64)))
    {
        let rd = Dyadic::from_i64(r as i64);
        if rd.cmp_dyadic(&r_min) == Ordering::Less {
            let lin = vec![SignedInt::from_i64(sgn * (r as i64)), SignedInt::ONE];
            while let Some(q) = poly_div_exact_monic(&rem_poly, &lin) {
                rem_poly = q;
                radii.push(rd.clone());
            }
        }
    }
    let (max_fac, rem_deg) = (
        radii.iter().fold(Dyadic::from_i64(0), |a, r| d_max(&a, r)),
        rem_poly.len().saturating_sub(1),
    );
    if rem_deg == 1 {
        let mu = dyadic_reduce(max_fac.midpoint(&r_min));
        let delta = radii
            .iter()
            .fold(Dyadic::from_i64(1), |a, r| dyadic_reduce(a.mul(&mu.sub(r))));
        return delta.num.is_positive().then_some((mu, delta));
    }
    let mut q_iv = vec![DyadicInterval::point(Dyadic::from_i64(0)); rem_deg];
    q_iv[rem_deg - 1] = DyadicInterval::point(Dyadic::from_signed(rem_poly[rem_deg].clone()));
    for j in (0..(rem_deg - 1)).rev() {
        q_iv[j] = q_iv[j + 1]
            .mul(dom)
            .add(&DyadicInterval::point(Dyadic::from_signed(
                rem_poly[j + 1].clone(),
            )));
    }
    let q_abs: Vec<Dyadic> = q_iv
        .iter()
        .map(|iv| dyadic_reduce(d_max(&iv.lo.abs(), &iv.hi.abs())))
        .collect();
    for nf in [4i64, 8, 12, 16, 20, 24, 28, 30, 31] {
        let mu = dyadic_reduce(r_min.mul(&Dyadic {
            num: SignedInt::from_i64(nf),
            shift: 5,
        }));
        if mu.cmp_dyadic(&max_fac) != Ordering::Greater || mu.cmp_dyadic(&r_min) != Ordering::Less {
            continue;
        }
        let lhs = mu.pow_u32((rem_deg - 1) as u32);
        let rhs = q_abs
            .iter()
            .enumerate()
            .take(rem_deg - 1)
            .fold(Dyadic::from_i64(0), |acc, (j, c)| {
                acc.add(&c.mul(&mu.pow_u32(j as u32)))
            });
        if lhs.cmp_dyadic(&rhs) == Ordering::Greater {
            let delta = radii.iter().fold(dyadic_reduce(lhs.sub(&rhs)), |a, r| {
                dyadic_reduce(a.mul(&mu.sub(r)))
            });
            if delta.num.is_positive() {
                return Some((mu, delta));
            }
        }
    }
    None
}

pub(super) fn compute_dominant_root_cert(
    coeffs: &[SignedInt],
    init: &[SignedInt],
) -> Option<(DyadicInterval, usize)> {
    let lrs = CFiniteRecurrence {
        coeffs: coeffs.to_vec(),
        init: init.to_vec(),
    };
    let p = lrs.charpoly();
    let dp = poly_deriv(&p);
    let g = poly_gcd(&p, &dp);
    let (is_sqfree, sqfree) = (
        g.len() <= 1,
        poly_div_primitive(&p, &g).unwrap_or_else(|| p.clone()),
    );
    let mut roots = isolate_real_roots(&sqfree);
    if roots.is_empty() {
        return None;
    }
    for iv in &mut roots {
        refine_root_interval(&sqfree, iv, 14);
    }
    let mut cands = if roots.len() > 1 {
        vec![roots.len() - 1, 0]
    } else {
        vec![0]
    };
    cands.sort_by(|&a, &b| {
        d_min(&roots[b].lo.abs(), &roots[b].hi.abs())
            .cmp_dyadic(&d_min(&roots[a].lo.abs(), &roots[a].hi.abs()))
    });
    let a_poly = lrs.numerator_poly();
    for dom_idx in cands {
        for pass in 0..2 {
            if pass > 0 {
                for iv in &mut roots {
                    refine_root_interval(&sqfree, iv, 14);
                }
            }
            let dom = &roots[dom_idx];
            if !dom.is_strictly_positive() && !dom.is_strictly_negative() {
                continue;
            }
            let (dp_iv, a_iv) = (
                poly_eval_interval(&dp, dom),
                poly_eval_interval(&a_poly, dom),
            );
            if (!dp_iv.is_strictly_positive() && !dp_iv.is_strictly_negative())
                || (!a_iv.is_strictly_positive() && !a_iv.is_strictly_negative())
            {
                continue;
            }
            let Some((mu, delta)) = certify_subdominant_circle(&p, is_sqfree, &roots, dom_idx)
            else {
                continue;
            };
            if mu.num.is_zero() {
                return Some((dom.clone(), coeffs.len().saturating_sub(1)));
            }
            let r_min = d_min(&dom.lo.abs(), &dom.hi.abs());
            let gap = r_min.sub(&mu);
            if !gap.num.is_positive() {
                continue;
            }
            let (a_min, a_max) = (
                d_min(&a_iv.lo.abs(), &a_iv.hi.abs()),
                d_max(&a_iv.lo.abs(), &a_iv.hi.abs()),
            );
            let (dp_min, dp_max) = (
                d_min(&dp_iv.lo.abs(), &dp_iv.hi.abs()),
                d_max(&dp_iv.lo.abs(), &dp_iv.hi.abs()),
            );
            let a_circ = a_poly
                .iter()
                .enumerate()
                .fold(Dyadic::from_i64(0), |acc, (j, cj)| {
                    if cj.is_zero() {
                        acc
                    } else {
                        acc.add(
                            &Dyadic::from_signed(SignedInt::from_nat(&abs_nat(cj)))
                                .mul(&mu.pow_u32(j as u32)),
                        )
                    }
                });
            // Cauchy integral formula exact dominance bound:
            //   a_min * delta * dp_min * (r_min - mu) * r_min^n > dp_max * mu * (a_circ * dp_min + a_max * delta) * mu^n
            let lhs_c = dyadic_reduce(a_min.mul(&delta).mul(&dp_min).mul(&gap));
            let rhs_c = dyadic_reduce(
                dp_max
                    .mul(&mu)
                    .mul(&a_circ.mul(&dp_min).add(&a_max.mul(&delta))),
            );
            let (rf, mc) = (dyadic_floor_shift(&r_min, 14), dyadic_ceil_shift(&mu, 14));
            let (rb, mb) = if rf.cmp_dyadic(&mc) == Ordering::Greater {
                (rf, mc)
            } else {
                (r_min, mu)
            };
            let (mut lo_n, mut hi_n) = (0usize, None);
            for cand in [1usize, 2, 4, 8, 16, 32, 64, 128, 256, 512, MAX_DOM_BOUND] {
                if lhs_c
                    .mul(&rb.pow_u32(cand as u32))
                    .cmp_dyadic(&rhs_c.mul(&mb.pow_u32(cand as u32)))
                    == Ordering::Greater
                {
                    hi_n = Some(cand);
                    break;
                }
                lo_n = cand;
            }
            if let Some(mut hi) = hi_n {
                while lo_n + 1 < hi {
                    let mid = (lo_n + hi) / 2;
                    if lhs_c
                        .mul(&rb.pow_u32(mid as u32))
                        .cmp_dyadic(&rhs_c.mul(&mb.pow_u32(mid as u32)))
                        == Ordering::Greater
                    {
                        hi = mid;
                    } else {
                        lo_n = mid;
                    }
                }
                return Some((dom.clone(), hi));
            }
        }
    }
    None
}

pub(super) fn try_real_dominant_root(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    vals: &[SignedInt],
) -> Option<SkolemReport> {
    let (dom, bound_n) = compute_dominant_root_cert(coeffs, init)?;
    let owned;
    let seq = if vals.len() > bound_n {
        vals
    } else {
        owned = eval_seq(coeffs, init, bound_n + 1);
        &owned
    };
    if let Some(idx) = seq[..=bound_n].iter().position(SignedInt::is_zero) {
        return Some(SkolemReport {
            order: coeffs.len(),
            verdict: SkolemVerdict::ZeroFound { index: idx },
            smt2_certificate: None,
        });
    }
    let (lo_s, hi_s) = (dyadic_to_string(&dom.lo), dyadic_to_string(&dom.hi));
    Some(SkolemReport {
        order: coeffs.len(),
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::RealDominantRoot {
                bound_n,
                root_interval_lo: lo_s.clone(),
                root_interval_hi: hi_s.clone(),
            },
            cutoff_n: bound_n,
            details: format!(
                "Simple real dominant root in [{lo_s}, {hi_s}] dominates for n >= {bound_n}"
            ),
        },
        smt2_certificate: None,
    })
}

pub(super) fn verify_real_dominant_root(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    cutoff_n: usize,
    bound_n: usize,
    lo_s: &str,
    hi_s: &str,
) -> Result<(), String> {
    let lo = parse_dyadic_str(lo_s).ok_or_else(|| format!("Invalid dyadic lo '{lo_s}'"))?;
    let hi = parse_dyadic_str(hi_s).ok_or_else(|| format!("Invalid dyadic hi '{hi_s}'"))?;
    if lo.cmp_dyadic(&hi) == Ordering::Greater {
        return Err("Root interval has lo > hi".into());
    }
    let p = charpoly_of(coeffs);
    let (s_lo, s_hi) = (
        poly_eval_dyadic_sign(&p, &lo),
        poly_eval_dyadic_sign(&p, &hi),
    );
    if s_lo != 0 && s_hi != 0 && s_lo == s_hi {
        return Err("Root interval does not bracket a root".into());
    }
    let (cert_dom, cert_n) = compute_dominant_root_cert(coeffs, init)
        .ok_or_else(|| "No certified real dominant root".to_string())?;
    if hi.cmp_dyadic(&cert_dom.lo) == Ordering::Less
        || lo.cmp_dyadic(&cert_dom.hi) == Ordering::Greater
    {
        return Err("Root interval does not match certified dominant root".into());
    }
    if bound_n < cert_n || cutoff_n < cert_n {
        return Err(format!("bound_n={bound_n} < certified {cert_n}"));
    }
    if let Some(j) = eval_seq(coeffs, init, bound_n + 1)
        .iter()
        .position(SignedInt::is_zero)
    {
        return Err(format!("Zero at index {j} <= bound_n {bound_n}"));
    }
    Ok(())
}

// --- Engine 4a: ModularNonZero & Engine 4b: ComplexConjugateDominant ---
