use super::*;

pub(super) fn try_positive_semigroup(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    vals: &[SignedInt],
) -> Option<SkolemReport> {
    let k = coeffs.len();
    if !coeffs.iter().all(|c| !c.is_negative()) || !coeffs.iter().any(SignedInt::is_positive) {
        return None;
    }
    let need = MAX_POS_SEMI_CUTOFF + k;
    let owned;
    let seq = if vals.len() >= need {
        vals
    } else {
        owned = eval_seq(coeffs, init, need);
        &owned
    };
    for cutoff in 0..=MAX_POS_SEMI_CUTOFF {
        if cutoff > 0 && seq[cutoff - 1].is_zero() {
            return None;
        }
        let win = &seq[cutoff..cutoff + k];
        let (all_pos, all_neg) = (
            win.iter().all(SignedInt::is_positive),
            win.iter().all(SignedInt::is_negative),
        );
        if all_pos || all_neg {
            return Some(SkolemReport {
                order: k,
                verdict: SkolemVerdict::NeverZero {
                    method: SkolemProofKind::PositiveSemigroup,
                    cutoff_n: cutoff,
                    details: format!("Non-negative LRS preserves strict sign from n={cutoff}"),
                },
                smt2_certificate: Some(emit_smt2_positive_semigroup(coeffs, cutoff, all_pos)),
            });
        }
    }
    None
}

pub(super) fn verify_positive_semigroup(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    cutoff_n: usize,
) -> Result<(), String> {
    if !coeffs.iter().all(|c| !c.is_negative()) || !coeffs.iter().any(SignedInt::is_positive) {
        return Err("PositiveSemigroup requires c_i >= 0 and some c_i > 0".into());
    }
    let seq = eval_seq(coeffs, init, cutoff_n + coeffs.len());
    if let Some(j) = seq[..cutoff_n].iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} < cutoff_n {cutoff_n}"));
    }
    let win = &seq[cutoff_n..cutoff_n + coeffs.len()];
    if win.iter().all(SignedInt::is_positive) || win.iter().all(SignedInt::is_negative) {
        Ok(())
    } else {
        Err("Window at cutoff_n lacks uniform strict sign".into())
    }
}

pub(super) fn try_cyclotomic_periodic(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    vals: &[SignedInt],
) -> Option<SkolemReport> {
    let k = coeffs.len();
    let spec = factor_rational_spectrum(charpoly_of(coeffs));
    let mut cutoffs = vec![0usize];
    if spec.zero_mult > 0 && spec.zero_mult <= 16 {
        cutoffs.push(spec.zero_mult);
    }
    for c in 1..=k.min(8) {
        if !cutoffs.contains(&c) {
            cutoffs.push(c);
        }
    }
    let max_need = cutoffs.iter().copied().max().unwrap_or(0) + MAX_PERIODIC_PERIOD + k;
    let owned;
    let seq = if vals.len() >= max_need {
        vals
    } else {
        owned = eval_seq(coeffs, init, max_need);
        &owned
    };
    for cutoff in cutoffs {
        if seq[..cutoff].iter().any(SignedInt::is_zero) {
            continue;
        }
        for period in 1..=MAX_PERIODIC_PERIOD {
            if seq[cutoff + period - 1].is_zero() {
                break;
            }
            let same = (0..k).all(|i| seq[cutoff + period + i] == seq[cutoff + i]);
            let anti =
                !same && (0..k).all(|i| seq[cutoff + period + i] == seq[cutoff + i].neg_ref());
            if same || anti {
                return Some(SkolemReport {
                    order: k,
                    verdict: SkolemVerdict::NeverZero {
                        method: SkolemProofKind::CyclotomicPeriodic { period },
                        cutoff_n: cutoff,
                        details: format!(
                            "Exact {} cycle of period {period} from n={cutoff}",
                            if anti { "anti-periodic" } else { "periodic" }
                        ),
                    },
                    smt2_certificate: Some(emit_smt2_cyclotomic_periodic(
                        k, seq, cutoff, period, anti,
                    )),
                });
            }
        }
    }
    None
}

pub(super) fn verify_cyclotomic_periodic(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    cutoff_n: usize,
    period: usize,
) -> Result<(), String> {
    if period == 0 {
        return Err("CyclotomicPeriodic requires period >= 1".into());
    }
    let k = coeffs.len();
    let seq = eval_seq(coeffs, init, cutoff_n + period + k);
    if let Some(j) = seq[..cutoff_n + period].iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} within periodic cycle"));
    }
    let same = (0..k).all(|i| seq[cutoff_n + period + i] == seq[cutoff_n + i]);
    let anti = (0..k).all(|i| seq[cutoff_n + period + i] == seq[cutoff_n + i].neg_ref());
    if same || anti {
        Ok(())
    } else {
        Err("Periodic state window mismatch".into())
    }
}

// --- Engine 2b: CyclotomicQuasiPoly (repeated roots of unity) ---

fn strided_newton_diffs(
    seq: &[SignedInt],
    start: usize,
    period: usize,
    deg: usize,
) -> Vec<SignedInt> {
    let mut row: Vec<SignedInt> = (0..=deg).map(|j| seq[start + j * period].clone()).collect();
    let mut out = vec![row[0].clone()];
    for _ in 0..deg {
        for i in 0..(row.len() - 1) {
            row[i] = row[i + 1].sub_ref(&row[i]);
        }
        row.pop();
        out.push(row[0].clone());
    }
    out
}

/// Exact check: `Ok(())` iff Newton polynomial has NO integer root `m >= 0`, `Err(Some(m0))` if root found.
fn certify_newton_root_free_nat(diffs: &[SignedInt]) -> Result<(), Option<usize>> {
    let eff = diffs.iter().rposition(|c| !c.is_zero()).unwrap_or(0);
    if diffs[0].is_zero() {
        return Err(Some(0));
    }
    if eff == 0
        || (diffs[0].is_positive() && diffs[1..=eff].iter().all(|c| !c.is_negative()))
        || (diffs[0].is_negative() && diffs[1..=eff].iter().all(|c| !c.is_positive()))
    {
        return Ok(());
    }
    if eff == 1 {
        let (b, a) = (&diffs[0], &diffs[1]);
        if a.is_positive() == b.is_positive() {
            return Ok(());
        }
        let (q, r) = abs_nat(b).div_rem(&abs_nat(a));
        return if r.is_zero() {
            Err(q.to_u64().map(|v| v as usize))
        } else {
            Ok(())
        };
    }
    if eff == 2 {
        let s2 = SignedInt::from_i64(2);
        let (a, b, c) = (
            &diffs[2],
            diffs[1].mul_ref(&s2).sub_ref(&diffs[2]),
            diffs[0].mul_ref(&s2),
        );
        let disc = b
            .mul_ref(&b)
            .sub_ref(&a.mul_ref(&c).mul_ref(&SignedInt::from_i64(4)));
        if disc.is_negative() {
            return Ok(());
        }
        let dn = disc.to_nat().unwrap_or(Nat::ZERO);
        let rd = nat_isqrt(&dn);
        if rd.mul_ref(&rd) != dn {
            return Ok(());
        }
        let (sr, two_a) = (SignedInt::from_nat(&rd), a.mul_ref(&s2));
        let two_a_mag = abs_nat(&two_a);
        let mut best: Option<Nat> = None;
        for num in [b.neg_ref().sub_ref(&sr), b.neg_ref().add_ref(&sr)] {
            if num.is_zero() {
                return Err(Some(0));
            }
            if num.is_negative() == two_a.is_negative() {
                let (q, r) = abs_nat(&num).div_rem(&two_a_mag);
                if r.is_zero() && best.as_ref().is_none_or(|p| q < *p) {
                    best = Some(q);
                }
            }
        }
        return match best {
            Some(r) => Err(r.to_u64().map(|v| v as usize)),
            None => Ok(()),
        };
    }
    // General degree >= 3: jump past each sign change using exact `poly_roots::same_sign_horizon`.
    let cap = pow2_nat(256);
    let (mut offset, mut cur) = (Nat::ZERO, diffs[..=eff].to_vec());
    for _ in 0..=(eff + 1) {
        let Some(h) = same_sign_horizon(&NewtonPoly { c: cur.clone() }, &cap) else {
            return Ok(());
        };
        if h >= cap {
            return Err(None);
        }
        let step = h.add_u64(1);
        offset = offset.add_ref(&step);
        if SignedInt::eval_newton(&cur, &step).is_zero() {
            return Err(offset.to_u64().map(|v| v as usize));
        }
        let mut row: Vec<SignedInt> = (0..=eff)
            .map(|r| SignedInt::eval_newton(&cur, &step.add_u64(r as u64)))
            .collect();
        let mut nxt = vec![row[0].clone()];
        for _ in 0..eff {
            for i in 0..(row.len() - 1) {
                row[i] = row[i + 1].sub_ref(&row[i]);
            }
            row.pop();
            nxt.push(row[0].clone());
        }
        cur = nxt;
    }
    Err(None)
}

pub(super) fn try_cyclotomic_quasi_poly(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    vals: &[SignedInt],
) -> Option<SkolemReport> {
    let k = coeffs.len();
    let spec = factor_rational_spectrum(charpoly_of(coeffs));
    let mut periods = Vec::new();
    if spec.all_unit_roots && spec.period >= 1 && (spec.period as usize) <= MAX_QUASI_PERIOD {
        periods.push(spec.period as usize);
    }
    for p in [1usize, 2, 3, 4, 5, 6, 8, 10, 12] {
        if !periods.contains(&p) {
            periods.push(p);
        }
    }
    let mut cutoffs = vec![0usize];
    if spec.zero_mult > 0 && spec.zero_mult <= 12 {
        cutoffs.push(spec.zero_mult);
    }
    for cutoff in cutoffs {
        for &period in &periods {
            for degree in 1..=k.saturating_sub(1).clamp(1, 4) {
                let need = cutoff + (degree + 1) * period + k;
                let owned;
                let seq = if vals.len() >= need {
                    vals
                } else {
                    owned = eval_seq(coeffs, init, need);
                    &owned
                };
                if seq[..cutoff].iter().any(SignedInt::is_zero)
                    || !(0..k).all(|i| {
                        strided_newton_diffs(seq, cutoff + i, period, degree + 1)[degree + 1]
                            .is_zero()
                    })
                {
                    continue;
                }
                let (mut earliest_zero, mut all_ok) = (None::<usize>, true);
                for r in 0..period {
                    match certify_newton_root_free_nat(&strided_newton_diffs(
                        seq,
                        cutoff + r,
                        period,
                        degree,
                    )) {
                        Ok(()) => {}
                        Err(Some(m0)) => {
                            all_ok = false;
                            if let Some(idx) = m0
                                .checked_mul(period)
                                .and_then(|v| v.checked_add(cutoff + r))
                            {
                                earliest_zero = Some(earliest_zero.map_or(idx, |p| p.min(idx)));
                            }
                        }
                        Err(None) => all_ok = false,
                    }
                }
                if let Some(z_idx) = earliest_zero {
                    if z_idx < 10_000 {
                        if let Some(first) = eval_seq(coeffs, init, z_idx + 1)
                            .iter()
                            .position(SignedInt::is_zero)
                        {
                            return Some(SkolemReport {
                                order: k,
                                verdict: SkolemVerdict::ZeroFound { index: first },
                                smt2_certificate: None,
                            });
                        }
                    }
                    return None;
                }
                if all_ok {
                    return Some(SkolemReport {
                        order: k,
                        verdict: SkolemVerdict::NeverZero {
                            method: SkolemProofKind::CyclotomicQuasiPoly { period, degree },
                            cutoff_n: cutoff,
                            details: format!("Quasi-poly (period={period}, deg={degree}) from n={cutoff} root-free on Z>=0"),
                        },
                        smt2_certificate: None,
                    });
                }
            }
        }
    }
    None
}

pub(super) fn verify_cyclotomic_quasi_poly(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    cutoff_n: usize,
    period: usize,
    degree: usize,
) -> Result<(), String> {
    if period == 0 || degree == 0 || degree > MAX_ORDER {
        return Err("Invalid CyclotomicQuasiPoly parameters".into());
    }
    let k = coeffs.len();
    let seq = eval_seq(coeffs, init, cutoff_n + (degree + 1) * period + k);
    if let Some(j) = seq[..cutoff_n].iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} < cutoff_n {cutoff_n}"));
    }
    for i in 0..k {
        if !strided_newton_diffs(&seq, cutoff_n + i, period, degree + 1)[degree + 1].is_zero() {
            return Err(format!("Non-zero strided difference at offset {i}"));
        }
    }
    for r in 0..period {
        if certify_newton_root_free_nat(&strided_newton_diffs(&seq, cutoff_n + r, period, degree))
            .is_err()
        {
            return Err(format!(
                "Residue r={r} mod {period} not certified root-free on Z>=0"
            ));
        }
    }
    Ok(())
}

// --- Engine 3: RealDominantRoot (Exact Sturm + Cauchy Integral Formula bound) ---
