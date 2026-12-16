//! Exact Pisano-Fibonacci doubling macro-epoch accelerator for `GeneralL0` programs.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::CompactOp;

use crate::l0::phase::eval_l0_collaborative;
use crate::l0::resources::{combine_tail_checked, mk_res, stopped_res};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

/// Exact affine form `c[0]*q + c[1]*j + c[2]*r + c[3]*r' + c[4] + S_{sink}`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Sym([i128; 5], Option<u8>);

impl Sym {
    const Z: Self = Self([0; 5], None);
    fn comb(self, o: Self, add: bool) -> Option<Self> {
        let sk = match (add, self.1, o.1) {
            (true, None, s) | (true, s, None) | (false, s, None) => s,
            (false, Some(a), Some(b)) if a == b => None,
            _ => return None,
        };
        let mut c = [0i128; 5];
        for k in 0..5 {
            let (a, b) = (self.0[k], o.0[k]);
            c[k] = if add {
                a.checked_add(b)?
            } else {
                a.checked_sub(b)?
            };
        }
        Some(Self(c, sk))
    }
    /// Global min on `dom`: `0 = Pass1`, `1 = Drain`, `2 = Bounce (r' >= 1)`.
    fn min_v(self, dom: u8, m: i128, smin: u16) -> Option<i128> {
        let ([q, j, r, p, c0], m1) = (self.0, m - 1);
        let qj = if dom == 1 {
            (q >= 0 && q.checked_add(j)? >= 0).then(|| q.checked_mul(2))??
        } else {
            (q >= 0 && j == 0).then_some(q)?
        };
        let pm = p.min(0).checked_mul(m1)?;
        let rp = if dom == 2 && p >= 0 { p } else { pm };
        let s = self.1.map_or(0, |k| i128::from((smin >> k) & 1));
        qj.checked_add(r.min(0).checked_mul(m1)?)?
            .checked_add(rp)?
            .checked_add(c0)?
            .checked_add(s)
    }
    fn eval(self, v: [&Nat; 4], base: &[Nat]) -> Option<Nat> {
        let mut a = SignedInt::from_i128(self.0[4]);
        for (k, &x) in v.iter().enumerate() {
            if self.0[k] != 0 && !x.is_zero() {
                a = a.add_ref(&SignedInt::from_i128(self.0[k]).mul_ref(&SignedInt::from_nat(x)));
            }
        }
        if let Some(sk) = self.1 {
            a = a.add_ref(&SignedInt::from_nat(&base[sk as usize]));
        }
        a.to_nat()
    }
}

fn step_sym(ops: &[CompactOp], st: &mut [Sym], dom: u8, m: i128, smin: u16) -> Option<()> {
    let mv = |x: Sym| x.min_v(dom, m, smin);
    let le = |a: Sym, b: Sym| b.comb(a, false).filter(|&d| mv(d).is_some_and(|v| v >= 0));
    for op in ops {
        let gs = op.guard_slice();
        if gs.iter().any(|&g| st[g as usize] == Sym::Z) {
            continue;
        }
        if gs.iter().any(|&g| mv(st[g as usize]).is_none_or(|v| v < 1)) {
            return None;
        }
        let amt = if !op.is_delta() || op.sources[0] == op.sources[1] {
            core::mem::replace(&mut st[op.sources[0] as usize], Sym::Z)
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let (lo, hi, d) = le(st[s0], st[s1])
                .map(|d| (s0, s1, d))
                .or_else(|| le(st[s1], st[s0]).map(|d| (s1, s0, d)))?;
            st[hi] = d;
            core::mem::replace(&mut st[lo], Sym::Z)
        };
        for &t in op.target_slice() {
            st[t as usize] = st[t as usize].comb(amt, true)?;
        }
    }
    Some(())
}

struct Plan((u64, usize, usize, u16), Vec<Sym>, Vec<Sym>, Vec<Sym>);

impl Plan {
    fn matches(&self, st: &[Nat]) -> bool {
        let (m, xv, rv, smin) = self.0;
        if st[rv].to_u64().is_none_or(|v| v >= m) {
            return false;
        }
        let (q, rpu) = st[xv].div_rem_u64(m);
        let rp = Nat::from_u64(rpu);
        self.1.iter().enumerate().all(|(i, &t)| match t.1 {
            Some(sk) => (smin >> i) & 1 == 0 || !st[sk as usize].is_zero(),
            None => t.eval([&q, &Nat::ZERO, &st[rv], &rp], st).as_ref() == Some(&st[i]),
        })
    }
}

fn ev(es: &[Sym], v: [&Nat; 4], st: &[Nat], b: &BitBudget) -> Result<Vec<Nat>, EvalError> {
    let out: Vec<Nat> = es.iter().map(|e| e.eval(v, st).unwrap()).collect();
    check_state_budget(&out, b)?;
    Ok(out)
}

fn step1(
    ops: &[CompactOp],
    st: &mut [Nat],
    dr: &mut (Nat, Nat),
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let prev = st.to_vec();
    step_ops_nat(ops, st);
    check_state_budget(st, bgt)?;
    *dr = (dr.0.add_u64(1), dr.1.sub_u64_checked(1).unwrap());
    if sv.is_some_and(|i| st[i].is_zero()) {
        return Ok(Some(stopped_res(st.to_vec(), dr.0.clone())));
    }
    Ok((st == prev.as_slice())
        .then(|| mk_res(st.to_vec(), dr.0.add_ref(&dr.1), StopResult::Never, false)))
}

fn to_i(x: &Nat) -> Option<i128> {
    x.to_u128().and_then(|v| i128::try_from(v).ok())
}

fn build_plan(
    ops: &[CompactOp],
    mx: (u64, usize),
    d: &[i128],
    ep: (&[Nat], &[Nat]),
) -> Option<Plan> {
    let ((m, xv), (ea, eb)) = (mx, ep);
    let (w, (qa, rb)) = (ea.len(), ea[xv].div_rem_u64(m));
    if qa.is_zero() || rb == 0 {
        return None;
    }
    let (mi, rp_n) = (i128::from(m), Nat::from_u64(rb));
    'rv: for rv in 0..w {
        let ra = match ea[rv].to_u64() {
            Some(v) if rv != xv && v < m && eb[rv].to_u64() == Some(rb) => v,
            _ => continue,
        };
        let (mut tmpl, mut smin) = (Vec::with_capacity(w), 0u16);
        for i in 0..w {
            let (ua, ub) = (ea[i].to_u64(), eb[i].to_u64());
            let s = if i == xv {
                Sym([mi, 0, 0, 1, 0], None)
            } else if i == rv || (ua == Some(ra) && ub == Some(rb)) {
                Sym([0, 0, 1, 0, 0], None)
            } else if ua == Some(m - ra) && ub == Some(m - rb) {
                Sym([0, 0, -1, 0, mi], None)
            } else if ea[i] == eb[i] {
                let Some(c0) = to_i(&ea[i]) else { continue 'rv };
                Sym([0, 0, 0, 0, c0], None)
            } else if eb[i] > ea[i] {
                smin |= u16::from(!eb[i].is_zero()) << i;
                Sym([0; 5], Some(i as u8))
            } else {
                continue 'rv;
            };
            tmpl.push(s);
        }
        let mut d1 = tmpl.clone();
        if step_sym(ops, &mut d1, 0, mi, smin).is_none() {
            continue;
        }
        let mk_d = |(&s, &dv): (&Sym, &i128)| Sym([s.0[0], dv, s.0[2], s.0[3], s.0[4]], s.1);
        let d_step: Vec<Sym> = d1.iter().zip(d).map(mk_d).collect();
        let mut dr = d_step.clone();
        if step_sym(ops, &mut dr, 1, mi, smin).is_none()
            || !(0..w).all(|i| d_step[i].comb(Sym([0, 0, 0, 0, d[i]], None), true) == Some(dr[i]))
        {
            continue;
        }
        let sub = |s: &Sym| {
            let [q, j, r, p, c] = s.0;
            Some(Sym([q.checked_add(j)?, 0, r, p, c.checked_sub(j)?], s.1))
        };
        let Some(mut b_out) = d_step.iter().map(sub).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let ok_b = |s: Sym| s.min_v(2, mi, smin).is_some_and(|v| v >= 0);
        let b_ok = step_sym(ops, &mut b_out, 2, mi, smin).is_some()
            && b_out[xv].1.is_none()
            && b_out[xv].0[0] > mi
            && ok_b(b_out[xv])
            && b_out[rv] == Sym([0, 0, 0, 1, 0], None)
            && (0..w).all(|i| match (i == xv || i == rv, tmpl[i].1) {
                (true, _) => true,
                (false, Some(sk)) => b_out[i].1 == Some(sk) && ok_b(Sym(b_out[i].0, None)),
                (false, None) => {
                    b_out[i] == Sym([tmpl[i].0[0], 0, 0, tmpl[i].0[2], tmpl[i].0[4]], None)
                }
            });
        let args = [&qa, &Nat::ZERO, &ea[rv], &rp_n];
        let conc: Option<Vec<Nat>> = b_out.iter().map(|e| e.eval(args, ea)).collect();
        if b_ok && conc.as_deref() == Some(eb) {
            return Some(Plan((m, xv, rv, smin), tmpl, d_step, b_out));
        }
    }
    None
}

enum Disc {
    Plan(Plan, Vec<Nat>, (Nat, Nat)),
    Done(EvalResult),
    None,
}

fn discover(
    ops: &[CompactOp],
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Disc, EvalError> {
    let (mut st, mut dr) = (init.to_vec(), (Nat::ZERO, steps.clone()));
    let (mut p2, mut p1, mut s0, mut s1) = (st.clone(), st.clone(), st.clone(), st.clone());
    let (mut prev_d, mut streak) = (None::<Vec<i128>>, 0usize);
    let (mut run, mut eps) = (None::<(usize, u64, Vec<i128>)>, Vec::<Vec<Nat>>::new());
    for _ in 0..72 {
        if dr.1.is_zero() {
            return Ok(Disc::None);
        }
        let prev = st.clone();
        if let Some(r) = step1(ops, &mut st, &mut dr, sv, bgt)? {
            return Ok(Disc::Done(r));
        }
        let df = |(x, y): (&Nat, &Nat)| to_i(y)?.checked_sub(to_i(x)?);
        let cd: Option<Vec<_>> = prev.iter().zip(&st).map(df).collect();
        if run.is_none() {
            if cd.is_some() && cd == prev_d {
                streak += 1;
            } else {
                (s0, s1, prev_d, streak) = (p2.clone(), prev.clone(), cd.clone(), 1);
            }
            if streak >= 3 {
                let d1 = cd.clone().unwrap();
                let negs: Vec<_> = d1.iter().enumerate().filter(|&(_, &v)| v < 0).collect();
                if negs.len() == 1 && (2..=(1u64 << 50)).contains(&((-negs[0].1) as u64)) {
                    eps.extend([s0.clone(), s1.clone()]);
                    run = Some((negs[0].0, (-negs[0].1) as u64, d1));
                }
            }
        }
        (p2, p1) = (p1, st.clone());
        let Some((xv, m, ref d)) = run else { continue };
        if cd.as_deref() != Some(d.as_slice()) {
            for ea in &eps {
                if let Some(p) = build_plan(ops, (m, xv), d, (ea, &st)).filter(|p| p.matches(&st)) {
                    return Ok(Disc::Plan(p, st, dr));
                }
            }
            if eps.len() < 6 {
                eps.push(st.clone());
            }
        }
    }
    Ok(Disc::None)
}

/// Evaluate a flat `GeneralL0` component via exact Pisano-Fibonacci macro-epoch acceleration.
pub fn try_eval_pisano_macro(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if init.len() != w || sv.is_some_and(|v| v >= w) {
        return Err(EvalError::InvalidInput(
            "invalid Pisano state or stop variable".into(),
        ));
    }
    check_state_budget(init, bgt)?;
    if sv.is_some_and(|v| init[v].is_zero()) {
        return Ok(Some(stopped_res(init.to_vec(), Nat::ZERO)));
    }
    try_eval_pisano_after_initial_check(ops, w, init, steps, sv, bgt)
}

/// Pool has already checked the state budget, width and STOP at this boundary.
pub(crate) fn try_eval_pisano_after_initial_check(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty()
        || ops.len() > 16
        || w == 0
        || w > 16
        || steps.to_u64().is_some_and(|t| t <= 16)
    {
        return Ok(None);
    }
    let (plan, mut st, mut dr) = match discover(ops, init, steps, sv, bgt)? {
        Disc::Done(r) => return Ok(Some(r)),
        Disc::None => return Ok(None),
        Disc::Plan(p, s, dr) => (p, s, dr),
    };
    let (m, xv, rv, _) = plan.0;
    for _ in 0..512 {
        if dr.1.is_zero() {
            break;
        }
        let (q, rpu) = st[xv].div_rem_u64(m);
        let (r, rp) = (st[rv].clone(), Nat::from_u64(rpu));
        if !q.is_zero() {
            if let Some(si) = sv {
                let Some(v1) = plan.2[si].eval([&q, &Nat::ZERO, &r, &rp], &st) else {
                    break;
                };
                let dsi = plan.2[si].0[1];
                let hit = if v1.is_zero() {
                    Some(Nat::ZERO)
                } else if dsi < 0 {
                    let (zj, zr) = v1.div_rem_u64((-dsi) as u64);
                    (zr == 0 && !zj.is_zero() && zj < *q.min_ref(&dr.1)).then_some(zj)
                } else {
                    None
                };
                if let Some(zj) = hit {
                    let s = ev(&plan.2, [&q, &zj, &r, &rp], &st, bgt)?;
                    return Ok(Some(stopped_res(s, dr.0.add_ref(&zj).add_u64(1))));
                }
            }
            let k = if dr.1 <= q { dr.1.clone() } else { q.clone() };
            let je = k.sub_u64_checked(1).unwrap();
            if dr.1 > q && rpu > 0 {
                if bgt.max_value_bits.is_some() {
                    let _ = ev(&plan.2, [&q, &je, &r, &rp], &st, bgt)?;
                }
                st = ev(&plan.3, [&q, &Nat::ZERO, &r, &rp], &st, bgt)?;
                let ep = q.add_u64(1);
                dr = (dr.0.add_ref(&ep), dr.1.sub_checked(&ep).unwrap());
                if sv.is_some_and(|i| st[i].is_zero()) {
                    return Ok(Some(stopped_res(st, dr.0)));
                }
                continue;
            }
            st = ev(&plan.2, [&q, &je, &r, &rp], &st, bgt)?;
            dr = (dr.0.add_ref(&k), dr.1.sub_checked(&k).unwrap());
            if dr.1.is_zero() {
                break;
            }
        }
        if let Some(r) = step1(ops, &mut st, &mut dr, sv, bgt)? {
            return Ok(Some(r));
        }
        if !plan.matches(&st) {
            break;
        }
    }
    if !dr.1.is_zero() {
        let tail = eval_l0_collaborative(ops, w, &st, &dr.1, sv, bgt, true)?;
        return Ok(Some(combine_tail_checked(ops, w, sv, bgt, &dr.0, tail)));
    }
    let fz = sv.map_or(StopResult::Never, |_| StopResult::UpTo(dr.0.clone()));
    Ok(Some(mk_res(st, dr.0, fz, false)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{literal::eval_region_literal, Pool};
    use blind_codec::{decode, Limits};
    use blind_ir::lower_tree;

    fn dec(pid: u64) -> Option<std::sync::Arc<blind_ir::RegionIr>> {
        lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).ok()?).ok()
    }
    fn run(o: &[CompactOp], st: &[Nat], t: u64, sv: Option<usize>) -> Option<EvalResult> {
        let (n, b) = (Nat::from_u64(t), BitBudget::default());
        try_eval_pisano_macro(o, st.len(), st, &n, sv, &b).unwrap()
    }
    fn eq(a: &EvalResult, b: &EvalResult) {
        assert_eq!(a.values, b.values);
        assert_eq!((&a.steps, a.terminated), (&b.steps, b.terminated));
    }

    #[test]
    fn pisano_initial_zero_precedes_the_first_pass() {
        let ir = dec(2).unwrap();
        let st = [Nat::ZERO, Nat::from_u64(1)];
        for horizon in [0, 1, 17, u64::MAX] {
            let actual = run(ir.flat_ops().unwrap(), &st, horizon, Some(0)).unwrap();
            assert_eq!(actual.first_zero, StopResult::Found(Nat::ZERO));
            assert_eq!(actual.steps, Nat::ZERO);
            assert_eq!(actual.values, st);
            assert!(actual.terminated);
        }
    }

    #[test]
    fn pisano_halting_t1e15_and_differential_50() {
        let (bgt, nat, t15) = (BitBudget::default(), Nat::from_u64, 1_000_000_000_000_000);
        let ir78 = dec(78_762_399).unwrap();
        let o78 = ir78.flat_ops().unwrap();
        let fz = |iv: [u64; 5], t| run(o78, &iv.map(nat), t, Some(0)).unwrap().first_zero;
        assert_eq!(fz([7, 11, 3, 5, 13], 20_000), StopResult::Found(nat(6_943)));
        let exp31 = StopResult::Found(nat(31_532));
        assert_eq!(fz([11, 13, 17, 19, 23], 50_000), exp31);
        let mut tight = bgt;
        tight.max_value_bits = Some(30);
        let t15n = nat(t15);
        for (pid, iv, check_bgt) in [
            (70_641_663u64, [7u64, 11, 3, 5, 13], true),
            (97_457_252, [11, 13, 17, 19, 23], false),
        ] {
            let (ir, st) = (dec(pid).unwrap(), iv.map(nat).to_vec());
            let ops = ir.flat_ops().unwrap();
            let r = run(ops, &st, t15, None).unwrap();
            let p = Pool::default().evaluate(&ir, &st, &t15n, None).unwrap();
            assert_eq!((r.steps, r.values), (t15n.clone(), p.values));
            if check_bgt {
                let err = try_eval_pisano_macro(ops, st.len(), &st, &t15n, None, &tight);
                assert!(err.is_err());
            }
        }
        let cases: [(u64, &[u64]); 4] = [
            (78_762_399, &[7, 11, 3, 5, 13]),
            (70_641_663, &[7, 11, 3, 5, 13]),
            (97_457_252, &[11, 13, 17, 19, 23]),
            (97_509_092, &[11, 13, 17, 19, 23, 5]),
        ];
        for (pid, iv) in cases {
            let ir = dec(pid).unwrap();
            let ops = ir.flat_ops().unwrap();
            let init: Vec<Nat> = iv.iter().copied().map(nat).collect();
            let (mut cur, mut fz0) = (init.clone(), None);
            for t in 1u64..=5_000 {
                step_ops_nat(ops, &mut cur);
                if fz0.is_none() && cur[0].is_zero() {
                    fz0 = Some(t);
                }
                if t <= 60 || t % 29 == 0 || t == 5_000 {
                    if let Some(r) = run(ops, &init, t, None) {
                        assert_eq!(r.values, cur, "PID {pid} T={t}");
                    }
                }
            }
            let r = run(ops, &init, 5_000, Some(0)).unwrap();
            let exp = fz0.map_or(StopResult::UpTo(nat(5_000)), |x| StopResult::Found(nat(x)));
            assert_eq!(r.first_zero, exp);
        }
        let (mut pool, mut n, t120) = (Pool::default(), 0usize, nat(120));
        for p in 10_000_000u64..10_000_400 {
            if n >= 50 {
                break;
            }
            let Some(ir) = dec(p) else { continue };
            let Some(ops) = ir.flat_ops() else { continue };
            if ir.width == 0 || ir.width > 12 || !ops.iter().any(CompactOp::is_delta) {
                continue;
            }
            let init: Vec<Nat> = (0..ir.width)
                .map(|i| nat((p + i as u64 * 7) % 13 + 1))
                .collect();
            let lit = eval_region_literal(&ir, &init, &t120, Some(0), &bgt).unwrap();
            eq(&pool.evaluate(&ir, &init, &t120, Some(0)).unwrap(), &lit);
            if let Some(pa) = run(ops, &init, 120, Some(0)) {
                eq(&pa, &lit);
            }
            n += 1;
        }
        assert_eq!(n, 50);
    }
}
