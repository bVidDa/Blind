use blind_bigint::{Nat, SignedInt};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::d0::MaskKey;
use crate::hierarchy::inductive::feedback_clock::stride_never_hits;
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::region_summary::{build_support_orbit, get_or_build_region_summary};
use crate::hierarchy::{eval_call_fast, eval_region_with_pool};
use crate::literal::step_ops_nat;
use crate::pool::evict::ChildOrbit;
use crate::pool::Pool;
use crate::types::{EvalError, StopResult};

#[inline]
fn mask_from_nats(vals: &[Nat]) -> u64 {
    vals.iter()
        .enumerate()
        .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i))
}

pub(crate) fn build_child_orbit(
    child: &RegionIr,
    sub_in: &[Nat],
    child_sv: usize,
) -> Option<ChildOrbit> {
    let lowered = try_macro_lower_child_flat_direct(child)?;
    let ops = lowered.as_slice();
    if child.width > 24 || ops.len() > 96 {
        return None;
    }
    let has_deltas = ops.iter().any(CompactOp::is_delta);
    let budget = 512usize.min(8192 / ops.len().max(1));
    if !has_deltas {
        let (mut mask, mut seen, mut zeros) =
            (mask_from_nats(sub_in), FxHashMap::default(), Vec::new());
        for at in 0..budget {
            if let Some(prior) = seen.insert(mask, at) {
                return Some(ChildOrbit {
                    prefix: prior,
                    zeros,
                });
            }
            zeros.push((mask & (1u64 << child_sv)) == 0);
            for op in ops {
                let need = (1u64 << op.sources[0])
                    | op.guard_slice().iter().fold(0u64, |m, &g| m | (1u64 << g));
                if (mask & need) == need {
                    mask &= !(1u64 << op.sources[0]);
                    op.target_slice().iter().for_each(|&t| mask |= 1u64 << t);
                }
            }
        }
        return None;
    }
    if sub_in.iter().any(|v| v.bit_len() > 512) {
        return None;
    }
    let mut is_src = vec![false; child.width];
    ops.iter()
        .flat_map(|o| o.src_slice())
        .for_each(|&s| is_src[s as usize] = true);
    let nz = |i: usize, v: &Nat| {
        if is_src[i] || v.is_zero() {
            v.clone()
        } else {
            Nat::ONE
        }
    };
    let mut state: Vec<Nat> = sub_in.iter().enumerate().map(|(i, v)| nz(i, v)).collect();
    let (mut seen, mut zeros) = (FxHashMap::default(), Vec::new());
    for at in 0..budget {
        for (i, v) in state.iter_mut().enumerate() {
            if !is_src[i] {
                *v = Nat::from_u64(u64::from(!v.is_zero()));
            } else if v.bit_len() > 512 {
                return None;
            }
        }
        if let Some(prior) = seen.insert(state.clone(), at) {
            return Some(ChildOrbit {
                prefix: prior,
                zeros,
            });
        }
        zeros.push(state[child_sv].is_zero());
        step_ops_nat(ops, &mut state);
    }
    None
}

/// Parent-clock query wrapping the stripped autonomous driver region & cumulative payment slot.
pub struct ClockQuery<'a> {
    pub driver_region: &'a RegionIr,
    pub driver_init: &'a [Nat],
    pub paid_slot: usize,
}

impl<'a> ClockQuery<'a> {
    pub fn ticks(&self, pool: &mut Pool, steps: &Nat) -> Result<Nat, EvalError> {
        if steps.is_zero() {
            return Ok(Nat::ZERO);
        }
        let res = eval_region_with_pool(pool, self.driver_region, self.driver_init, steps, None)?;
        Ok(res.values[self.paid_slot].clone())
    }

    fn ray_first_tick_reaching(&self, wanted: &Nat, horizon: &Nat) -> Option<Option<Nat>> {
        let ops = self.driver_region.flat_ops()?;
        if ops.len() > 64 || self.driver_region.width > 32 {
            return None;
        }
        let (mut at, mut st) = (Nat::ZERO, self.driver_init.to_vec());
        if &st[self.paid_slot] >= wanted {
            return Some(Some(Nat::ZERO));
        }
        let dz = |a: &Nat, b: &Nat| SignedInt::from_nat(a).sub_ref(&SignedInt::from_nat(b));
        for _ in 0..6 {
            if &at >= horizon {
                return Some(None);
            }
            let rem = horizon.sub_checked(&at).unwrap();
            let mut next = st.clone();
            step_ops_nat(ops, &mut next);
            let d: Vec<_> = next.iter().zip(&st).map(|(a, b)| dz(a, b)).collect();
            if d[self.paid_slot].is_negative() {
                return None;
            }
            if let Some(mk) = rem.sub_u64_checked(1).filter(|x| !x.is_zero()) {
                if let Some((len, _)) = verify_linear_jump(ops, &st, &d, &mk) {
                    let cur_paid = &st[self.paid_slot];
                    if let Some(rate) = d[self.paid_slot].to_nat().filter(|r| !r.is_zero()) {
                        let end_paid = cur_paid.add_ref(&rate.mul_ref(&len));
                        if &end_paid >= wanted {
                            let need = wanted.sub_checked(cur_paid).unwrap_or(Nat::ZERO);
                            let (q, r) = need.div_rem(&rate);
                            let off = if r.is_zero() { q } else { q.add_u64(1) };
                            return Some(Some(at.add_ref(&off)));
                        }
                    }
                    let lz = SignedInt::from_nat(&len);
                    for (sv, di) in st.iter_mut().zip(&d) {
                        *sv = SignedInt::from_nat(sv).add_ref(&di.mul_ref(&lz)).to_nat()?;
                    }
                    at = at.add_ref(&len);
                    continue;
                }
            }
            st = next;
            at = at.add_u64(1);
            if &st[self.paid_slot] >= wanted {
                return Some(Some(at));
            }
        }
        (&at == horizon).then_some(None)
    }

    pub fn first_tick_reaching(
        &self,
        pool: &mut Pool,
        wanted: &Nat,
        horizon: &Nat,
        mut lo: Nat,
    ) -> Result<Option<Nat>, EvalError> {
        if wanted.is_zero() {
            return Ok(Some(Nat::ZERO));
        }
        if lo.is_zero() && horizon.to_u64().is_none_or(|h| h >= 16) {
            if let Some(hit) = self.ray_first_tick_reaching(wanted, horizon) {
                return Ok(hit);
            }
        }
        let mut hi = horizon.clone();
        if lo >= hi {
            return Ok((&self.ticks(pool, &hi)? >= wanted).then_some(hi));
        }
        let mut step = Nat::ONE;
        loop {
            let probe = lo.add_ref(&step).min_ref(&hi).clone();
            if &self.ticks(pool, &probe)? >= wanted {
                hi = probe;
                break;
            }
            if probe == hi {
                return Ok(None);
            }
            lo = probe;
            step = step.mul_ref(&Nat::from_u64(2));
        }
        while lo.add_u64(1) < hi {
            let mid = lo.add_ref(&hi).div_rem_u64(2).0;
            if &self.ticks(pool, &mid)? >= wanted {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        Ok(Some(hi))
    }

    pub fn sample_orbit(
        &self,
        orbit: &ChildOrbit,
        horizon: &Nat,
    ) -> Option<Result<StopResult, EvalError>> {
        if !orbit.zeros.iter().any(|&z| z) {
            return Some(Ok(StopResult::Never));
        }
        let ops = self.driver_region.flat_ops()?;
        if ops.len() > 96 || self.driver_region.width > 40 {
            return None;
        }
        let b = 1024usize.min(16384 / (ops.len() + self.driver_region.width).max(1));
        if !self.driver_region.has_deltas {
            self.sample_modular(ops, orbit, horizon, b)
        } else {
            self.sample_periodic(ops, orbit, horizon, b)
        }
    }

    fn sample_modular(
        &self,
        ops: &[CompactOp],
        orbit: &ChildOrbit,
        horizon: &Nat,
        budget: usize,
    ) -> Option<Result<StopResult, EvalError>> {
        let (pref, modu) = (orbit.prefix as u64, orbit.period() as u64);
        let cap = pref.max(1);
        let pair = |v: &Nat| {
            (
                v.to_u64().map_or(cap, |x| x.min(cap)),
                v.div_rem_u64(modu).1,
            )
        };
        let mut st: Vec<(u64, u64)> = self.driver_init.iter().map(pair).collect();
        let mut seen = FxHashSet::default();
        seen.insert(st.clone());
        let bound = horizon
            .to_u64()
            .map_or(budget as u64, |h| h.min(budget as u64));
        for at in 1..=bound {
            for op in ops {
                let (s, (amt, red)) = (op.sources[0] as usize, st[op.sources[0] as usize]);
                if amt == 0 || op.guard_slice().iter().any(|&g| st[g as usize].0 == 0) {
                    continue;
                }
                st[s] = (0, 0);
                for &t in op.target_slice() {
                    let ti = t as usize;
                    st[ti] = ((st[ti].0 + amt).min(cap), (st[ti].1 + red) % modu);
                }
            }
            let (c, r) = st[self.paid_slot];
            let tick = if c < pref {
                c
            } else {
                pref + (r + modu - (pref % modu)) % modu
            };
            if orbit.empty(&Nat::from_u64(tick)) {
                return Some(Ok(StopResult::Found(Nat::from_u64(at))));
            }
            if !seen.insert(st.clone()) {
                return Some(Ok(StopResult::Never));
            }
        }
        (horizon <= &Nat::from_u64(bound)).then(|| Ok(StopResult::UpTo(horizon.clone())))
    }

    fn sample_periodic(
        &self,
        ops: &[CompactOp],
        orbit: &ChildOrbit,
        horizon: &Nat,
        budget: usize,
    ) -> Option<Result<StopResult, EvalError>> {
        let (mut st, mut prev_d, mut t, mut taken) =
            (self.driver_init.to_vec(), None, Nat::ZERO, 0);
        let dz = |a: &Nat, b: &Nat| SignedInt::from_nat(a).sub_ref(&SignedInt::from_nat(b));
        while &t < horizon && taken < budget.min(32) {
            let mut next = st.clone();
            step_ops_nat(ops, &mut next);
            taken += 1;
            let nt = t.add_u64(1);
            if orbit.empty(&next[self.paid_slot]) {
                return Some(Ok(StopResult::Found(nt)));
            }
            let d: Vec<_> = next.iter().zip(&st).map(|(a, b)| dz(a, b)).collect();
            if prev_d.as_ref() == Some(&d) {
                let rem = horizon.sub_checked(&t).unwrap().sub_u64_checked(1);
                if let Some((jump, unb)) = rem
                    .filter(|x| !x.is_zero())
                    .and_then(|mk| verify_linear_jump(ops, &st, &d, &mk))
                {
                    let inc = d[self.paid_slot].to_nat()?;
                    if let Some(j) = orbit.stride_nat(&st[self.paid_slot], &inc, &Nat::ONE, &jump) {
                        return Some(Ok(StopResult::Found(t.add_ref(&j))));
                    }
                    if unb
                        && t.add_ref(&jump) == *horizon
                        && stride_never_hits(orbit, &st[self.paid_slot], &inc)
                    {
                        return Some(Ok(StopResult::Never));
                    }
                    t = t.add_ref(&jump);
                    let jz = SignedInt::from_nat(&jump);
                    for (sv, di) in st.iter_mut().zip(&d) {
                        *sv = SignedInt::from_nat(sv).add_ref(&di.mul_ref(&jz)).to_nat()?;
                    }
                    prev_d = None;
                    continue;
                }
            }
            (prev_d, st, t) = (Some(d), next, nt);
        }
        (&t == horizon).then(|| Ok(StopResult::UpTo(horizon.clone())))
    }
}

pub(crate) fn verify_linear_jump(
    ops: &[CompactOp],
    s: &[Nat],
    d: &[SignedInt],
    max_k: &Nat,
) -> Option<(Nat, bool)> {
    type Z = SignedInt;
    let (mut km, mut unb) = (max_k.clone(), true);
    let mut cap = |a0: &Z, a1: &Z| -> Option<()> {
        (!a0.is_negative()).then_some(())?;
        if a1.is_negative() {
            unb = false;
            let b = a0.div_floor(&a1.neg_ref()).to_nat().unwrap();
            (!b.is_zero()).then_some(())?;
            km = km.min_ref(&b).clone();
        }
        Some(())
    };
    let mut cur: Vec<[Z; 2]> = s
        .iter()
        .zip(d)
        .map(|(v, x)| [Z::from_nat(v), x.clone()])
        .collect();
    cur.iter().try_for_each(|[c0, c1]| cap(c0, c1))?;
    for op in ops {
        if op
            .guard_slice()
            .iter()
            .any(|&g| cur[g as usize].iter().all(Z::is_zero))
        {
            continue;
        }
        for &g in op.guard_slice() {
            let [g0, g1] = &cur[g as usize];
            (!g0.is_zero()).then_some(())?;
            cap(&g0.sub_ref(&Z::ONE), g1)?;
        }
        let [a0, a1] = if op.is_delta() {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let (d0, d1) = (cur[a][0].sub_ref(&cur[b][0]), cur[a][1].sub_ref(&cur[b][1]));
            let (lo, hi, c0, c1) = if d0.is_negative() {
                (a, b, d0.neg_ref(), d1.neg_ref())
            } else {
                (b, a, d0, d1)
            };
            cap(&c0, &c1)?;
            let m = core::mem::replace(&mut cur[lo], [Z::ZERO, Z::ZERO]);
            cur[hi] = [cur[hi][0].sub_ref(&m[0]), cur[hi][1].sub_ref(&m[1])];
            m
        } else {
            core::mem::replace(&mut cur[op.sources[0] as usize], [Z::ZERO, Z::ZERO])
        };
        for &t in op.target_slice() {
            let c = &mut cur[t as usize];
            *c = [c[0].add_ref(&a0), c[1].add_ref(&a1)];
        }
    }
    let ok = cur
        .iter()
        .zip(s.iter().zip(d))
        .all(|([c0, c1], (sv, dv))| c0 == &Z::from_nat(sv).add_ref(dv) && c1 == dv);
    ok.then(|| (km.add_u64(1), unb))
}

fn var_targeted_in_region(region: &RegionIr, v: u32) -> bool {
    region.items.iter().any(|it| match it {
        RegionItem::FlatBlock(ops) => ops.iter().any(|o| o.target_slice().contains(&v)),
        RegionItem::CallNode {
            counter,
            child,
            local_to_parent: l2p,
            ..
        } => {
            *counter == Some(v)
                || l2p
                    .iter()
                    .enumerate()
                    .any(|(li, &pv)| pv == v && var_targeted_in_region(child, li as u32))
        }
    })
}

/// Observe `stop_variable` inside an autonomous child using `ClockQuery` + cached `ChildOrbit`.
pub fn resolve_autonomous_child_stop(
    pool: &mut Pool,
    clock: &ClockQuery<'_>,
    child: &RegionIr,
    sub_in: &[Nat],
    child_sv: usize,
    horizon: &Nat,
) -> Result<Option<StopResult>, EvalError> {
    if !child.ports.consumes().contains(&(child_sv as u32)) {
        return Ok(Some(StopResult::Never));
    }
    if sub_in[child_sv].is_zero() {
        return Ok(Some(StopResult::Found(Nat::ZERO)));
    }
    let summary = get_or_build_region_summary(pool, child);
    let mask = if child.width <= 64 {
        mask_from_nats(sub_in)
    } else {
        0
    };
    if child.width <= 24 {
        if let Some(res) = build_support_orbit(pool, child, sub_in, child_sv)
            .and_then(|o| clock.sample_orbit(&o, horizon))
        {
            return Ok(Some(res?));
        }
    }
    let upto = || Ok(Some(StopResult::UpTo(horizon.clone())));
    let limit = clock.ticks(pool, horizon)?;
    if limit.is_zero() {
        return upto();
    }
    let absorbing = summary.is_absorbing(child_sv)
        || !child.ports.writes().contains(&(child_sv as u32))
        || (child_sv >= 64 && !var_targeted_in_region(child, child_sv as u32));
    if child_sv < 64 && ((summary.support.d0_exact_mask >> child_sv) & 1) != 0 {
        let sg_opt = summary
            .support
            .flat_support_hash
            .and_then(|sh| pool.get_support(&sh).cloned())
            .or_else(|| {
                (!child.has_deltas && !child.has_guards && !child.has_calls && child.width <= 64)
                    .then(|| pool.get_or_build_support_for_d0(child))
            });
        if let Some(mut sg) = sg_opt {
            match sg.first_zero(&MaskKey::from_u64(mask), child_sv) {
                StopResult::Never => return Ok(Some(StopResult::Never)),
                StopResult::Found(z) if absorbing => {
                    if z > limit {
                        return upto();
                    }
                    return Ok(Some(
                        clock
                            .first_tick_reaching(pool, &z, horizon, Nat::ZERO)?
                            .map_or_else(|| StopResult::UpTo(horizon.clone()), StopResult::Found),
                    ));
                }
                _ => {}
            }
        }
    }
    let (mut cur_tick, mut prior_root, mut cur_sub) = (Nat::ZERO, Nat::ZERO, sub_in.to_vec());
    for _ in 0..8 {
        let rem = limit.sub_checked(&cur_tick).unwrap();
        if rem.is_zero() {
            return upto();
        }
        let delta = match eval_call_fast(pool, child, &cur_sub, &rem, Some(child_sv))?.first_zero {
            StopResult::Found(d) => d,
            StopResult::Never => return Ok(Some(StopResult::Never)),
            StopResult::UpTo(u) if u == rem => return upto(),
            StopResult::UpTo(_) => return Ok(None),
        };
        let wanted = cur_tick.add_ref(&delta);
        let Some(root) = clock.first_tick_reaching(pool, &wanted, horizon, prior_root.clone())?
        else {
            return upto();
        };
        let actual = clock.ticks(pool, &root)?;
        if actual == wanted || absorbing {
            return Ok(Some(StopResult::Found(root)));
        }
        let dt = actual.sub_checked(&cur_tick).unwrap();
        cur_sub = eval_call_fast(pool, child, &cur_sub, &dt, None)?.values;
        if cur_sub[child_sv].is_zero() {
            return Ok(Some(StopResult::Found(root)));
        }
        (prior_root, cur_tick) = (root, actual);
    }
    Ok(None)
}
