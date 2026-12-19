use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use super::feedback_split::try_run_split;
use super::l2_compose::{
    const_poly, div_ex, fit_polys, np_off, np_scale, poly_fence_horizon, poly_sv_check,
    sym_eval_call_poly, try_proj_cycle_multi_phase, z, Z,
};
use crate::hierarchy::{eval_call_fast, step_region_with_pool};
use crate::l0::dynamic::NewtonPoly;
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

fn is_const_np(p: &NewtonPoly) -> bool {
    p.c[1..].iter().all(Z::is_zero)
}

const MAX_OPS: usize = 256;

fn cop(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

enum BodyOp {
    Flat(CompactOp),
    Call(CallInfo),
}
struct CallInfo {
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    child: Arc<RegionIr>,
    local_to_parent: Vec<usize>,
    body: Vec<BodyOp>,
    flat: Option<Vec<CompactOp>>,
}

fn build_body(r: &RegionIr, map: &[u32], depth: usize, cnt: &mut usize) -> Option<Vec<BodyOp>> {
    if depth > 8 {
        return None;
    }
    let mut out = Vec::new();
    for item in &r.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                *cnt += ops.len();
                if *cnt > MAX_OPS {
                    return None;
                }
                out.extend(ops.iter().map(|op| BodyOp::Flat(op.remap(map))));
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                *cnt += 2;
                if *cnt > MAX_OPS {
                    return None;
                }
                let cm: Vec<_> = local_to_parent.iter().map(|&p| map[p as usize]).collect();
                let body = build_body(child, &cm, depth + 1, cnt)?;
                let flat = body
                    .iter()
                    .map(|op| match op {
                        BodyOp::Flat(c) => Some(*c),
                        _ => None,
                    })
                    .collect();
                let (t, g, k) = (
                    map[*timer as usize] as usize,
                    guard.map(|x| map[x as usize] as usize),
                    counter.map(|x| map[x as usize] as usize),
                );
                let l2p = cm.into_iter().map(|v| v as usize).collect();
                out.push(BodyOp::Call(CallInfo {
                    timer: t,
                    guard: g,
                    counter: k,
                    child: Arc::clone(child),
                    local_to_parent: l2p,
                    body,
                    flat,
                }));
            }
        }
    }
    Some(out)
}

fn adj<T>(arr: &mut [T], op: &CompactOp, amt: &T, sub: fn(&T, &T) -> T, add: fn(&T, &T) -> T) {
    for &s in op.src_slice() {
        arr[s as usize] = sub(&arr[s as usize], amt);
    }
    for &t in op.target_slice() {
        arr[t as usize] = add(&arr[t as usize], amt);
    }
}

type Tr<'a> = (&'a mut Vec<Z>, &'a mut Vec<(NewtonPoly, Z)>);

struct SymReplay<'a> {
    pool: &'a mut Pool,
    vals: Vec<NewtonPoly>,
    last: Nat,
    fenced: bool,
    work: usize,
}

impl<'a> SymReplay<'a> {
    fn new(pool: &'a mut Pool, vals: Vec<NewtonPoly>, last: Nat) -> Self {
        Self {
            pool,
            vals,
            last,
            fenced: false,
            work: 4096,
        }
    }
    fn fence(&mut self, p: &NewtonPoly) -> Result<(), ()> {
        if let Some(h) = poly_fence_horizon(p, &self.last)? {
            self.fenced = true;
            self.last = self.last.min_ref(&h).clone();
        }
        Ok(())
    }
    fn pos(&mut self, p: &NewtonPoly) -> Result<bool, ()> {
        if !p.c[0].is_zero() {
            self.fence(&np_off(p, &z(-1)))?;
            return Ok(true);
        }
        if let Some(i) = (1..p.c.len()).find(|&i| !p.c[i].is_zero()) {
            self.last = self.last.min_ref(&Nat::from_u64((i - 1) as u64)).clone();
            self.fenced = true;
        }
        Ok(false)
    }
    fn off(&mut self, g: Option<usize>) -> bool {
        g.is_some_and(|v| !matches!(self.pos(&self.vals[v].clone()), Ok(true)))
    }
    fn row(&mut self, op: &CompactOp, mut tr: Option<Tr<'_>>) -> Result<(), ()> {
        for &g in op.guard_slice() {
            let p = self.vals[g as usize].clone();
            if let Some((i, cs)) = &mut tr {
                let s = i[g as usize].clone();
                if p.c[0].is_zero() {
                    cs.extend([(p.clone(), s.clone()), (np_scale(&p, &z(-1)), s.neg_ref())]);
                    return Ok(());
                }
                cs.push((np_off(&p, &z(-1)), s));
            } else if !self.pos(&p)? {
                return Ok(());
            }
        }
        let mut a = op.sources[0] as usize;
        if op.is_delta() {
            let b = op.sources[1] as usize;
            let (vb, va) = (&self.vals[b], &self.vals[a]);
            let sw = tr.as_ref().map_or_else(
                || vb.c < va.c,
                |(i, _)| (&vb.c[0], &i[b], &vb.c[1..]) < (&va.c[0], &i[a], &va.c[1..]),
            );
            let (lo, hi) = if sw { (b, a) } else { (a, b) };
            a = lo;
            let diff = self.vals[hi].sub_ref(&self.vals[lo]);
            if let Some((i, cs)) = &mut tr {
                cs.push((diff, i[hi].sub_ref(&i[lo])));
            } else {
                self.fence(&diff)?;
            }
        }
        let amt = self.vals[a].clone();
        adj(
            &mut self.vals,
            op,
            &amt,
            NewtonPoly::sub_ref,
            NewtonPoly::add_ref,
        );
        if let Some((i, _)) = tr {
            let r = i[a].clone();
            adj(i, op, &r, Z::sub_ref, Z::add_ref);
        }
        Ok(())
    }
    #[allow(clippy::too_many_arguments)]
    fn finish_translate(
        &mut self,
        call: &CallInfo,
        quota: &NewtonPoly,
        split: bool,
        saved: Vec<NewtonPoly>,
        mot: Vec<Z>,
        inn: Vec<Z>,
        cons: Vec<(NewtonPoly, Z)>,
    ) -> Option<NewtonPoly> {
        let chg = core::mem::replace(&mut self.vals, saved);
        if inn != mot
            || chg
                .iter()
                .zip(&self.vals)
                .zip(&mot)
                .any(|((c, p), dx)| c != &np_off(p, dx))
        {
            return None;
        }
        let mut cands = vec![quota.clone()];
        for (idx, (cv, sl)) in cons.iter().enumerate() {
            if sl.is_negative() && (split || (idx == 0 && call.guard.is_some())) {
                let d = sl.neg_ref();
                let k0 = if split {
                    Some(cv.c[0].div_floor(&d).add_ref(&Z::ONE))
                } else {
                    div_ex(&cv.c[0].add_ref(&Z::ONE), &d)
                };
                if let (Some(k0), Some(rest)) = (
                    k0,
                    cv.c[1..]
                        .iter()
                        .map(|c| div_ex(c, &d))
                        .collect::<Option<Vec<_>>>(),
                ) {
                    let mut kc = vec![k0];
                    kc.extend(rest);
                    cands.push(NewtonPoly { c: kc });
                }
            }
        }
        let paid = cands.iter().min_by(|a, b| a.c.cmp(&b.c)).unwrap().clone();
        let (ol, of, ft) = (self.last.clone(), self.fenced, np_off(&paid, &z(-1)));
        let ok = self.fence(&ft).is_ok()
            && cands
                .iter()
                .all(|o| o == &paid || self.fence(&o.sub_ref(&paid)).is_ok())
            && cons.iter().all(|(c, s)| {
                self.fence(c).is_ok()
                    && (s.is_zero() || self.fence(&c.add_ref(&np_scale(&ft, s))).is_ok())
            });
        if !ok {
            (self.last, self.fenced) = (ol, of);
            return None;
        }
        for (v, dx) in mot.iter().enumerate() {
            if !dx.is_zero() {
                self.vals[v] = self.vals[v].add_ref(&np_scale(&paid, dx));
            }
        }
        Some(paid)
    }
    fn translate(
        &mut self,
        call: &CallInfo,
        quota: &NewtonPoly,
        split: bool,
    ) -> Result<Option<NewtonPoly>, ()> {
        let rows = call.flat.as_deref().ok_or(())?;
        self.work = self.work.checked_sub(2 * rows.len() + 1).ok_or(())?;
        let saved = self.vals.clone();
        let mut lit: Vec<_> = saved
            .iter()
            .map(|q| q.c[0].to_nat().ok_or(()))
            .collect::<Result<_, _>>()?;
        step_ops_nat(rows, &mut lit);
        let mot: Vec<_> = lit
            .iter()
            .zip(&saved)
            .map(|(b, a)| Z::from_nat(b).sub_ref(&a.c[0]))
            .collect();
        let (mut inn, mut cons) = (mot.clone(), Vec::new());
        if let Some(g) = call.guard {
            cons.push((np_off(&saved[g], &z(-1)), inn[g].clone()));
        }
        for op in rows {
            self.row(op, Some((&mut inn, &mut cons)))?;
        }
        Ok(self.finish_translate(call, quota, split, saved, mot, inn, cons))
    }
    fn translate_nested(&mut self, call: &CallInfo, quota: &NewtonPoly) -> Option<NewtonPoly> {
        let saved = self.vals.clone();
        let (ol, of) = (self.last.clone(), self.fenced);
        if self.run(&call.body).is_err() {
            (self.vals, self.last, self.fenced) = (saved, ol, of);
            return None;
        }
        let dqs: Vec<_> = self
            .vals
            .iter()
            .zip(&saved)
            .map(|(a, b)| a.sub_ref(b))
            .collect();
        (self.vals, self.last, self.fenced) = (saved.clone(), ol.clone(), of);
        if !dqs.iter().all(is_const_np) {
            return None;
        }
        let mot: Vec<Z> = dqs.into_iter().map(|q| q.c[0].clone()).collect();
        let (mut inn, mut cons) = (mot.clone(), Vec::new());
        if let Some(g) = call.guard {
            cons.push((np_off(&saved[g], &z(-1)), inn[g].clone()));
        }
        let mut ok = true;
        for op in &call.body {
            match op {
                BodyOp::Flat(c) => {
                    if self.row(c, Some((&mut inn, &mut cons))).is_err() {
                        ok = false;
                        break;
                    }
                }
                BodyOp::Call(sub) => {
                    if sub.guard.is_some_and(|g| !inn[g].is_zero())
                        || sub.local_to_parent.iter().any(|&v| !inn[v].is_zero())
                        || !inn[sub.timer].is_zero()
                        || sub.counter.is_some_and(|c| !inn[c].is_zero())
                        || self.call(sub).is_err()
                    {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if !ok {
            (self.vals, self.last, self.fenced) = (saved, ol, of);
            return None;
        }
        self.finish_translate(call, quota, false, saved, mot, inn, cons)
    }
    fn call(&mut self, call: &CallInfo) -> Result<NewtonPoly, ()> {
        let quota = self.vals[call.timer].clone();
        let guard_local = call
            .guard
            .and_then(|gv| call.local_to_parent.iter().position(|&pv| pv == gv));
        if self.vals.iter().all(is_const_np) && !self.off(call.guard) {
            let b_nat = quota.c[0].to_nat().ok_or(())?;
            if b_nat > Nat::from_u64(8) {
                self.work = self.work.checked_sub(16).ok_or(())?;
                let sub_in: Vec<Nat> = call
                    .local_to_parent
                    .iter()
                    .map(|&pv| self.vals[pv].c[0].to_nat().ok_or(()))
                    .collect::<Result<_, _>>()?;
                let res = eval_call_fast(self.pool, &call.child, &sub_in, &b_nat, guard_local)
                    .map_err(|_| ())?;
                for (li, &pv) in call.local_to_parent.iter().enumerate() {
                    self.vals[pv] = const_poly(&res.values[li], 4);
                }
                let paid = const_poly(&res.steps, 4);
                self.vals[call.timer] = self.vals[call.timer].sub_ref(&paid);
                if let Some(c) = call.counter {
                    self.vals[c] = self.vals[c].add_ref(&paid);
                }
                return Ok(paid);
            }
        }
        let (mut paid, mut seen, mut lit) = (NewtonPoly::zero(4), Vec::new(), 0usize);
        'lp: while paid != quota && !self.off(call.guard) {
            let rem = quota.sub_ref(&paid);
            if !self.pos(&rem)? {
                break;
            }
            if call.body.is_empty() {
                paid = quota.clone();
                break;
            }
            let nz = !is_const_np(&rem);
            if paid.is_identically_zero() && (rem.c[0] > z(16) || nz) {
                let mut p2 = NewtonPoly::zero(4);
                let (sv, sl, sf) = (self.vals.clone(), self.last.clone(), self.fenced);
                if call.flat.is_some() {
                    if let Some(seg) = self.translate(call, &quota, false)? {
                        paid = seg;
                        break;
                    }
                    for _ in 0..3 {
                        let r2 = quota.sub_ref(&p2);
                        let done = self.off(call.guard) || !matches!(self.pos(&r2), Ok(true));
                        if done {
                            paid = p2;
                            break 'lp;
                        }
                        let Ok(Some(seg)) = self.translate(call, &r2, true) else {
                            break;
                        };
                        p2 = p2.add_ref(&seg);
                        if p2 == quota
                            || self.off(call.guard)
                            || !matches!(self.pos(&quota.sub_ref(&p2)), Ok(true))
                            || (self.run(&call.body).is_ok() && {
                                p2 = np_off(&p2, &Z::ONE);
                                p2 == quota
                            })
                        {
                            paid = p2;
                            break 'lp;
                        }
                    }
                    (self.vals, self.last, self.fenced) = (sv, sl, sf);
                }
                let sub_in: Vec<_> = call
                    .local_to_parent
                    .iter()
                    .map(|&pv| self.vals[pv].clone())
                    .collect();
                if let Some((sub_out, done_q)) = sym_eval_call_poly(
                    self.pool,
                    &call.child,
                    &sub_in,
                    &rem,
                    guard_local,
                    &mut self.last,
                    &mut self.fenced,
                ) {
                    for (li, &pv) in call.local_to_parent.iter().enumerate() {
                        self.vals[pv] = sub_out[li].clone();
                    }
                    paid = paid.add_ref(&done_q);
                    break;
                }
                if call.flat.is_none() {
                    if let Some(seg) = self.translate_nested(call, &rem) {
                        paid = paid.add_ref(&seg);
                        break;
                    }
                }
            }
            if rem.c[0] > z(4) || nz {
                if let Some(&(_, prev)) = seen.iter().find(|(k, _)| k == &self.vals) {
                    let ps = z((lit - prev) as i64);
                    if rem.c[1..].iter().any(|c| div_ex(c, &ps).is_none()) {
                        return Err(());
                    }
                    let tail = rem.c[0].sub_ref(&rem.c[0].div_floor(&ps).mul_ref(&ps));
                    for _ in 0..tail.to_nat().and_then(|n| n.to_u64()).unwrap_or(0) {
                        self.run(&call.body)?;
                    }
                    paid = quota.clone();
                    break;
                }
                seen.push((self.vals.clone(), lit));
            }
            if lit == 16 {
                return Err(());
            }
            self.run(&call.body)?;
            paid = np_off(&paid, &Z::ONE);
            lit += 1;
        }
        self.vals[call.timer] = self.vals[call.timer].sub_ref(&paid);
        if let Some(c) = call.counter {
            self.vals[c] = self.vals[c].add_ref(&paid);
        }
        Ok(paid)
    }
    fn run(&mut self, ops: &[BodyOp]) -> Result<(), ()> {
        self.work = self.work.checked_sub(ops.len().max(1)).ok_or(())?;
        for op in ops {
            match op {
                BodyOp::Flat(c) => self.row(c, None)?,
                BodyOp::Call(c) => {
                    self.call(c)?;
                }
            }
        }
        Ok(())
    }
}

struct Ctx<'a> {
    pool: &'a mut Pool,
    region: &'a RegionIr,
    sv: Option<usize>,
    budget: &'a BitBudget,
}

fn exact_pass(pool: &mut Pool, body: &[BodyOp], vals: &[Nat]) -> Option<Vec<Nat>> {
    let qs: Vec<_> = vals.iter().map(|v| const_poly(v, 4)).collect();
    let mut rep = SymReplay::new(pool, qs, Nat::ZERO);
    rep.run(body).ok()?;
    rep.vals.into_iter().map(|q| q.c[0].to_nat()).collect()
}

fn finish(values: Vec<Nat>, steps: Nat, sv: Option<usize>, term: bool, never: bool) -> EvalResult {
    let first_zero = match (term, sv.is_none() || never) {
        (true, _) => StopResult::Found(steps.clone()),
        (false, true) => StopResult::Never,
        (false, false) => StopResult::UpTo(steps.clone()),
    };
    EvalResult {
        values,
        steps,
        first_zero,
        terminated: term,
    }
}

fn check_curves(
    ctx: &mut Ctx<'_>,
    body: &[BodyOp],
    phs: &[Vec<NewtonPoly>],
    state: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    min_len: Nat,
) -> Result<Option<(EvalResult, bool)>, EvalError> {
    let shf: Vec<_> = phs[0].iter().map(NewtonPoly::shift_one).collect();
    let (per, mut len, mut unb, pu) = (
        phs.len(),
        rem.clone(),
        true,
        Nat::from_u64(phs.len() as u64),
    );
    for (j, ph) in phs.iter().enumerate() {
        let qr = len
            .sub_u64_checked(1 + j as u64)
            .unwrap_or(Nat::ZERO)
            .div_rem_u64(per as u64)
            .0;
        if !qr.is_zero() {
            let mut rep = SymReplay::new(ctx.pool, ph.clone(), qr);
            let nx = if j + 1 < per { &phs[j + 1] } else { &shf };
            if rep.run(body).is_err() || &rep.vals != nx {
                return Ok(None);
            }
            unb &= !rep.fenced;
            let bnd = rep.last.add_u64(1).mul_ref(&pu).add_u64(j as u64);
            len = len.min_ref(&bnd).clone();
        } else {
            (unb, len) = (false, Nat::ONE);
        }
        if len < min_len || (per == 1 && len <= Nat::ONE && *rem > Nat::ONE) {
            return Ok(None);
        }
    }
    let (mut found, mut never) = (false, false);
    if let Some(sv) = ctx.sv {
        let (mut best, mut lim, mut nall) = (None, len.clone(), unb);
        for (j, ph) in phs[1..].iter().chain(core::iter::once(&shf)).enumerate() {
            let (j, c) = (j + 1, &ph[sv]);
            let Some(mk) = lim
                .sub_u64_checked(j as u64)
                .map(|d| d.div_rem_u64(per as u64).0)
            else {
                nall &= poly_sv_check(c, &Nat::ZERO).2;
                continue;
            };
            let (root, safe_h, is_never) = poly_sv_check(c, &mk);
            nall &= is_never;
            if let Some(k) = root {
                let st = k.mul_ref(&pu).add_u64(j as u64);
                if st <= lim {
                    (lim, best) = (st.sub_u64_checked(1).unwrap(), Some(st));
                }
            } else if let Some(h) = safe_h {
                let safe_step = h.add_u64(1).mul_ref(&pu).add_u64((j - 1) as u64);
                if safe_step < len {
                    len = safe_step;
                    lim = lim.min_ref(&len).clone();
                }
            }
        }
        if let Some(hit) = best {
            (len, found) = (hit, true);
        } else if nall {
            never = true;
        }
        if !found && len < min_len {
            return Ok(None);
        }
    }
    let (laps, ph) = len.div_rem_u64(per as u64);
    let src = if ph == 0 { &phs[0] } else { &phs[ph as usize] };
    for (v, q) in state.iter_mut().zip(src) {
        *v = q.eval(&laps).to_nat().expect("nonneg");
    }
    check_state_budget(state, ctx.budget)?;
    (*done, *rem) = (done.add_ref(&len), rem.sub_checked(&len).unwrap());
    let res = finish(state.to_vec(), done.clone(), ctx.sv, found, never);
    Ok(Some((res, found || rem.is_zero())))
}

/// Fast-path core-vs-payload split before autonomous call stripping.
pub fn early_split(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let (mut st, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let out = try_run_split(pool, region, &mut st, &mut done, &mut rem, sv, budget, true)?;
    Ok(out.and_then(|(r, d)| d.then_some(r)))
}

/// Fast-path feedback accelerator starting from `initial`.
pub fn early(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if let Some(res) = early_split(pool, region, initial, steps, sv, budget)? {
        return Ok(Some(res));
    }
    let (mut st, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let out = step(pool, region, &mut st, &mut done, &mut rem, sv, budget)?;
    Ok(out.and_then(|(r, d)| d.then_some(r)))
}

/// Feedback acceleration: returns `Ok(Some((res, true)))` on completion or `(dummy, false)` if prefix applied.
pub fn step(
    pool: &mut Pool,
    region: &RegionIr,
    state: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<(EvalResult, bool)>, EvalError> {
    step_with_brent(pool, region, state, done, rem, sv, budget, None)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn step_with_brent(
    pool: &mut Pool,
    region: &RegionIr,
    state: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    budget: &BitBudget,
    mut brent: Option<&mut super::BrentTracker<'_>>,
) -> Result<Option<(EvalResult, bool)>, EvalError> {
    if !region.has_calls || region.width > 128 || rem.to_u64().is_some_and(|t| t < 8) {
        return Ok(None);
    }
    if let Some((res, done_all)) = try_run_split(pool, region, state, done, rem, sv, budget, false)?
    {
        if !done_all {
            if let Some(tr) = brent.as_deref_mut() {
                tr.state.reset(state);
            }
        }
        return Ok(Some((res, done_all)));
    }
    let id: Vec<u32> = (0..region.width as u32).collect();
    let Some(body) = build_body(region, &id, 0, &mut 0) else {
        return Ok(None);
    };
    let d0 = done.clone();
    let mut ctx = Ctx {
        pool,
        region,
        sv,
        budget,
    };
    if let Some(mut out) = try_proj_cycle(&mut ctx, &body, state, rem)? {
        out.steps = d0.add_ref(&out.steps);
        if let StopResult::Found(t) | StopResult::UpTo(t) = &mut out.first_zero {
            *t = d0.add_ref(t);
        }
        return Ok(Some((out, true)));
    }
    let (mut br, mut jumped_curve) = (0usize, false);
    while rem.to_u64().is_none_or(|t| t >= 8) {
        let Some(one) = exact_pass(ctx.pool, &body, state) else {
            if done.is_zero() || br == 2 {
                break;
            }
            step_region_with_pool(ctx.pool, ctx.region, state)?;
            check_state_budget(state, ctx.budget)?;
            (br, *done, *rem) = (br + 1, done.add_u64(1), rem.sub_u64_checked(1).unwrap());
            if ctx.sv.is_some_and(|v| state[v].is_zero()) {
                return Ok(Some((
                    finish(state.to_vec(), done.clone(), ctx.sv, true, false),
                    true,
                )));
            }
            if let Some(tr) = brent.as_deref_mut() {
                if let Some(res) =
                    tr.observe_or_finish(ctx.pool, ctx.region, state, done, rem, ctx.budget)?
                {
                    return Ok(Some((res, true)));
                }
            }
            continue;
        };
        let curves = fit_polys(&[state, &one], 4);
        let Some((res, da)) = check_curves(&mut ctx, &body, &[curves], state, done, rem, Nat::ONE)?
        else {
            break;
        };
        jumped_curve = true;
        if da {
            return Ok(Some((res, true)));
        }
        if let Some(tr) = brent.as_deref_mut() {
            tr.state.reset(state);
        }
    }
    if rem.to_u64().is_none_or(|t| t >= 16) {
        let (mut smp, mut cr) = (vec![state.to_vec()], rem.clone());
        'search: for per in 1usize..=8 {
            if per > 1 && (rem.to_u64().is_some_and(|t| t < 64) || region.width > 64) {
                break;
            }
            for deg in 2usize..=4 {
                match extend_smp(&mut ctx, done, &mut smp, &mut cr, (deg + 1) * per)? {
                    ExtendOutcome::Ready => {}
                    ExtendOutcome::Exhausted => break 'search,
                    ExtendOutcome::Terminated(res) => return Ok(Some((res, true))),
                }
                let fit_off = |o: usize| {
                    let s: Vec<_> = (0..=deg).map(|i| smp[o + i * per].as_slice()).collect();
                    fit_polys(&s, 4)
                };
                let (anchor, kd) = (fit_off(0), Nat::from_u64((deg + 1) as u64));
                if !anchor
                    .iter()
                    .zip(&smp[(deg + 1) * per])
                    .all(|(q, s)| q.eval(&kd) == Z::from_nat(s))
                {
                    continue;
                }
                let (phs, min_l): (Vec<_>, _) = (
                    (0..per).map(fit_off).collect(),
                    Nat::from_u64(((deg + 2) * per) as u64),
                );
                if let Some((res, da)) =
                    check_curves(&mut ctx, &body, &phs, state, done, rem, min_l)?
                {
                    if !da {
                        if let Some(tr) = brent.as_deref_mut() {
                            tr.state.reset(state);
                        }
                    }
                    return Ok(Some((res, da)));
                }
            }
        }
        // Commit already-stepped `smp` states and sync BrentState without resetting `stall_count`.
        if smp.len() > 1 {
            if let Some(tr) = brent {
                for (idx, s) in smp.iter().enumerate().skip(1) {
                    if let Some(lam) = tr.state.observe(s, tr.is_write_only) {
                        state.clone_from_slice(s);
                        (*done, *rem) = (
                            done.add_u64(idx as u64),
                            rem.sub_u64_checked(idx as u64).unwrap(),
                        );
                        let res =
                            tr.finish_lam(ctx.pool, ctx.region, state, done, rem, ctx.budget, lam)?;
                        return Ok(Some((res, true)));
                    }
                }
            }
            let taken = (smp.len() - 1) as u64;
            state.clone_from_slice(smp.last().unwrap());
            (*done, *rem) = (done.add_u64(taken), cr);
            if rem.is_zero() {
                return Ok(Some((
                    finish(state.to_vec(), done.clone(), ctx.sv, false, false),
                    true,
                )));
            }
        }
    }
    Ok(jumped_curve.then(|| (finish(Vec::new(), Nat::ZERO, None, false, false), false)))
}

enum ExtendOutcome {
    Ready,
    Exhausted,
    Terminated(EvalResult),
}

fn extend_smp(
    ctx: &mut Ctx<'_>,
    base_done: &Nat,
    smp: &mut Vec<Vec<Nat>>,
    cr: &mut Nat,
    need: usize,
) -> Result<ExtendOutcome, EvalError> {
    while smp.len() <= need {
        if cr.is_zero() {
            return Ok(ExtendOutcome::Exhausted);
        }
        let mut nx = smp.last().unwrap().clone();
        step_region_with_pool(ctx.pool, ctx.region, &mut nx)?;
        check_state_budget(&nx, ctx.budget)?;
        *cr = cr.sub_u64_checked(1).unwrap();
        let step_num = base_done.add_u64(smp.len() as u64);
        if ctx.sv.is_some_and(|v| nx[v].is_zero()) {
            return Ok(ExtendOutcome::Terminated(finish(
                nx, step_num, ctx.sv, true, false,
            )));
        }
        smp.push(nx);
    }
    Ok(ExtendOutcome::Ready)
}

fn try_proj_cycle(
    ctx: &mut Ctx<'_>,
    body: &[BodyOp],
    init: &[Nat],
    steps: &Nat,
) -> Result<Option<EvalResult>, EvalError> {
    let w = ctx.region.width;
    if w > 64 || steps.to_u64().is_some_and(|t| t < 64) {
        return Ok(None);
    }
    let (mut live, mut exact, mut links) = (0u64, 0u64, Vec::new());
    fn scan(ops: &[BodyOp], live: &mut u64, exact: &mut u64, links: &mut Vec<(u64, u64, u64)>) {
        let bm = |xs: &[u32]| xs.iter().fold(0u64, |a, &v| a | (1u64 << v));
        for op in ops {
            match op {
                BodyOp::Flat(c) => {
                    let (s, r, t) = (bm(c.src_slice()), bm(c.guard_slice()), bm(c.target_slice()));
                    links.push((s | t, s | r, s));
                }
                BodyOp::Call(c) => {
                    let tm = 1u64 << c.timer;
                    *live |= tm | c.guard.map_or(0, |g| 1u64 << g);
                    *exact |= tm;
                    links.push((tm | c.counter.map_or(0, |x| 1u64 << x), tm, tm));
                    scan(&c.body, live, exact, links);
                }
            }
        }
    }
    scan(body, &mut live, &mut exact, &mut links);
    if live == 0 {
        return Ok(None);
    }
    while let Some(&(_, r, _)) = links
        .iter()
        .find(|&&(u, r, _)| (u & live) != 0 && (r & live) != r)
    {
        live |= r;
    }
    for &(u, _, s) in &links {
        if u & live != 0 {
            exact |= s;
        }
    }
    let coords: Vec<usize> = (0..w).filter(|&v| (live >> v) & 1 != 0).collect();
    if coords.is_empty() || coords.len() > 32 || coords.len() == w {
        return Ok(None);
    }
    let bn = |v: &Nat| Nat::from_u64(u64::from(!v.is_zero()));
    let mut ss: Vec<_> = coords.iter().map(|&v| init[v].clone()).collect();
    for (i, &v) in coords.iter().enumerate() {
        if (exact >> v) & 1 == 0 {
            ss[i] = bn(&ss[i]);
        }
    }
    let mut cidx = [usize::MAX; 64];
    coords.iter().enumerate().for_each(|(i, &v)| cidx[v] = i);
    let (mut seen, mut phs, mut ret, mut start) = (FxHashMap::default(), Vec::new(), 0, None);
    let mut inc_streak = [0u8; 32];
    for pass in 0..128 {
        if ss.iter().any(|v| v.bit_len() > 1024) {
            return Ok(None);
        }
        if let Some(&prev) = seen.get(&ss) {
            start = Some(prev);
            break;
        }
        let prev_ss = ss.clone();
        seen.insert(prev_ss.clone(), pass);
        let mut rows = Vec::new();
        if !trace_slice(body, &mut ss, &cidx, &mut rows) || ret + rows.len() > 384 {
            return Ok(None);
        }
        ret += rows.len();
        phs.push(rows);
        for (i, &v) in coords.iter().enumerate() {
            if (exact >> v) & 1 == 0 {
                ss[i] = bn(&ss[i]);
            } else if ss[i] > prev_ss[i] {
                inc_streak[i] += 1;
                if inc_streak[i] >= 6 {
                    return Ok(None);
                }
            } else {
                inc_streak[i] = 0;
            }
        }
    }
    let Some(prior) = start else { return Ok(None) };
    let (prefix, cycle) = (&phs[..prior], &phs[prior..]);
    let period = cycle.len();
    if period == 0 || (period > 8 && ctx.sv.is_some()) {
        return Ok(None);
    }
    let (mut cur, mut sd) = (init.to_vec(), Nat::ZERO);
    for ph in prefix {
        if &sd == steps {
            return Ok(Some(finish(cur, sd, ctx.sv, false, false)));
        }
        step_ops_nat(ph, &mut cur);
        check_state_budget(&cur, ctx.budget)?;
        sd = sd.add_u64(1);
        if ctx.sv.is_some_and(|sv| cur[sv].is_zero()) {
            return Ok(Some(finish(cur, sd, ctx.sv, true, false)));
        }
    }
    let rem_p = steps.sub_u64_checked(prefix.len() as u64).unwrap();
    if rem_p.is_zero() {
        return Ok(Some(finish(cur, sd, ctx.sv, false, ctx.sv.is_none())));
    }
    if let (true, Some(sv)) = (period > 1, ctx.sv) {
        return try_proj_cycle_multi_phase(cycle, w, &cur, &sd, &rem_p, sv, ctx.budget);
    }
    let (rounds, tail) = rem_p.div_rem_u64(period as u64);
    let mops: Vec<_> = cycle.iter().flat_map(|ph| ph.iter().copied()).collect();
    if mops.len() > MAX_OPS {
        return Ok(None);
    }
    let mir = region_from_flat_ops(mops, w);
    let res = ctx.pool.evaluate(&mir, &cur, &rounds, ctx.sv)?;
    if res.terminated {
        return Ok(Some(finish(
            res.values,
            sd.add_ref(&res.steps),
            ctx.sv,
            true,
            false,
        )));
    }
    cur = res.values;
    sd = sd.add_ref(&rounds.mul_ref(&Nat::from_u64(period as u64)));
    for ph in &cycle[..tail as usize] {
        step_ops_nat(ph, &mut cur);
        check_state_budget(&cur, ctx.budget)?;
        sd = sd.add_u64(1);
    }
    let never = matches!(res.first_zero, StopResult::Never);
    Ok(Some(finish(cur, sd, ctx.sv, false, never)))
}

fn trace_slice(
    ops: &[BodyOp],
    state: &mut [Nat],
    cidx: &[usize; 64],
    rows: &mut Vec<CompactOp>,
) -> bool {
    let mp = |xs: &[u32]| -> SmallVec<[u32; 2]> {
        xs.iter()
            .filter_map(|&v| (cidx[v as usize] != usize::MAX).then_some(cidx[v as usize] as u32))
            .collect()
    };
    for op in ops {
        match op {
            BodyOp::Flat(c) => {
                rows.push(*c);
                let ms = mp(c.src_slice());
                if ms.len() == c.nsrc as usize {
                    let row = cop(&ms, &mp(c.guard_slice()), &mp(c.target_slice()));
                    step_ops_nat(&[row], state);
                }
            }
            BodyOp::Call(call) => {
                let (ti, mut el, quota) =
                    (cidx[call.timer], Nat::ZERO, state[cidx[call.timer]].clone());
                while el < quota && call.guard.is_none_or(|g| !state[cidx[g]].is_zero()) {
                    let max_r = Nat::from_u64(MAX_OPS as u64);
                    if el >= max_r || !trace_slice(&call.body, state, cidx, rows) {
                        return false;
                    }
                    el = el.add_u64(1);
                }
                if el != quota {
                    return false;
                }
                state[ti] = Nat::ZERO;
                if let Some(ci) = call.counter.map(|c| cidx[c]).filter(|&i| i != usize::MAX) {
                    state[ci].add_assign_owned(&el);
                }
                let tgts: SmallVec<[u32; 1]> = call.counter.map(|c| c as u32).into_iter().collect();
                rows.push(cop(&[call.timer as u32], &[], &tgts));
            }
        }
        if rows.len() > MAX_OPS {
            return false;
        }
    }
    true
}
