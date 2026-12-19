use blind_bigint::{Nat, SignedInt};
use blind_codec::{Node, Row};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashMap;
use smallvec::{smallvec, SmallVec};
use std::sync::Arc;

use crate::hierarchy::lift::has_no_duplicates;
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::region_summary::{get_or_build_region_summary, ChildEvalPlan};
use crate::hierarchy::{eval_call_fast, eval_region_with_pool, region_to_nodes_intern};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

type Sched = (Vec<Vec<Nat>>, Vec<Vec<Nat>>);
type OptRes = Result<Option<(Option<StopResult>, Vec<Nat>)>, EvalError>;
type Mem<'a> = (&'a Arc<RegionIr>, Vec<u32>, Option<Vec<CompactOp>>, usize);

struct Ord<'a>(Vec<usize>, u64, u64, [u32; 3], Vec<Mem<'a>>);

#[inline]
fn op_p(op: &CompactOp, map: Option<&[u32]>, s: &mut u64, r: &mut u64, t: &mut u64) {
    let mv = |v: u32| map.map_or(v as usize, |m| m[v as usize] as usize);
    for &v in op.src_slice() {
        let b = 1u64 << mv(v);
        (*s, *r) = (*s | b, *r | b);
    }
    op.guard_slice().iter().for_each(|&v| *r |= 1u64 << mv(v));
    op.target_slice().iter().for_each(|&v| *t |= 1u64 << mv(v));
}

fn reg_p(reg: &RegionIr, map: &[u32]) -> (u64, u64, u64) {
    let (mut s, mut r, mut t) = (0u64, 0u64, 0u64);
    let bit = |v: u32| 1u64 << map[v as usize];
    for it in &reg.items {
        if let RegionItem::FlatBlock(ops) = it {
            ops.iter()
                .for_each(|o| op_p(o, Some(map), &mut s, &mut r, &mut t));
        } else if let RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } = it
        {
            let tb = bit(*timer);
            (s, r) = (s | tb, r | tb | guard.map_or(0, bit));
            t |= counter.map_or(0, bit);
            let sub: Vec<u32> = local_to_parent.iter().map(|&v| map[v as usize]).collect();
            let (cs, cr, ct) = reg_p(child, &sub);
            (s, r, t) = (s | cs, r | cr, t | ct);
        }
    }
    (s, r, t)
}

fn affine_slope(ops: &[CompactOp], vals: &[Nat], cons: u64, rem: &Nat) -> Option<Vec<SignedInt>> {
    let need = rem.sub_u64_checked(1).filter(|n| !n.is_zero())?;
    let mut end = vals.to_vec();
    step_ops_nat(ops, &mut end);
    let sn = SignedInt::from_nat;
    let slope: Vec<_> = end
        .iter()
        .zip(vals)
        .map(|(b, a)| sn(b).sub_ref(&sn(a)))
        .collect();
    let ok =
        |num: SignedInt, den: &SignedInt| num.div_floor(den).to_nat().is_some_and(|c| c >= need);
    for (v, sl) in slope.iter().enumerate() {
        if ((cons >> v) & 1) != 0 && sl.is_negative() && !ok(sn(&vals[v]), &sl.neg_ref()) {
            return None;
        }
    }
    let (mut off, mut rates): (Vec<_>, Vec<_>) = (vals.iter().map(sn).collect(), slope.clone());
    'ops: for op in ops {
        for &g in op.guard_slice() {
            let gi = g as usize;
            if off[gi].is_zero() {
                if !rates[gi].is_zero() {
                    return None;
                }
                continue 'ops;
            }
            if rates[gi].is_negative()
                && !ok(off[gi].sub_ref(&SignedInt::ONE), &rates[gi].neg_ref())
            {
                return None;
            }
        }
        let (mut a, mut b) = (op.sources[0] as usize, op.sources[1] as usize);
        if op.is_delta() {
            let ord = off[b].cmp(&off[a]).then_with(|| rates[b].cmp(&rates[a]));
            if ord.is_lt() {
                core::mem::swap(&mut a, &mut b);
            }
            if rates[a] > rates[b] && !ok(off[b].sub_ref(&off[a]), &rates[a].sub_ref(&rates[b])) {
                return None;
            }
        }
        let (amt, rt) = (off[a].clone(), rates[a].clone());
        (off[a], rates[a]) = (off[a].sub_ref(&amt), rates[a].sub_ref(&rt));
        if op.is_delta() {
            (off[b], rates[b]) = (off[b].sub_ref(&amt), rates[b].sub_ref(&rt));
        }
        for &t in op.target_slice() {
            let ti = t as usize;
            (off[ti], rates[ti]) = (off[ti].add_ref(&amt), rates[ti].add_ref(&rt));
        }
    }
    (rates == slope).then_some(slope)
}

fn slice_sched(
    ctrl: &[CompactOp],
    w_ctrl: usize,
    n_paid: usize,
    init: &[Nat],
    h: &Nat,
) -> Option<Sched> {
    let w_drv = w_ctrl + n_paid;
    if w_drv > 128 || n_paid == 0 {
        return None;
    }
    let m128 = |sl: &[u32]| sl.iter().fold(0u128, |m, &v| m | (1u128 << v));
    let mut live = ((1u128 << n_paid) - 1) << w_ctrl;
    let ms: Vec<_> = ctrl
        .iter()
        .map(|o| {
            let s = m128(o.src_slice());
            (s | m128(o.target_slice()), s | m128(o.guard_slice()))
        })
        .collect();
    loop {
        let prev = live;
        for &(wr, rd) in &ms {
            if (wr & live) != 0 {
                live |= rd;
            }
        }
        if live == prev {
            break;
        }
    }
    let (mut st, mut map, mut w) = (Vec::new(), vec![None; w_drv], 0usize);
    for (v, sl) in map.iter_mut().enumerate() {
        if ((live >> v) & 1) != 0 {
            *sl = Some(w as u32);
            st.push(init.get(v).cloned().unwrap_or(Nat::ZERO));
            w += 1;
        }
    }
    if w == 0 || w > 64 {
        return None;
    }
    let rm =
        |sl: &[u32]| -> SmallVec<[u32; 2]> { sl.iter().filter_map(|&v| map[v as usize]).collect() };
    let (mut ops, mut cons, mut grd_all) = (Vec::new(), 0u64, 0u64);
    for (op, &(wr, _)) in ctrl.iter().zip(&ms) {
        if (wr & live) == 0 {
            continue;
        }
        let s = rm(op.src_slice());
        let g = rm(op.guard_slice());
        let t = rm(op.target_slice());
        s.iter().for_each(|&v| cons |= 1u64 << v);
        g.iter().for_each(|&v| grd_all |= 1u64 << v);
        ops.push(CompactOp::from_slices(&s, &g, &t));
    }
    if ops.len() > 256 {
        return None;
    }
    let grds = grd_all & !cons;
    let dead = (if w == 64 { u64::MAX } else { (1u64 << w) - 1 }) & !(cons | grds);
    let paid_loc: Vec<usize> = (w_ctrl..w_drv).map(|p| map[p].unwrap() as usize).collect();
    let norm = |s: &mut [Nat]| {
        for (v, x) in s.iter_mut().enumerate() {
            if ((grds >> v) & 1) != 0 {
                *x = Nat::from_u64(u64::from(!x.is_zero()));
            } else if ((dead >> v) & 1) != 0 {
                *x = Nat::ZERO;
            }
        }
    };
    norm(&mut st);
    let (mut ckpt, mut pref, mut pow, mut ticks) = (st.clone(), 0usize, 1usize, Vec::new());
    let bud = 256usize.min(16384 / (ops.len() + w).max(1));
    for at in 0..h.to_u64().map_or(bud, |x| (x as usize).min(bud)) {
        if (0..w).any(|v| ((cons >> v) & 1) != 0 && st[v].bit_len() > 1024) {
            return None;
        }
        if (at == 4 || at == 16) && h >= &Nat::from_u64(at as u64 + 64) {
            let rem = h.sub_u64_checked(at as u64).unwrap();
            if let Some(sl) = affine_slope(&ops, &st, cons, &rem) {
                if let Some(row) = paid_loc.iter().map(|&p| sl[p].to_nat()).collect() {
                    return Some((ticks, vec![row]));
                }
            }
        }
        step_ops_nat(&ops, &mut st);
        ticks.push(paid_loc.iter().map(|&p| st[p].clone()).collect());
        norm(&mut st);
        if st == ckpt {
            return Some((ticks.drain(..pref).collect(), ticks));
        }
        if at + 1 - pref == pow {
            (ckpt, pref, pow) = (st.clone(), at + 1, pow.saturating_mul(2));
        }
    }
    (&Nat::from_u64(ticks.len() as u64) == h).then_some((ticks, Vec::new()))
}

impl<'a> Ord<'a> {
    #[inline]
    fn ph_qs<'b>(&self, s: &'b Sched, step: usize) -> (usize, &'b [Nat]) {
        if step < s.0.len() {
            return (step, &s.0[step]);
        }
        let off = (step - s.0.len()) % s.1.len();
        (s.0.len() + off, &s.1[off])
    }

    fn step(&self, p: &mut Pool, st: &mut [Nat], qs: &[Nat]) -> Result<(), EvalError> {
        let b = p.config().bit_budget;
        for (ch, l2c, flat, pi) in &self.4 {
            let amt = &qs[*pi];
            if amt.is_zero() {
                continue;
            }
            if let (Some(ops), Some(a)) = (flat, amt.to_u64().filter(|&x| x <= 2)) {
                (0..a).for_each(|_| step_ops_nat(ops, st));
            } else {
                let sub: Vec<Nat> = l2c.iter().map(|&ci| st[ci as usize].clone()).collect();
                let r = eval_call_fast(p, ch, &sub, amt, None)?;
                for (v, &ci) in r.values.into_iter().zip(l2c) {
                    st[ci as usize] = v;
                }
            }
            check_state_budget(st, &b)?;
        }
        Ok(())
    }

    fn num(&self, p: &mut Pool, e: &[Nat], s: &Sched, k: &Nat, sv: Option<usize>) -> OptRes {
        let (mut st, mut seen, w) = (e.to_vec(), FxHashMap::default(), self.0.len());
        let pick = |m: u32, v: &[Nat]| -> Vec<Nat> {
            (0..w)
                .filter(|i| (m >> i) & 1 != 0)
                .map(|i| v[i].clone())
                .collect()
        };
        let bud = 256usize.min(8192 / (w * self.4.len()).max(1));
        for at in 0..=k.to_u64().map_or(bud, |x| (x as usize).min(bud)) {
            let t = Nat::from_u64(at as u64);
            if sv.is_some_and(|i| st[i].is_zero()) {
                return Ok(Some((Some(StopResult::Found(t)), st)));
            }
            if &t == k {
                return Ok(Some((sv.map(|_| StopResult::UpTo(t)), st)));
            }
            if (0..w).any(|v| (self.3[0] >> v) & 1 != 0 && st[v].bit_len() > 1024) {
                return Ok(None);
            }
            let (ph, qs) = self.ph_qs(s, at);
            let gv = (0..w)
                .filter(|v| (self.3[1] >> v) & 1 != 0 && !st[*v].is_zero())
                .fold(0u32, |m, v| m | (1 << v));
            let key = (ph, pick(self.3[0], &st), gv);
            if let Some((beg, old)) = seen.get(&key) {
                if sv.is_some() {
                    return Ok(Some((Some(StopResult::Never), st)));
                }
                let rem = k.sub_u64_checked(at as u64).unwrap();
                let (rep, tail) = rem.div_rem_u64((at - *beg) as u64);
                let b = &p.config().bit_budget;
                for (v, ov) in (0..w).filter(|v| (self.3[2] >> v) & 1 != 0).zip(old) {
                    let Some(d) = st[v].sub_checked(ov) else {
                        return Ok(None);
                    };
                    st[v].add_assign_owned(&d.checked_mul_budget(&rep, b)?);
                    b.check_value_bits(st[v].bit_len())?;
                }
                for u in at..at + tail as usize {
                    self.step(p, &mut st, self.ph_qs(s, u).1)?;
                }
                return Ok(Some((None, st)));
            }
            seen.insert(
                key,
                (
                    at,
                    if sv.is_none() {
                        pick(self.3[2], &st)
                    } else {
                        Vec::new()
                    },
                ),
            );
            self.step(p, &mut st, qs)?;
            if sv.is_some() {
                for (v, x) in st.iter_mut().enumerate() {
                    if (self.3[2] >> v) & 1 != 0 {
                        *x = Nat::from_u64(u64::from(!x.is_zero()));
                    }
                }
            }
        }
        Ok(None)
    }

    fn mac(&self, p: &mut Pool, e: &[Nat], s: &Sched, k: &Nat, sv: Option<usize>) -> OptRes {
        let is_flat = self.4.iter().all(|m| m.2.is_some());
        let Some(rem) = (!s.1.is_empty())
            .then(|| k.sub_u64_checked(s.0.len() as u64))
            .flatten()
        else {
            return Ok(None);
        };
        let (cyc_len, (rounds, tail)) = (s.1.len() as u64, rem.div_rem_u64(s.1.len() as u64));
        if rounds < Nat::from_u64(2) {
            return Ok(None);
        }
        let (w, mon, mut has_op) = (self.0.len(), sv.is_some(), false);
        let (alive, tmp) = (w as u32, (w + 1) as u32);
        let (macro_ir, macro_ord): (Arc<RegionIr>, Option<Vec<u32>>) = if is_flat {
            let mut ops = Vec::new();
            for qs in &s.1 {
                for (_, _, fl, pi) in &self.4 {
                    let (Some(f), Some(q)) = (fl, qs[*pi].to_usize()) else {
                        return Ok(None);
                    };
                    if ops.len().saturating_add(f.len().saturating_mul(q)) > 256 {
                        return Ok(None);
                    }
                    (0..q).for_each(|_| ops.extend_from_slice(f));
                    has_op |= q > 0 && !f.is_empty();
                }
                if let Some(sc) = sv {
                    ops.push(CompactOp::from_slices(&[alive], &[sc as u32], &[tmp]));
                    ops.push(CompactOp::from_slices(&[alive], &[], &[]));
                    ops.push(CompactOp::from_slices(&[tmp], &[], &[alive]));
                }
            }
            if ops.len() > 256 {
                return Ok(None);
            }
            (region_from_flat_ops(ops, if mon { w + 2 } else { w }), None)
        } else {
            let mut nodes: Vec<Node> = Vec::new();
            for qs in &s.1 {
                for (ch, l2c, _, pi) in &self.4 {
                    let csum = get_or_build_region_summary(p, ch);
                    let q_eff = match csum.child_eval_plan {
                        ChildEvalPlan::Idempotent { k, .. } => {
                            qs[*pi].to_usize().map_or(k, |x| x.min(k))
                        }
                        _ => {
                            let Some(q) = qs[*pi].to_usize().filter(|&q| q <= 16) else {
                                return Ok(None);
                            };
                            q
                        }
                    };
                    for _ in 0..q_eff {
                        let sub = region_to_nodes_intern(ch, &mut |lv| l2c[lv as usize]);
                        if nodes.len().saturating_add(sub.len()) > 256 {
                            return Ok(None);
                        }
                        has_op |= !sub.is_empty();
                        nodes.extend(sub);
                    }
                }
                if let Some(sc) = sv {
                    nodes.push(Node::Ordinary(Row::new(
                        smallvec![alive],
                        smallvec![sc as u32],
                        smallvec![tmp],
                    )));
                    nodes.push(Node::Ordinary(Row::new(
                        smallvec![alive],
                        SmallVec::new(),
                        SmallVec::new(),
                    )));
                    nodes.push(Node::Ordinary(Row::new(
                        smallvec![tmp],
                        SmallVec::new(),
                        smallvec![alive],
                    )));
                }
            }
            if nodes.is_empty() || nodes.len() > 256 {
                return Ok(None);
            }
            let Ok(ir) = lower_tree(&nodes) else {
                return Ok(None);
            };
            let mut ord = Vec::with_capacity(ir.width);
            crate::hierarchy::stop::collect_node_order(
                &nodes,
                &Default::default(),
                &mut Default::default(),
                &mut ord,
            );
            if ord.len() != ir.width {
                return Ok(None);
            }
            (ir, Some(ord))
        };
        let mut st = e.to_vec();
        let found = |t: Nat, v: Vec<Nat>| Ok(Some((Some(StopResult::Found(t)), v)));
        for (at, qs) in s.0.iter().enumerate() {
            self.step(p, &mut st, qs)?;
            if sv.is_some_and(|i| st[i].is_zero()) {
                return found(Nat::from_u64((at + 1) as u64), st);
            }
        }
        if !has_op {
            return Ok(Some((sv.map(|_| StopResult::Never), st)));
        }
        let mut full_min = st.clone();
        if mon {
            full_min.extend([Nat::ONE, Nat::ZERO]);
        }
        let (min, m_sv) = match &macro_ord {
            Some(ord) => {
                let m: Vec<Nat> = ord.iter().map(|&v| full_min[v as usize].clone()).collect();
                let lsv = sv.and_then(|_| ord.iter().position(|&v| v == alive));
                (m, lsv)
            }
            None => (full_min, sv.map(|_| w)),
        };
        let scatter = |vals: &[Nat], cur: &mut [Nat]| match &macro_ord {
            Some(ord) => {
                for (li, &ov) in ord.iter().enumerate() {
                    if (ov as usize) < w {
                        cur[ov as usize] = vals[li].clone();
                    }
                }
            }
            None => cur.clone_from_slice(&vals[..w]),
        };
        let run_m = |p: &mut Pool, n: &Nat, stop| match eval_region_with_pool(
            p, &macro_ir, &min, n, stop,
        ) {
            Ok(r) => Ok(Some(r)),
            Err(EvalError::Budget(_)) => Ok(None),
            Err(err) => Err(err),
        };
        let Some(res) = run_m(p, &rounds, m_sv)? else {
            return Ok(None);
        };
        let (pref, c_n) = (Nat::from_u64(s.0.len() as u64), Nat::from_u64(cyc_len));
        let (scan_sl, base, fb) = match res.first_zero {
            StopResult::UpTo(d) if d != rounds => return Ok(None),
            StopResult::Found(d) => {
                let bef = d.sub_u64_checked(1).unwrap();
                if !bef.is_zero() {
                    let Some(r) = run_m(p, &bef, None)? else {
                        return Ok(None);
                    };
                    scatter(&r.values, &mut st);
                }
                (&s.1[..], pref.add_ref(&bef.mul_ref(&c_n)), None)
            }
            StopResult::Never | StopResult::UpTo(_) => {
                scatter(&res.values, &mut st);
                let sr = if matches!(res.first_zero, StopResult::Never) {
                    StopResult::Never
                } else {
                    StopResult::UpTo(k.clone())
                };
                (
                    &s.1[..tail as usize],
                    pref.add_ref(&rounds.mul_ref(&c_n)),
                    sv.map(|_| sr),
                )
            }
        };
        for (off, qs) in scan_sl.iter().enumerate() {
            self.step(p, &mut st, qs)?;
            if sv.is_some_and(|sc| st[sc].is_zero()) {
                return found(base.add_u64((off + 1) as u64), st);
            }
        }
        Ok(Some((fb, st)))
    }

    fn eval(&self, p: &mut Pool, e: &[Nat], s: &Sched, k: &Nat, sv: Option<usize>) -> OptRes {
        if k >= &Nat::from_u64(64) {
            if let Some(r) = self.mac(p, e, s, k, sv)? {
                return Ok(Some(r));
            }
        }
        self.num(p, e, s, k, sv)
    }
}

/// Detect and evaluate `2..=8` interacting sibling `CallNode`s sharing read/target
/// coordinates under a decoupled flat controller via `(prefix, cycle)` quota schedules.
pub fn try_eval_coupled_siblings(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls || region.width == 0 || region.width > 64 || steps.is_zero() {
        return Ok(None);
    }
    if stop_variable.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: StopResult::Found(Nat::ZERO),
            terminated: true,
        }));
    }
    if (pool.hier_dispatch_mask(region.ir_hash)
        & crate::pool::hier_aux::DISPATCH_NO_COUPLED_SIBLINGS)
        != 0
    {
        return Ok(None);
    }
    let (mut calls, mut sl_ops, mut drv_ops) = (Vec::new(), Vec::new(), Vec::new());
    let (mut c_src, mut c_rd, mut c_tgt, mut n_ops) = (0u64, 0u64, 0u64, 0usize);
    for item in &region.items {
        if let RegionItem::FlatBlock(ops) = item {
            n_ops += ops.len();
            sl_ops.extend_from_slice(ops);
            drv_ops.extend_from_slice(ops);
            ops.iter()
                .for_each(|o| op_p(o, None, &mut c_src, &mut c_rd, &mut c_tgt));
        } else if let RegionItem::CallNode {
            timer: t,
            guard: g,
            counter: c,
            child,
            local_to_parent: l,
        } = item
        {
            if l.contains(t)
                || c.is_some_and(|x| l.contains(&x) || x == *t)
                || g.is_some_and(|x| x == *t || *c == Some(x))
                || !has_no_duplicates(l)
                || calls.len() >= 16
            {
                pool.set_hier_dispatch_flag(
                    region.ir_hash,
                    crate::pool::hier_aux::DISPATCH_NO_COUPLED_SIBLINGS,
                );
                return Ok(None);
            }
            n_ops += 1;
            c_src |= 1u64 << *t;
            c_rd |= (1u64 << *t) | g.map_or(0, |v| 1u64 << v);
            c_tgt |= c.map_or(0, |v| 1u64 << v);
            let grd: SmallVec<[u32; 1]> = (*g).into_iter().collect();
            let mut st: SmallVec<[u32; 2]> = (*c).into_iter().collect();
            drv_ops.push(CompactOp::from_slices(&[*t], &grd, &st));
            st.push((region.width + calls.len()) as u32);
            sl_ops.push(CompactOp::from_slices(&[*t], &grd, &st));
            let (src, rd, tgt) = reg_p(child, l);
            calls.push((child, l.as_slice(), src, rd, tgt));
        }
    }
    let ctrl_wr = c_src | c_tgt;
    let bad = |c: &(&Arc<RegionIr>, &[u32], u64, u64, u64)| {
        (ctrl_wr & c.3) != 0 || (c_rd & (c.2 | c.4)) != 0
    };
    if calls.len() < 2 || n_ops > 256 || calls.iter().any(bad) {
        pool.set_hier_dispatch_flag(
            region.ir_hash,
            crate::pool::hier_aux::DISPATCH_NO_COUPLED_SIBLINGS,
        );
        return Ok(None);
    }
    let mut raw: Vec<(Vec<usize>, u64, u64)> = Vec::new();
    for (i, c) in calls.iter().enumerate() {
        let (mut ms, mut ra, mut wa) = (vec![i], c.3, c.2 | c.4);
        raw.retain(|(m, a, b)| {
            if (wa & *a) == 0 && (ra & *b) == 0 {
                true
            } else {
                ms.extend(m);
                (ra, wa) = (ra | *a, wa | *b);
                false
            }
        });
        ms.sort_unstable();
        raw.push((ms, ra, wa));
    }
    let (mut seen_wr, mut shared) = (ctrl_wr, 0u64);
    for (m, _, wr) in &raw {
        if m.len() > 8 {
            pool.set_hier_dispatch_flag(
                region.ir_hash,
                crate::pool::hier_aux::DISPATCH_NO_COUPLED_SIBLINGS,
            );
            return Ok(None);
        }
        (shared, seen_wr) = (shared | (*wr & seen_wr), seen_wr | *wr);
    }
    if raw.iter().all(|(m, _, _)| m.len() == 1) && shared == 0 {
        pool.set_hier_dispatch_flag(
            region.ir_hash,
            crate::pool::hier_aux::DISPATCH_NO_COUPLED_SIBLINGS,
        );
        return Ok(None);
    }

    let mut clusters = Vec::with_capacity(raw.len());
    for (ms, _, _) in raw {
        let (mut touched, mut src, mut rd, mut tgt) = (0u64, 0u64, 0u64, 0u64);
        for &i in &ms {
            calls[i].1.iter().for_each(|&pv| touched |= 1u64 << pv);
            (src, rd, tgt) = (src | calls[i].2, rd | calls[i].3, tgt | calls[i].4);
        }
        if touched.count_ones() > 20 {
            pool.set_hier_dispatch_flag(
                region.ir_hash,
                crate::pool::hier_aux::DISPATCH_NO_COUPLED_SIBLINGS,
            );
            return Ok(None);
        }
        let coords: Vec<usize> = (0..region.width)
            .filter(|&v| ((touched >> v) & 1) != 0)
            .collect();
        let proj = |b: u64| {
            coords.iter().enumerate().fold(0u32, |m, (ci, &pv)| {
                m | (u32::from((b >> pv) & 1 != 0) << ci)
            })
        };
        let masks = [proj(src), proj(rd & !src), proj(tgt & !src)];
        let mut mems = Vec::with_capacity(ms.len());
        let pos = |pv: u32| coords.iter().position(|&x| x == pv as usize).unwrap() as u32;
        for &i in &ms {
            let (ch, l2p, _, _, _) = calls[i];
            let l2c: Vec<u32> = l2p.iter().map(|&pv| pos(pv)).collect();
            let csum = get_or_build_region_summary(pool, ch);
            let flat = matches!(
                csum.child_eval_plan,
                ChildEvalPlan::FlatPureD0
                    | ChildEvalPlan::FlatGuardedD0
                    | ChildEvalPlan::FlatMacroLowered
            )
            .then(|| try_macro_lower_child_flat_direct(ch))
            .flatten()
            .map(|o| o.iter().map(|x| x.remap(&l2c)).collect());
            mems.push((ch, l2c, flat, i));
        }
        clusters.push(Ord(coords, src, src | tgt, masks, mems));
    }

    let Some(sched) = slice_sched(&sl_ops, region.width, calls.len(), initial, steps) else {
        return Ok(None);
    };
    let drv_ir = region_from_flat_ops(drv_ops, region.width);
    let (mut actual_steps, mut first_zero, mut terminated, mut drv_sv) =
        (steps.clone(), StopResult::Never, false, None);
    let entry = |c: &Ord| -> Vec<Nat> { c.0.iter().map(|&v| initial[v].clone()).collect() };

    if let Some(sv) = stop_variable {
        if let Some(c) = clusters.iter().find(|c| (c.1 >> sv) & 1 != 0) {
            let sc = c.0.iter().position(|&v| v == sv).unwrap();
            let Some((Some(sr), _)) = c.eval(pool, &entry(c), &sched, steps, Some(sc))? else {
                return Ok(None);
            };
            if let StopResult::Found(ref t) = sr {
                (actual_steps, terminated) = (t.clone(), true);
            }
            first_zero = sr;
        } else if (c_src >> sv) & 1 != 0 {
            drv_sv = Some(sv);
        }
    }

    let dr = eval_region_with_pool(pool, &drv_ir, initial, &actual_steps, drv_sv)?;
    if drv_sv.is_some() {
        (actual_steps, first_zero, terminated) = (dr.steps, dr.first_zero, dr.terminated);
    }
    let (mut output, budget) = (dr.values, pool.config().bit_budget);
    for c in &clusters {
        let e = entry(c);
        let Some((_, vals)) = c.eval(pool, &e, &sched, &actual_steps, None)? else {
            return Ok(None);
        };
        for ((&pv, iv), fv) in c.0.iter().zip(&e).zip(vals) {
            if (c.2 >> pv) & 1 == 0 {
                continue;
            }
            if (shared >> pv) & 1 != 0 {
                let Some(d) = fv.sub_checked(iv) else {
                    return Ok(None);
                };
                output[pv].add_assign_owned(&d);
                budget.check_value_bits(output[pv].bit_len())?;
            } else {
                output[pv] = fv;
            }
        }
    }
    check_state_budget(&output, &budget)?;
    Ok(Some(EvalResult {
        values: output,
        steps: actual_steps,
        first_zero,
        terminated,
    }))
}

/// Strictly static, zero-simulation `O(ops)` predicate checking whether `ir` matches
/// the coupled-siblings decoupled-controller structure handled by [`try_eval_coupled_siblings`].
#[must_use]
pub fn is_coupled_siblings_region(ir: &RegionIr) -> bool {
    if !ir.has_calls || ir.width == 0 || ir.width > 64 {
        return false;
    }
    type SibCallInfo<'a> = (&'a [u32], u64, u64, u64);
    let mut calls: SmallVec<[SibCallInfo<'_>; 16]> = SmallVec::new();
    let (mut c_src, mut c_rd, mut c_tgt, mut n_ops) = (0u64, 0u64, 0u64, 0usize);
    for item in &ir.items {
        if let RegionItem::FlatBlock(ops) = item {
            n_ops += ops.len();
            ops.iter()
                .for_each(|o| op_p(o, None, &mut c_src, &mut c_rd, &mut c_tgt));
        } else if let RegionItem::CallNode {
            timer: t,
            guard: g,
            counter: c,
            child,
            local_to_parent: l,
        } = item
        {
            if l.contains(t)
                || c.is_some_and(|x| l.contains(&x) || x == *t)
                || g.is_some_and(|x| x == *t || *c == Some(x))
                || !has_no_duplicates(l)
                || calls.len() >= 16
            {
                return false;
            }
            n_ops += 1;
            c_src |= 1u64 << *t;
            c_rd |= (1u64 << *t) | g.map_or(0, |v| 1u64 << v);
            c_tgt |= c.map_or(0, |v| 1u64 << v);
            let (src, rd, tgt) = reg_p(child, l);
            calls.push((l.as_slice(), src, rd, tgt));
        }
    }
    let ctrl_wr = c_src | c_tgt;
    let bad = |c: &(&[u32], u64, u64, u64)| (ctrl_wr & c.2) != 0 || (c_rd & (c.1 | c.3)) != 0;
    if calls.len() < 2 || n_ops > 256 || calls.iter().any(bad) {
        return false;
    }
    let mut raw: SmallVec<[(usize, u64, u64, u64); 16]> = SmallVec::new();
    for &(l, src, rd, tgt) in &calls {
        let mut touched = 0u64;
        for &pv in l {
            touched |= 1u64 << pv;
        }
        let (mut cnt, mut ra, mut wa) = (1usize, rd, src | tgt);
        raw.retain(|&mut (mc, a, b, t)| {
            if (wa & a) == 0 && (ra & b) == 0 {
                true
            } else {
                cnt += mc;
                ra |= a;
                wa |= b;
                touched |= t;
                false
            }
        });
        raw.push((cnt, ra, wa, touched));
    }
    let (mut seen_wr, mut shared) = (ctrl_wr, 0u64);
    for &(cnt, _, wr, touched) in &raw {
        if cnt > 8 || touched.count_ones() > 20 {
            return false;
        }
        (shared, seen_wr) = (shared | (wr & seen_wr), seen_wr | wr);
    }
    !(raw.iter().all(|&(cnt, _, _, _)| cnt == 1) && shared == 0)
}
