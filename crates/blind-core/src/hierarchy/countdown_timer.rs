//! Exact classifier and evaluator for depth-independent `CountdownTimerClosed` hierarchical regions.
//!
//! Matches hierarchical `RegionIr` nodes (arbitrary depth `>= 1` and width) where every `CallNode`
//! has transitive `child.ports` strictly disjoint from `{timer, guard, counter}`. Timers may be
//! written by top-level `FlatBlock` ops and callees may be any flat or nested `RegionIr`.

use blind_bigint::{BitBudget, Nat};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use crate::hierarchy::hier_prove::region_support_closure;
use crate::hierarchy::lift::has_no_duplicates;
use crate::hierarchy::{eval_call_fast, eval_region_with_pool};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_OUTER_PASSES: u64 = 64;

/// Static O(ops) predicate: `true` iff `region` has >= 1 `CallNode` and every `CallNode` has
/// transitive `child.ports` strictly disjoint from `{timer, guard, counter}` (arbitrary depth
/// and width). Zero heap allocations when `width <= 64`.
#[must_use]
pub fn is_countdown_timer_closed_l0(region: &RegionIr) -> bool {
    let w = region.width;
    if !region.has_calls || w == 0 {
        return false;
    }
    let mut has_call = false;
    for item in &region.items {
        let RegionItem::CallNode {
            timer: t,
            guard: g,
            counter: c,
            child,
            local_to_parent: l2p,
        } = item
        else {
            continue;
        };
        has_call = true;
        if l2p.len() != child.width
            || *t as usize >= w
            || g.is_some_and(|v| v == *t || v as usize >= w)
            || c.is_some_and(|v| v as usize >= w)
        {
            return false;
        }
        let p = &child.ports;
        if w <= 64 && child.width <= 64 {
            let hdr = (1u64 << *t) | g.map_or(0, |v| 1u64 << v) | c.map_or(0, |v| 1u64 << v);
            let mut seen = 0u64;
            for &pv in l2p {
                if pv as usize >= w || (seen >> pv) & 1 != 0 {
                    return false;
                }
                seen |= 1u64 << pv;
            }
            let mut used = p.reads_mask | p.writes_mask | p.consumes_mask;
            while used != 0 {
                let lv = used.trailing_zeros() as usize;
                used &= used - 1;
                if (hdr >> l2p[lv]) & 1 != 0 {
                    return false;
                }
            }
        } else {
            if l2p.iter().any(|&pv| pv as usize >= w) || !has_no_duplicates(l2p) {
                return false;
            }
            let hit = p.reads().chain(p.writes()).chain(p.consumes()).any(|lv| {
                let pv = l2p[lv as usize];
                pv == *t || *g == Some(pv) || *c == Some(pv)
            });
            if hit {
                return false;
            }
        }
    }
    has_call
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TailDead {
    CallsLive,
    FixedPoint,
    FlatLive,
}

fn classify_tail_deadness(region: &RegionIr, state: &[Nat]) -> TailDead {
    let can_pos = region_support_closure(region, state);
    let call_live = region.items.iter().any(|it| {
        matches!(
            it,
            RegionItem::CallNode { timer, guard, .. }
                if can_pos[*timer as usize] && guard.is_none_or(|g| can_pos[g as usize])
        )
    });
    if call_live {
        return TailDead::CallsLive;
    }
    let flat_live = region.items.iter().any(|it| match it {
        RegionItem::FlatBlock(ops) => ops.iter().any(|op| {
            op.src_slice().iter().all(|&v| can_pos[v as usize])
                && op.guard_slice().iter().all(|&v| can_pos[v as usize])
        }),
        RegionItem::CallNode { .. } => false,
    });
    if flat_live {
        TailDead::FlatLive
    } else {
        TailDead::FixedPoint
    }
}

#[inline]
fn mk_res(values: Vec<Nat>, steps: Nat, first_zero: StopResult, terminated: bool) -> EvalResult {
    EvalResult {
        values,
        steps,
        first_zero,
        terminated,
    }
}

fn step_countdown_pass(
    pool: &mut Pool,
    region: &RegionIr,
    state: &mut [Nat],
    sub_in: &mut SmallVec<[Nat; 16]>,
    budget: &BitBudget,
) -> Result<(), EvalError> {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                step_ops_nat(ops, state);
                check_state_budget(state, budget)?;
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } => {
                let k = state[*timer as usize].clone();
                if k.is_zero() || guard.is_some_and(|gv| state[gv as usize].is_zero()) {
                    continue;
                }
                if !child.items.is_empty() && child.width > 0 {
                    sub_in.clear();
                    sub_in.extend(l2p.iter().map(|&pv| state[pv as usize].clone()));
                    let cr = eval_call_fast(pool, child, sub_in, &k, None)?;
                    debug_assert_eq!(cr.steps, k);
                    for (v, &pv) in cr.values.into_iter().zip(l2p.iter()) {
                        state[pv as usize] = v;
                    }
                }
                state[*timer as usize].sub_assign_ref(&k);
                if let Some(cv) = *counter {
                    state[cv as usize].add_assign_owned(&k);
                }
                check_state_budget(state, budget)?;
            }
        }
    }
    Ok(())
}

fn eval_dead_calls_flat_tail(
    pool: &mut Pool,
    region: &RegionIr,
    state: &[Nat],
    done: u64,
    rem: &Nat,
    sv: Option<usize>,
) -> Result<EvalResult, EvalError> {
    let mut flat_ops: Vec<CompactOp> = Vec::new();
    for item in &region.items {
        if let RegionItem::FlatBlock(ops) = item {
            flat_ops.extend_from_slice(ops);
        }
    }
    let dn = Nat::from_u64(done);
    let flat_ir = region_from_flat_ops(flat_ops, region.width);
    let tail = eval_region_with_pool(pool, &flat_ir, state, rem, sv)?;
    let total = dn.add_ref(&tail.steps);
    let fz = match tail.first_zero {
        StopResult::Found(_) if !tail.terminated => StopResult::UpTo(total.clone()),
        StopResult::Found(t) => StopResult::Found(dn.add_ref(&t)),
        StopResult::UpTo(t) => StopResult::UpTo(dn.add_ref(&t)),
        StopResult::Never => StopResult::Never,
    };
    Ok(mk_res(tail.values, total, fz, tail.terminated))
}

/// Exact evaluator for depth-independent `CountdownTimerClosed` regions.
///
/// Executes each outer pass over `FlatBlock`s and evaluates each `CallNode` body in a single
/// accelerated call (`eval_call_fast`) for `k = state[timer]` iterations, transferring `k` from
/// `timer` to `counter` (if any). Short-circuits remaining `T - done` passes upon exact fixed
/// point, Brent cycle acceleration over non-write-only core variables (with `BitBudget` pre-check),
/// or recursive dead-call reachability collapsing to flat L0.
pub fn try_eval_countdown_timer_closed_l0(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !is_countdown_timer_closed_l0(region)
        || initial.len() != region.width
        || stop_variable.is_some_and(|sv| sv >= region.width)
    {
        return Ok(None);
    }
    let budget = pool.config().bit_budget;
    check_state_budget(initial, &budget)?;
    if stop_variable.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(mk_res(
            initial.to_vec(),
            Nat::ZERO,
            StopResult::Found(Nat::ZERO),
            true,
        )));
    }
    if steps.is_zero() {
        let fz = stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(Nat::ZERO));
        return Ok(Some(mk_res(initial.to_vec(), Nat::ZERO, fz, false)));
    }
    let w = region.width;
    let mut is_wo = vec![false; w];
    region
        .ports
        .write_only()
        .for_each(|v| is_wo[v as usize] = true);

    let (mut state, mut prev) = (initial.to_vec(), Vec::with_capacity(w));
    let mut sub_in: SmallVec<[Nat; 16]> = SmallVec::new();
    let (mut power, mut lam, mut tortoise) = (1u64, 0u64, initial.to_vec());
    let cap = steps
        .to_u64()
        .map_or(MAX_OUTER_PASSES, |t| t.min(MAX_OUTER_PASSES));
    for done in 1..=cap {
        prev.clone_from(&state);
        step_countdown_pass(pool, region, &mut state, &mut sub_in, &budget)?;
        if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
            let d = Nat::from_u64(done);
            return Ok(Some(mk_res(state, d.clone(), StopResult::Found(d), true)));
        }
        if state == prev {
            return Ok(Some(mk_res(state, steps.clone(), StopResult::Never, false)));
        }
        if steps.to_u64() == Some(done) {
            let d = Nat::from_u64(done);
            let fz = stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(d.clone()));
            return Ok(Some(mk_res(state, d, fz, false)));
        }
        lam += 1;
        if (0..w).all(|i| is_wo[i] || state[i] == tortoise[i]) {
            let rem = steps.sub_u64_checked(done).unwrap();
            let (q, r) = rem.div_rem_u64(lam);
            if !q.is_zero() {
                let q_bits = q.bit_len();
                for (wi, &wo) in is_wo.iter().enumerate() {
                    if !wo {
                        continue;
                    }
                    let delta = state[wi].sub_checked(&tortoise[wi]).unwrap();
                    if !delta.is_zero() {
                        let est = q_bits.saturating_add(delta.bit_len()).saturating_sub(1);
                        budget.check_value_bits(est)?;
                        let add = q.mul_ref(&delta);
                        state[wi].add_assign_val(add);
                    }
                }
                check_state_budget(&state, &budget)?;
            }
            for _ in 0..r {
                step_countdown_pass(pool, region, &mut state, &mut sub_in, &budget)?;
            }
            return Ok(Some(mk_res(state, steps.clone(), StopResult::Never, false)));
        }
        if lam == power {
            tortoise.clone_from(&state);
            power <<= 1;
            lam = 0;
        }
        match classify_tail_deadness(region, &state) {
            TailDead::CallsLive => {}
            TailDead::FixedPoint => {
                return Ok(Some(mk_res(state, steps.clone(), StopResult::Never, false)));
            }
            TailDead::FlatLive => {
                let rem = steps.sub_u64_checked(done).unwrap();
                let r = eval_dead_calls_flat_tail(pool, region, &state, done, &rem, stop_variable)?;
                return Ok(Some(r));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
    use crate::hierarchy::step_region_with_pool;
    use blind_codec::{decode, Limits, Node, Row};
    use blind_ir::lower_tree;
    use std::time::Instant;

    fn oracle(
        pool: &mut Pool,
        ir: &RegionIr,
        init: &[Nat],
        n: u64,
        sv: Option<usize>,
    ) -> EvalResult {
        if sv.is_some_and(|s| init[s].is_zero()) {
            return mk_res(init.to_vec(), Nat::ZERO, StopResult::Found(Nat::ZERO), true);
        }
        let mut st = init.to_vec();
        for t in 1..=n {
            step_region_with_pool(pool, ir, &mut st).unwrap();
            if sv.is_some_and(|s| st[s].is_zero()) {
                let tn = Nat::from_u64(t);
                return mk_res(st, tn.clone(), StopResult::Found(tn), true);
            }
        }
        let nn = Nat::from_u64(n);
        let fz = sv.map_or(StopResult::Never, |_| StopResult::UpTo(nn.clone()));
        mk_res(st, nn, fz, false)
    }

    fn check_par(pool: &mut Pool, ir: &RegionIr, init: &[Nat], n: u64, sv: Option<usize>) {
        let tn = Nat::from_u64(n);
        let got = try_eval_countdown_timer_closed_l0(pool, ir, init, &tn, sv)
            .unwrap()
            .expect("expected Some");
        let exp = oracle(pool, ir, init, n, sv);
        assert_eq!(got.values, exp.values);
        assert_eq!((got.steps, got.terminated), (exp.steps, exp.terminated));
        match (&got.first_zero, &exp.first_zero) {
            (StopResult::Found(a), StopResult::Found(b))
            | (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b),
            (StopResult::Never, StopResult::Never) => {}
            (StopResult::Never, StopResult::UpTo(_)) => {
                assert!(!oracle(pool, ir, &got.values, 24, sv).terminated);
            }
            _ => panic!("{:?} vs {:?}", got.first_zero, exp.first_zero),
        }
    }

    #[test]
    fn countdown_timer_cited_pids_and_large_scale_parity() {
        let (mut pool, lim) = (Pool::default(), Limits::default());
        let cited = [
            7_900_273u64,
            8_283_601,
            10_776_685,
            10_840_573,
            4_245_000_839,
            4_245_001_318,
            4_245_001_323,
        ];
        for pid in cited {
            let ir = pool.analyze(&Nat::from_u64(pid), &lim, None).unwrap();
            assert!(is_countdown_timer_closed_l0(&ir), "PID {pid}");
            for seed in 0u64..3 {
                let init: Vec<Nat> = (0..ir.width)
                    .map(|i| {
                        let b = (i as u64 + seed * 3) % 7;
                        Nat::from_u64(b + u64::from(seed != 2 || i != 0))
                    })
                    .collect();
                for t in [0u64, 1, 5, 25] {
                    check_par(&mut pool, &ir, &init, t, None);
                    for sv in 0..ir.width {
                        check_par(&mut pool, &ir, &init, t, Some(sv));
                    }
                }
            }
            let bi: Vec<Nat> = (0..ir.width)
                .map(|i| Nat::from_u64(100_000 + i as u64))
                .collect();
            let t1e6 = Nat::from_u64(1_000_000);
            let big = pool.evaluate(&ir, &bi, &t1e6, None).unwrap();
            let dir = try_eval_countdown_timer_closed_l0(&mut pool, &ir, &bi, &t1e6, None)
                .unwrap()
                .unwrap();
            assert_eq!(big, dir);
            assert_eq!(big.values, oracle(&mut pool, &ir, &bi, 20, None).values);
        }
        let mut fresh = Pool::default();
        let p79 = Nat::from_u64(7_900_273);
        let ir79 = fresh.analyze(&p79, &lim, None).unwrap();
        let cert = fresh.inspect_ir(&ir79, Some(&p79), None).unwrap();
        assert!(cert
            .solver_recipe
            .iter()
            .any(|s| s == "CountdownTimerClosedL0"));
        let i79: Vec<Nat> = (0..ir79.width)
            .map(|i| Nat::from_u64(100_000 + i as u64))
            .collect();
        let t1e5 = Nat::from_u64(100_000);
        let t0 = Instant::now();
        let rc = fresh.evaluate(&ir79, &i79, &t1e5, None).unwrap();
        let cu = t0.elapsed().as_micros();
        let t1 = Instant::now();
        let rw = fresh.evaluate(&ir79, &i79, &t1e5, None).unwrap();
        let wu = t1.elapsed().as_micros();
        assert_eq!(rc, rw);
        eprintln!("[countdown_timer] PID 7900273: cold={cu}us warm={wu}us");
    }

    #[test]
    fn countdown_timer_100_canonical_l1_guards_counters_and_wide() {
        let (mut pool, lim) = (Pool::default(), Limits::default());
        let (mut n, mut wg, mut wc, mut pid) = (0usize, 0usize, 0usize, 19u64);
        while n < 100 {
            let ir = lower_tree(&decode(&Nat::from_u64(pid), &lim, None).unwrap()).unwrap();
            pid += 1;
            if !is_countdown_timer_closed_l0(&ir) || ir.width > 12 {
                continue;
            }
            let hg = ir
                .items
                .iter()
                .any(|i| matches!(i, RegionItem::CallNode { guard: Some(_), .. }));
            let hc = ir.items.iter().any(|i| {
                matches!(
                    i,
                    RegionItem::CallNode {
                        counter: Some(_),
                        ..
                    }
                )
            });
            if n >= 60 && !hg && !hc {
                continue;
            }
            (wg, wc) = (wg + usize::from(hg), wc + usize::from(hc));
            let init: Vec<Nat> = (0..ir.width)
                .map(|i| Nat::from_u64(((i as u64 + pid) % 5) + 1))
                .collect();
            for sv in (0..ir.width).map(Some).chain(std::iter::once(None)) {
                check_par(&mut pool, &ir, &init, 12, sv);
            }
            n += 1;
        }
        assert!(wg > 0 && wc > 0);
        let mk_o = |s: &[u32], g: &[u32], t: &[u32]| Node::Ordinary(Row::new(s, g, t));
        let bad = lower_tree(&[Node::Call {
            header: Row::new(&[0u32][..], &[1u32][..], &[][..]),
            body: vec![mk_o(&[1, 2], &[], &[3])],
        }])
        .unwrap();
        assert!(!is_countdown_timer_closed_l0(&bad));
        let mut wn: Vec<Node> = (0u32..65).map(|i| mk_o(&[i], &[], &[i + 1])).collect();
        wn.push(Node::Call {
            header: Row::new(&[65u32][..], &[66u32][..], &[67u32][..]),
            body: vec![mk_o(&[68, 69], &[], &[70])],
        });
        let wir = lower_tree(&wn).unwrap();
        assert!(wir.width > 64 && is_countdown_timer_closed_l0(&wir));
        assert_eq!(
            classify_hierarchy_kind(&wir),
            HierarchyClass::AutonomousCalls
        );
        let mut wi = vec![Nat::ZERO; wir.width];
        for (k, v) in [(64, 5), (66, 1), (68, 9), (69, 4)] {
            wi[k] = Nat::from_u64(v);
        }
        check_par(&mut pool, &wir, &wi, 10, Some(69));
    }
}
