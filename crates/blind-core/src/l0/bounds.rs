use std::collections::VecDeque;

use blind_bigint::{BitBudget, Nat};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;

use crate::d0::{GuardFlowPlan, MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::l0::positive_fir::{
    add_deb_mul, pow_reservoir_step, sq_md, step_md, try_shortcut_reservoir_step,
    ReservoirShortcutOutcome as Rso,
};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

/// Potential certificate kind for global or finite-supply L0 bounding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundKind {
    TotalFlow,
    CoreBounded,
    Rate,
    Ladder,
}

/// Certified integer potential `W` (`0..=8` per variable) proving flow/core/rate/ladder bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundCertificate {
    pub kind: BoundKind,
    pub weights: Vec<u64>,
    pub ladder_weights: Option<Vec<u64>>,
}

impl BoundCertificate {
    /// Verify this certificate against every instruction in `ops`.
    #[must_use]
    pub fn verify(&self, ops: &[CompactOp], w: usize) -> bool {
        match (self.kind, &self.ladder_weights) {
            (BoundKind::Ladder, Some(w1)) => check_ladder_certificate(ops, w, &self.weights, w1),
            (BoundKind::Ladder, None) | (_, Some(_)) => false,
            (kind, None) => check_certificate(ops, w, &self.weights, kind),
        }
    }
}

fn sum_w(sl: &[u32], w: usize, wt: &[u64], init: u64, nz: bool) -> Option<u64> {
    sl.iter().try_fold(init, |a, &v| {
        let u = v as usize;
        (u < w && (!nz || wt[u] > 0)).then(|| a.checked_add(wt[u]))?
    })
}

/// Verify an integer potential `W` against every instruction in `ops`.
#[must_use]
pub fn check_certificate(ops: &[CompactOp], w: usize, weights: &[u64], kind: BoundKind) -> bool {
    if kind == BoundKind::Ladder {
        return weights.len() == 2 * w
            && check_ladder_certificate(ops, w, &weights[..w], &weights[w..]);
    }
    let cb = kind == BoundKind::CoreBounded;
    weights.len() == w
        && ops.iter().all(|op| {
            let l = sum_w(op.src_slice(), w, weights, 0, cb);
            let init = u64::from(kind == BoundKind::TotalFlow && op.is_delta());
            let r = sum_w(op.target_slice(), w, weights, init, false);
            let rate = kind != BoundKind::Rate || !op.is_delta() || l.is_some_and(|x| x > 0);
            rate && matches!((l, r), (Some(a), Some(b)) if a >= b)
        })
}

/// Verify a two-tier `Ladder` certificate `(w0, w1)` against every instruction in `ops`.
#[must_use]
pub fn check_ladder_certificate(ops: &[CompactOp], w: usize, w0: &[u64], w1: &[u64]) -> bool {
    let pair = |op: &CompactOp, wt: &[u64]| {
        sum_w(op.src_slice(), w, wt, 0, false).zip(sum_w(op.target_slice(), w, wt, 0, false))
    };
    w0.len() == w
        && w1.len() == w
        && ops.iter().all(|op| {
            pair(op, w0)
                .zip(pair(op, w1))
                .is_some_and(|((x0, y0), (x1, y1))| {
                    (!op.is_delta() || x1 > 0) && x0 >= y0 && x1.saturating_add(x0) >= y1
                })
        })
}

/// Find a compact integer potential `W` with weights in `0..=8` via column-deduplicated CSP.
#[must_use]
pub fn find_small_potential(
    ops: &[CompactOp],
    w: usize,
    kind: BoundKind,
) -> Option<BoundCertificate> {
    if w == 0 || w * ops.len().max(1) > 65_536 {
        return None;
    }
    let lad = kind == BoundKind::Ladder;
    let (sz, off) = (if lad { 2 * w } else { w }, usize::from(lad) * w);
    let (mut rows, mut rhs, mut lo) = (Vec::new(), Vec::new(), vec![0i64; sz]);
    let loss_row = |op: &CompactOp, o: usize| {
        let mut r = vec![0i64; sz];
        op.src_slice().iter().for_each(|&s| r[o + s as usize] += 1);
        op.target_slice()
            .iter()
            .for_each(|&t| r[o + t as usize] -= 1);
        r
    };
    for op in ops {
        if kind == BoundKind::CoreBounded {
            op.src_slice().iter().for_each(|&s| lo[s as usize] = 1);
        }
        let mut loss = loss_row(op, off);
        if lad {
            rows.push(loss_row(op, 0));
            op.src_slice().iter().for_each(|&s| loss[s as usize] += 1);
            rows.push(loss);
            rhs.extend([0, 0]);
        } else {
            rows.push(loss);
            rhs.push(i64::from(kind == BoundKind::TotalFlow && op.is_delta()));
        }
        if matches!(kind, BoundKind::Rate | BoundKind::Ladder) && op.is_delta() {
            let mut drow = vec![0i64; sz];
            op.src_slice()
                .iter()
                .for_each(|&s| drow[off + s as usize] = 1);
            rows.push(drow);
            rhs.push(1);
        }
    }
    [1i64, 2, 4, 8].into_iter().find_map(|b| {
        let wt = csp_search(&rows, &rhs, b, &lo)?;
        let (weights, ladder_weights) = if lad {
            (wt[..w].to_vec(), Some(wt[w..].to_vec()))
        } else {
            (wt, None)
        };
        let c = BoundCertificate {
            kind,
            weights,
            ladder_weights,
        };
        c.verify(ops, w).then_some(c)
    })
}

/// Classify `ops` in order: `TotalFlow`, `CoreBounded`, `Rate`, then `Ladder`.
#[must_use]
pub fn classify_bounds(ops: &[CompactOp], width: usize) -> Option<BoundCertificate> {
    use BoundKind::{CoreBounded, Ladder, Rate, TotalFlow};
    [TotalFlow, CoreBounded, Rate, Ladder]
        .into_iter()
        .find_map(|k| find_small_potential(ops, width, k))
}

fn csp_search(rows: &[Vec<i64>], rhs: &[i64], bound: i64, lower: &[i64]) -> Option<Vec<u64>> {
    let (m, w) = (rows.len(), lower.len());
    let mut map: FxHashMap<Vec<i64>, usize> = FxHashMap::default();
    let (mut vg, mut cnt, mut ilo, mut ihi, mut terms, mut inc) = (
        vec![0; w],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        vec![Vec::new(); m],
        Vec::new(),
    );
    for (j, &lj) in lower.iter().enumerate() {
        let col: Vec<i64> = rows.iter().map(|r| r[j]).collect();
        let g = *map.entry(col.clone()).or_insert_with(|| {
            let g = cnt.len();
            cnt.push(0);
            ilo.push(0);
            ihi.push(0);
            inc.push(Vec::new());
            for (pc, &c) in col.iter().enumerate().filter(|(_, &c)| c != 0) {
                terms[pc].push((g, c));
                inc[g].push(pc);
            }
            g
        });
        (vg[j], cnt[g], ilo[g]) = (g, cnt[g] + 1, ilo[g] + lj);
        if !inc[g].is_empty() {
            ihi[g] += bound;
        }
    }
    let (mut stack, mut nodes, mut work) = (vec![(ilo.clone(), ihi)], 0usize, 0usize);
    'node: while let Some((mut lo, mut hi)) = stack.pop() {
        nodes += 1;
        if nodes > 256 {
            return None;
        }
        let (mut q, mut in_q) = ((0..m).collect::<VecDeque<_>>(), vec![true; m]);
        while let Some(pc) = q.pop_front() {
            in_q[pc] = false;
            work += 1 + terms[pc].len();
            let ms: i64 = terms[pc]
                .iter()
                .map(|&(g, c)| c * if c > 0 { hi[g] } else { lo[g] })
                .sum();
            if work > 100_000 {
                return None;
            }
            if ms < rhs[pc] {
                continue 'node;
            }
            for &(g, c) in &terms[pc] {
                let prev = (lo[g], hi[g]);
                if c > 0 {
                    lo[g] = lo[g].max((rhs[pc] - (ms - c * hi[g]) + c - 1).div_euclid(c));
                } else {
                    hi[g] = hi[g].min(((ms - c * lo[g]) - rhs[pc]).div_euclid(-c));
                }
                if lo[g] > hi[g] {
                    continue 'node;
                }
                if (lo[g], hi[g]) != prev {
                    for &o in &inc[g] {
                        if !core::mem::replace(&mut in_q[o], true) {
                            q.push_back(o);
                        }
                    }
                }
            }
        }
        let p = (0..m)
            .filter(|&pc| terms[pc].iter().map(|&(g, c)| c * lo[g]).sum::<i64>() < rhs[pc])
            .flat_map(|pc| {
                terms[pc]
                    .iter()
                    .filter(|&&(g, c)| c > 0 && lo[g] < hi[g])
                    .map(|&(g, _)| g)
            })
            .max_by_key(|&g| (inc[g].len(), -(hi[g] - lo[g])));
        let Some(p) = p else {
            let mut ex: Vec<i64> = lo.iter().zip(&ilo).map(|(a, b)| a - b).collect();
            let mut wt = Vec::with_capacity(w);
            for (j, &lj) in lower.iter().enumerate() {
                let g = (bound - lj).min(ex[vg[j]]).max(0);
                ex[vg[j]] -= g;
                wt.push((lj + g) as u64);
            }
            return ex.iter().all(|&e| e == 0).then_some(wt);
        };
        if stack.len() + (hi[p] - lo[p] + 1) as usize > 256 {
            return None;
        }
        for val in (lo[p]..=hi[p]).rev() {
            let (mut l2, mut h2) = (lo.clone(), hi.clone());
            (l2[p], h2[p]) = (val, val);
            stack.push((l2, h2));
        }
    }
    None
}

/// Boolean backward reader proof: `mask[v] == true` certifies `next_pass[v] >= cur[v]`.
#[must_use]
pub fn lower_diagonal_mask(ops: &[CompactOp], w: usize) -> Vec<bool> {
    let words = w.div_ceil(64).max(1);
    let (mut cols, z) = (vec![vec![0u64; words]; w], vec![0u64; words]);
    (0..w).for_each(|v| cols[v][v / 64] = 1u64 << (v % 64));
    for op in ops.iter().rev() {
        let t = op.target_slice();
        let x = t.first().map_or(&z, |&v| &cols[v as usize]).clone();
        let y = t.get(1).map_or(&z, |&v| &cols[v as usize]).clone();
        let a = op.sources[0] as usize;
        if !op.is_delta() {
            for k in 0..words {
                let u = x[k] | y[k];
                cols[a][k] = if op.nguard > 0 { cols[a][k] & u } else { u };
            }
        } else {
            let b = op.sources[1] as usize;
            let (oa, ob, bw, bb) = (cols[a].clone(), cols[b].clone(), b / 64, 1u64 << (b % 64));
            for k in 0..words {
                let (pb, two, one) = (if k == bw { bb } else { 0 }, x[k] & y[k], x[k] ^ y[k]);
                cols[a][k] = oa[k] & (two | (one & (!ob[k] | !pb)));
                cols[b][k] = ob[k] & (two | (one & (!oa[k] | pb)));
            }
        }
    }
    (0..w)
        .map(|v| ((cols[v][v / 64] >> (v % 64)) & 1) != 0)
        .collect()
}

pub(crate) fn live_ops_from_state(ops: &[CompactOp], state: &[Nat]) -> Vec<CompactOp> {
    let mut pos: Vec<bool> = state.iter().map(|v| !v.is_zero()).collect();
    let ok = |op: &CompactOp, p: &[bool]| {
        op.src_slice().iter().all(|&s| p[s as usize])
            && op.guard_slice().iter().all(|&g| p[g as usize])
    };
    while ops.iter().fold(false, |mut ch, op| {
        if ok(op, &pos) {
            op.target_slice()
                .iter()
                .for_each(|&t| ch |= !core::mem::replace(&mut pos[t as usize], true));
        }
        ch
    }) {}
    ops.iter().copied().filter(|op| ok(op, &pos)).collect()
}

fn support_fz(mat: &NatMatrix, state: &[Nat], sv: usize) -> StopResult {
    SupportGraph::new(SupportMatrix::from_nat_matrix(mat))
        .first_zero(&MaskKey::from_state(state), sv)
}

fn brent_clamped_fz(
    live: &[CompactOp],
    state: &[Nat],
    sv: usize,
    clamp_one: &[bool],
    rem: Option<&Nat>,
    max_iters: usize,
) -> (Vec<Nat>, Nat, StopResult) {
    let clamp = |xs: &mut [Nat]| {
        xs.iter_mut()
            .zip(clamp_one)
            .filter(|(v, &c)| c && !v.is_zero())
            .for_each(|(v, _)| *v = Nat::ONE);
    };
    let mut x = state.to_vec();
    clamp(&mut x);
    let (mut ckpt, mut per, mut pwr, mut steps) = (x.clone(), 0u64, 1u64, Nat::ZERO);
    for _ in 0..max_iters {
        if rem.is_some_and(|r| &steps >= r) {
            return (x, steps.clone(), StopResult::UpTo(steps));
        }
        step_ops_nat(live, &mut x);
        clamp(&mut x);
        steps = steps.add_u64(1);
        if x[sv].is_zero() {
            return (x, steps.clone(), StopResult::Found(steps));
        }
        if x == ckpt {
            return (x, steps, StopResult::Never);
        }
        per += 1;
        if per == pwr {
            (ckpt, pwr, per) = (x.clone(), pwr.saturating_mul(2), 0);
        }
    }
    (x, steps.clone(), StopResult::UpTo(steps))
}

/// Backward-closed delta core vs boolean-clamped exterior slice for finite-quotient cycles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreQuotientSlice {
    pub exact_core: Vec<bool>,
    pub exterior_mask: Vec<bool>,
}

/// Partition `0..width` into `(exact_core, exterior_mask)` by closing delta sources backward
/// along all D0 edges `src -> target`.
#[must_use]
pub fn compute_core_quotient_slice(ops: &[CompactOp], width: usize) -> CoreQuotientSlice {
    let mut exact_core = vec![false; width];
    for op in ops.iter().filter(|op| op.is_delta()) {
        op.src_slice()
            .iter()
            .filter(|&&s| (s as usize) < width)
            .for_each(|&s| exact_core[s as usize] = true);
    }
    while ops.iter().fold(false, |mut ch, op| {
        if !op.is_delta()
            && op
                .target_slice()
                .iter()
                .any(|&t| (t as usize) < width && exact_core[t as usize])
        {
            let s = op.sources[0] as usize;
            ch |= s < width && !core::mem::replace(&mut exact_core[s], true);
        }
        ch
    }) {}
    CoreQuotientSlice {
        exterior_mask: exact_core.iter().map(|&c| !c).collect(),
        exact_core,
    }
}

fn is_structurally_never(live: &[CompactOp], w: usize, sv: usize) -> bool {
    live.is_empty()
        || !live.iter().any(|op| op.src_slice().contains(&(sv as u32)))
        || lower_diagonal_mask(live, w)[sv]
}

/// Evaluate exact `first_zero` via `(exact_core, exterior_mask)` finite-quotient Brent cycle
/// detection up to `max_iters` steps (bounded by `steps`).
#[must_use]
pub fn try_eval_core_quotient_first_zero(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    sv: usize,
    max_iters: usize,
) -> StopResult {
    if sv >= width || steps.is_zero() {
        return StopResult::UpTo(Nat::ZERO);
    }
    if initial[sv].is_zero() {
        return StopResult::Found(Nat::ZERO);
    }
    let live = live_ops_from_state(ops, initial);
    if is_structurally_never(&live, width, sv) {
        return StopResult::Never;
    }
    let ext = compute_core_quotient_slice(&live, width).exterior_mask;
    brent_clamped_fz(&live, initial, sv, &ext, Some(steps), max_iters).2
}

/// Horizon-free exact `StopResult::Never` promotion from `state` (`state[sv] > 0`).
pub fn try_prove_never_after_horizon(
    ops: &[CompactOp],
    w: usize,
    state: &[Nat],
    sv: usize,
    bgt: &BitBudget,
) -> bool {
    if sv >= w || state[sv].is_zero() {
        return false;
    }
    let live = live_ops_from_state(ops, state);
    if is_structurally_never(&live, w, sv)
        || crate::l0::parametric_util::try_prove_never_parametric(&live, w, state, sv)
        || crate::l0::positive_regime::try_prove_never_positive_regime(&live, w, state, sv)
            .is_some()
        || crate::l0::cvass_never::find_pass_modular_never_cert(&live, w, state, sv).is_some()
    {
        return true;
    }
    let cert = classify_bounds(&live, w);
    if cert.as_ref().is_some_and(|c| {
        c.kind == BoundKind::TotalFlow
            && c.weights
                .iter()
                .zip(state)
                .all(|(&wt, v)| wt == 0 || v.is_zero())
    }) {
        let d0: Vec<CompactOp> = live.iter().copied().filter(|op| !op.is_delta()).collect();
        let inf = Nat::from_u64(1_000_000_000_000);
        if d0.is_empty()
            || GuardFlowPlan::new(d0, w)
                .evaluate(state, &inf, Some(sv), bgt)
                .is_ok_and(|r| r.first_zero == StopResult::Never)
        {
            return true;
        }
    }
    let ext = compute_core_quotient_slice(&live, w).exterior_mask;
    let it = if cert.is_some() { 4096 } else { 64 };
    brent_clamped_fz(&live, state, sv, &ext, None, it).2 == StopResult::Never
}

/// Backward topological obligation profile for a produced-reservoir finite-supply component.
#[derive(Clone, Debug)]
pub struct FiniteSupplyProfile {
    pub width: usize,
    pub res_vars: Vec<usize>,
    pub in_cone: Vec<bool>,
    pub weights: Vec<Nat>,
    pub is_barrier: Vec<bool>,
}

impl FiniteSupplyProfile {
    #[must_use]
    pub fn analyze(ops: &[CompactOp], width: usize) -> Option<Self> {
        if width == 0 || ops.is_empty() || !ops.iter().any(CompactOp::is_delta) {
            return None;
        }
        let (mut in_f, mut vfin) = (vec![false; ops.len()], vec![false; width]);
        while {
            vfin.fill(true);
            for (_, op) in ops.iter().enumerate().filter(|&(pc, _)| !in_f[pc]) {
                op.target_slice()
                    .iter()
                    .for_each(|&t| vfin[t as usize] = false);
            }
            ops.iter().enumerate().fold(false, |mut ch, (pc, op)| {
                if !in_f[pc] && op.src_slice().iter().all(|&s| vfin[s as usize]) {
                    (in_f[pc], ch) = (true, true);
                }
                ch
            })
        } {}
        let mut is_res = vec![false; width];
        for op in ops.iter().filter(|op| op.is_delta()) {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            if !is_res[s0] && !is_res[s1] {
                is_res[match (vfin[s0], vfin[s1]) {
                    (true, true) => s0.min(s1),
                    (true, false) => s0,
                    (false, true) => s1,
                    (false, false) => return None,
                }] = true;
            }
        }
        let res_vars: Vec<usize> = (0..width).filter(|&v| is_res[v]).collect();
        let mut in_cone = is_res.clone();
        while ops.iter().fold(false, |mut ch, op| {
            if op.target_slice().iter().any(|&t| in_cone[t as usize]) {
                op.src_slice()
                    .iter()
                    .for_each(|&s| ch |= !core::mem::replace(&mut in_cone[s as usize], true));
            }
            ch
        }) {}
        if (0..width).any(|v| in_cone[v] && !vfin[v]) {
            return None;
        }
        let mut weights: Vec<Nat> = in_cone
            .iter()
            .map(|&b| Nat::from_u64(u64::from(b)))
            .collect();
        for round in 0..=width {
            let mut ch = false;
            for op in ops {
                let st = op
                    .target_slice()
                    .iter()
                    .fold(Nat::ZERO, |a, &t| a.add_ref(&weights[t as usize]));
                for &s in op.src_slice() {
                    if in_cone[s as usize] && st > weights[s as usize] {
                        if st.bit_len() > 2048 || round == width {
                            return None;
                        }
                        (weights[s as usize], ch) = (st.clone(), true);
                    }
                }
            }
            if !ch {
                break;
            }
        }
        let is_barrier = ops
            .iter()
            .map(|op| {
                let (s0, d) = (op.sources[0] as usize, op.is_delta());
                op.target_slice().iter().any(|&t| is_res[t as usize])
                    || (!d && is_res[s0])
                    || (d && is_res[s0] && is_res[op.sources[1] as usize])
            })
            .collect();
        Some(Self {
            width,
            res_vars,
            in_cone,
            weights,
            is_barrier,
        })
    }

    #[must_use]
    pub fn potential(&self, state: &[Nat]) -> Nat {
        self.weights
            .iter()
            .zip(state)
            .filter(|(_, v)| !v.is_zero())
            .fold(Nat::ZERO, |a, (wt, v)| a.add_ref(&wt.mul_ref(v)))
    }

    #[must_use]
    pub fn saturate_state(&self, state: &[Nat], cap: &Nat) -> Vec<Nat> {
        let m = |v, x: &Nat| {
            if self.in_cone[v] {
                x.clone()
            } else {
                x.min_ref(cap).clone()
            }
        };
        state.iter().enumerate().map(|(v, x)| m(v, x)).collect()
    }
}

type EdgeFact = Option<(MaskKey, NatMatrix, Vec<Vec<Nat>>)>;

fn add_row(dst: &mut [Nat], src: &[Nat]) {
    dst.iter_mut()
        .zip(src)
        .for_each(|(d, s)| d.add_assign_owned(s));
}

fn build_edge_facts(
    ops: &[CompactOp],
    prof: &FiniteSupplyProfile,
    res_idx: &[usize],
    cur: &MaskKey,
) -> EdgeFact {
    let w = prof.width;
    let mut pos: Vec<bool> = (0..w).map(|i| cur.test(i)).collect();
    let (mut rows, mut debits) = (
        vec![Nat::ZERO; w * w],
        vec![vec![Nat::ZERO; w]; prof.res_vars.len()],
    );
    (0..w).for_each(|i| rows[i * w + i] = Nat::ONE);
    for (pc, op) in ops.iter().enumerate() {
        if !op.src_slice().iter().all(|&s| pos[s as usize])
            || !op.guard_slice().iter().all(|&g| pos[g as usize])
        {
            continue;
        }
        if prof.is_barrier[pc] {
            return None;
        }
        let s0 = op.sources[0] as usize;
        let s1 = op.sources.get(1).copied().unwrap_or(0) as usize;
        let (u, deb_r) = match (
            op.is_delta(),
            res_idx[s0] != usize::MAX,
            res_idx[s1] != usize::MAX,
        ) {
            (false, _, _) => (s0, None),
            (true, true, false) => (s1, Some(res_idx[s0])),
            (true, false, true) => (s0, Some(res_idx[s1])),
            _ => return None,
        };
        let u_row = rows[u * w..(u + 1) * w].to_vec();
        if let Some(r) = deb_r {
            if prof.res_vars.iter().any(|&rv| !u_row[rv].is_zero()) {
                return None;
            }
            add_row(&mut debits[r], &u_row);
        }
        rows[u * w..(u + 1) * w].fill(Nat::ZERO);
        pos[u] = false;
        for &t in op.target_slice() {
            add_row(&mut rows[t as usize * w..(t as usize + 1) * w], &u_row);
            pos[t as usize] = true;
        }
    }
    let mut nm = MaskKey::zeros(w);
    (0..w).filter(|&i| pos[i]).for_each(|i| nm.set(i));
    Some((nm, NatMatrix::from_dense(w, w, rows), debits))
}

fn sat_cross(
    mat: &NatMatrix,
    debs: &[Vec<Nat>],
    s: &[Nat],
    avail: &[Nat],
    rem: &Nat,
    cap: &Nat,
) -> (Nat, Vec<Nat>, Vec<Nat>) {
    let over = |ds: &[Nat]| ds.iter().zip(avail).any(|(d, a)| d > a);
    if over(&step_md(mat, debs, s, Some(cap)).1) {
        return (Nat::ZERO, s.to_vec(), vec![Nat::ZERO; debs.len()]);
    }
    let (ub, two) = (BitBudget::unbounded(), Nat::from_u64(2));
    let mut tbls = vec![(mat.clone(), debs.to_vec(), Nat::ONE)];
    while &tbls.last().unwrap().2.mul_ref(&two) <= rem {
        let (ref mp, ref dp, ref p2) = *tbls.last().unwrap();
        let (np2, (ms, ds)) = (p2.mul_ref(&two), sq_md(mp, dp, Some(cap), &ub).unwrap());
        let stop = over(&step_md(&ms, &ds, s, Some(cap)).1);
        tbls.push((ms, ds, np2));
        if stop {
            break;
        }
    }
    let (mut ck, mut cs, mut cd) = (Nat::ZERO, s.to_vec(), vec![Nat::ZERO; debs.len()]);
    for (mi, di, p2) in tbls.iter().rev() {
        let cand = ck.add_ref(p2);
        if &cand <= rem {
            let (ns, ex) = step_md(mi, di, &cs, Some(cap));
            let nd: Vec<Nat> = cd
                .iter()
                .zip(&ex)
                .map(|(a, b)| a.add_ref(b).min_ref(cap).clone())
                .collect();
            if !over(&nd) {
                (ck, cs, cd) = (cand, ns, nd);
            }
        }
    }
    (ck, cs, cd)
}

pub(crate) fn mk_eval(v: Vec<Nat>, s: Nat, f: StopResult, t: bool) -> EvalResult {
    EvalResult {
        values: v,
        steps: s,
        first_zero: f,
        terminated: t,
    }
}

fn run_produced_reservoir(
    ops: &[CompactOp],
    w: usize,
    initial: &[Nat],
    steps: &Nat,
    sv_opt: Option<usize>,
    sat: bool,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if (!sat && w > 64) || steps.is_zero() {
        return Ok(None);
    }
    let Some(prof) = FiniteSupplyProfile::analyze(ops, w) else {
        return Ok(None);
    };
    let mut res_idx = vec![usize::MAX; w];
    prof.res_vars
        .iter()
        .enumerate()
        .for_each(|(r, &rv)| res_idx[rv] = r);
    let off_cone: Vec<bool> = prof.in_cone.iter().map(|&b| !b).collect();
    let mut state = initial.to_vec();
    if sat {
        let c = prof.potential(initial).add_u64(1);
        bgt.check_value_bits(c.bit_len())?;
        state = prof.saturate_state(initial, &c);
    }
    let (mut done, mut rem) = (Nat::ZERO, steps.clone());
    let (mut cache, mut barriers, ub) = (FxHashMap::default(), 0usize, BitBudget::unbounded());
    let found = |s: Vec<Nat>, d: Nat| mk_eval(s, d.clone(), StopResult::Found(d), true);
    while !rem.is_zero() {
        let p_cur = prof.potential(&state);
        if p_cur.is_zero() {
            let live = live_ops_from_state(ops, &state);
            if live.is_empty() {
                let nev = StopResult::Never;
                return Ok(Some(mk_eval(state, done.add_ref(&rem), nev, false)));
            }
            if !live.iter().any(CompactOp::is_delta) {
                if !sat {
                    let mut t =
                        crate::l0::resources::eval_pure_d0(&live, w, &state, &rem, sv_opt, bgt)?;
                    t.steps = done.add_ref(&t.steps);
                    t.first_zero = match t.first_zero {
                        StopResult::Found(x) => StopResult::Found(done.add_ref(&x)),
                        StopResult::UpTo(x) => StopResult::UpTo(done.add_ref(&x)),
                        StopResult::Never => StopResult::Never,
                    };
                    return Ok(Some(t));
                }
                let sv = sv_opt.unwrap();
                let (ns, sd, raw) = if !live.iter().any(|op| op.nguard > 0) {
                    let r = support_fz(&NatMatrix::from_d0_ops(&live, w), &state, sv);
                    (state.clone(), rem.clone(), r)
                } else {
                    brent_clamped_fz(&live, &state, sv, &off_cone, Some(&rem), usize::MAX)
                };
                let (fz, add_t) = match &raw {
                    StopResult::Found(t) if t <= &rem => (StopResult::Found(done.add_ref(t)), &sd),
                    StopResult::Never => (StopResult::Never, &rem),
                    _ => (StopResult::UpTo(done.add_ref(&rem)), &rem),
                };
                return Ok(Some(mk_eval(
                    ns,
                    done.add_ref(add_t),
                    fz.clone(),
                    matches!(fz, StopResult::Found(_)),
                )));
            }
        }
        let cap = p_cur.add_u64(1);
        if sat {
            state = prof.saturate_state(&state, &cap);
        }
        let mut path = Vec::new();
        let mut seen = FxHashMap::default();
        let (mut cur, mut cyc_start) = (MaskKey::from_state(&state), None);
        while path.len() < 256 {
            if let Some(&idx) = seen.get(&cur) {
                cyc_start = Some(idx);
                break;
            }
            let e = cache.entry(cur.clone());
            let Some((nm, mat, debits)) =
                e.or_insert_with(|| build_edge_facts(ops, &prof, &res_idx, &cur))
            else {
                break;
            };
            seen.insert(cur, path.len());
            path.push((mat.clone(), debits.clone()));
            cur = nm.clone();
        }
        let cyc_u64 = path.len() as u64;
        let full = if cyc_start == Some(0) {
            rem.div_rem_u64(cyc_u64).0
        } else {
            Nat::ZERO
        };
        if !full.is_zero() {
            let cb = if sat { &ub } else { bgt };
            let (mut mc, mut dc) = path[0].clone();
            for (mi, di) in &path[1..] {
                add_deb_mul(&mut dc, di, &mc, None, cb)?;
                mc = mi.mul_mat(&mc, cb)?;
            }
            let avail: Vec<Nat> = prof
                .res_vars
                .iter()
                .map(|&rv| {
                    let g = sat
                        || sv_opt == Some(rv)
                        || ops.iter().any(|o| o.guard_slice().contains(&(rv as u32)));
                    state[rv].sub_u64_checked(u64::from(g)).unwrap_or(Nat::ZERO)
                })
                .collect();
            let sv_hit = sv_opt
                .filter(|&sv| sat || !prof.res_vars.contains(&sv))
                .and_then(|sv| match support_fz(&mc, &state, sv) {
                    StopResult::Found(t) if t <= full => Some(t),
                    _ => None,
                });
            let (mut uo, mut ready, mut pow_kj) = (state.clone(), None, None);
            if !sat {
                prof.res_vars.iter().for_each(|&rv| uo[rv] = Nat::ZERO);
                let sc = try_shortcut_reservoir_step(
                    &mc,
                    &dc,
                    &uo,
                    &avail,
                    &avail,
                    &full,
                    sv_hit.as_ref(),
                    bgt,
                )?;
                match sc {
                    Some(Rso::Stopped {
                        next_u,
                        next_debits,
                        steps,
                    }) => {
                        if path.len() == 1 {
                            ready = Some((steps, next_u, next_debits, true));
                        } else {
                            pow_kj = Some(steps.sub_u64_checked(1).unwrap());
                        }
                    }
                    Some(Rso::Jumped {
                        next_u,
                        debits,
                        steps,
                    }) => {
                        ready = Some((steps, next_u, debits, false));
                    }
                    None => {}
                }
            }
            if ready.is_none() && pow_kj.is_none() {
                let sat_s = if sat {
                    state.clone()
                } else {
                    prof.saturate_state(&state, &cap)
                };
                let lim = sv_hit
                    .as_ref()
                    .map_or_else(|| full.clone(), |t| t.min_ref(&full).clone());
                let (k_safe, ss, sd) = sat_cross(&mc, &dc, &sat_s, &avail, &lim, &cap);
                let hit_sv = sv_hit.as_ref().is_some_and(|t| &k_safe >= t);
                if sat && hit_sv {
                    let st = sv_hit.unwrap().mul_ref(&Nat::from_u64(cyc_u64));
                    return Ok(Some(found(state, done.add_ref(&st))));
                }
                let kj = if hit_sv && path.len() > 1 {
                    sv_hit.unwrap().sub_u64_checked(1).unwrap()
                } else {
                    k_safe
                };
                if sat && !(hit_sv && path.len() > 1) && !kj.is_zero() {
                    ready = Some((kj, ss, sd, false));
                } else {
                    pow_kj = Some(kj);
                }
            }
            if let Some(kj) = pow_kj.filter(|k| !k.is_zero()) {
                let (src, c_opt, pb) = if sat {
                    (&state[..], Some(&cap), &ub)
                } else {
                    (&uo[..], None, bgt)
                };
                let (nu, ds) = pow_reservoir_step(mc, dc, src, &kj, c_opt, pb)?;
                ready = Some((kj, nu, ds, false));
            }
            if let Some((kj, mut nu, debs, stopped)) = ready.filter(|x| !x.0.is_zero()) {
                for (r, &rv) in prof.res_vars.iter().enumerate() {
                    nu[rv] = state[rv].sub_checked(&debs[r]).unwrap_or(Nat::ZERO);
                }
                if !sat {
                    check_state_budget(&nu, bgt)?;
                }
                state = nu;
                let sd = kj.mul_ref(&Nat::from_u64(cyc_u64));
                (done, rem) = (done.add_ref(&sd), rem.sub_checked(&sd).unwrap());
                if stopped || sv_opt.is_some_and(|sv| state[sv].is_zero()) {
                    return Ok(Some(found(state, done)));
                }
            }
        }
        if path.is_empty() {
            barriers += 1;
            if barriers > 64 + 4 * w {
                return Ok(None);
            }
        }
        let burst = cyc_start.filter(|&cs| cs > 0).unwrap_or(path.len().max(1));
        for _ in 0..burst.min(rem.to_usize().unwrap_or(usize::MAX)) {
            step_ops_nat(ops, &mut state);
            if sat {
                state = prof.saturate_state(&state, &prof.potential(&state).add_u64(1));
            } else {
                check_state_budget(&state, bgt)?;
            }
            (done, rem) = (done.add_u64(1), rem.sub_u64_checked(1).unwrap());
            if sv_opt.is_some_and(|sv| state[sv].is_zero()) {
                return Ok(Some(found(state, done)));
            }
        }
    }
    let up =
        sat || sv_opt.is_some_and(|sv| !try_prove_never_after_horizon(ops, w, &state, sv, bgt));
    let fz = if up {
        StopResult::UpTo(done.clone())
    } else {
        StopResult::Never
    };
    Ok(Some(mk_eval(state, done, fz, false)))
}

/// Pure `P`-saturated `STOP` (`first_zero`) query using backward obligation weights `W`.
pub fn first_zero_saturated(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    sv: usize,
    bgt: &BitBudget,
) -> Result<Option<StopResult>, EvalError> {
    if initial[sv].is_zero() {
        return Ok(Some(StopResult::Found(Nat::ZERO)));
    }
    if steps.is_zero() {
        return Ok(Some(StopResult::UpTo(Nat::ZERO)));
    }
    let r = run_produced_reservoir(ops, width, initial, steps, Some(sv), true, bgt)?;
    Ok(r.map(|x| x.first_zero))
}

/// Produced-reservoir finite-supply recharge compression for `ResourceLoop` / `FiniteSupply`.
pub fn try_eval_produced_reservoir(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    sv_opt: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    run_produced_reservoir(ops, width, initial, steps, sv_opt, false, bgt)
}
