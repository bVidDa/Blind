use core::mem::size_of;
use std::sync::{Arc, Mutex};

use blind_bigint::{BitBudget, Nat};
use blind_ir::decompose::{
    post_pass1_mz_inv, resolve_unguarded_linear_pass, strip_readonly_guards,
};
use blind_ir::{
    classify_l0_topology, find_synchronized_pair, prune_dead_at_cut, region_from_flat_ops,
    CompactOp, IrHash, L0Topology,
};
use smallvec::SmallVec;

use crate::d0::{MaskKey, NatMatrix};
use crate::l0::cone_unroll::{compile_cone_branch_plan, ConeBranchPlan};
use crate::l0::grading::GradingPlan;
use crate::l0::periodic_block::PeriodicBlockPlan;
use crate::literal::{check_state_budget, try_step_ops_u64};
use crate::types::{EvalError, EvalResult, StopResult};

/// Precompiled Wave 18 `GeneralL0` plans cached once inside [`L0Plan`].
#[derive(Clone, Debug)]
pub struct Wave18Plan {
    pub periodic: PeriodicBlockPlan,
    pub grading: Option<GradingPlan>,
}

/// Extensible hook for additional static L0 plans (Wave 18 grading / quotient / periodic blocks).
#[derive(Clone, Debug, Default)]
pub enum L0PlanExt {
    #[default]
    None,
    Wave18(Box<Wave18Plan>),
}

/// Precompiled dormant-delta D0 trigger cone (lazily compiled on first dormant pass).
#[derive(Clone, Debug)]
pub struct DormantPlan {
    pub delta_cone: Box<[CompactOp]>,
    pub triggers: Option<SmallVec<[u64; 8]>>,
}

/// Precompiled pass-1 must-zero simplification plan for passes `k >= 2`.
#[derive(Clone, Debug)]
pub enum PostPass1 {
    LinearAfterOne(Box<NatMatrix>),
    ReducedOps(Box<[CompactOp]>),
}

/// Precompiled static structural plan for an L0 component with delta ops.
#[derive(Clone, Debug)]
pub struct DeltaPlan {
    pub topology: L0Topology,
    pub post_pass1: Option<PostPass1>,
    pub dormant: Option<Box<DormantPlan>>,
    pub cone_plan: Option<Option<Arc<Mutex<ConeBranchPlan>>>>,
    pub pair_capable: bool,
    pub returns_capable: bool,
    pub ext: L0PlanExt,
}

/// Top-level compiled execution kind for a flat L0 region.
#[derive(Clone, Debug)]
pub enum L0PlanKind {
    Empty,
    PureD0(IrHash),
    GuardedD0(IrHash),
    LinearPass(Box<NatMatrix>),
    Delta(Box<DeltaPlan>),
}

/// First-class input-independent compiled execution plan for a flat L0 component.
#[derive(Clone, Debug)]
pub struct L0Plan {
    pub width: usize,
    pub pruned_ops: Box<[CompactOp]>,
    /// Populated only when guard stripping / pruning changed `raw_ops`.
    pub raw_ops_override: Option<Box<[CompactOp]>>,
    pub stripped_guard_mask: u64,
    pub stripped_guards: Box<[u16]>,
    pub op_masks: Box<[(u64, u64)]>,
    pub kind: L0PlanKind,
}

impl L0Plan {
    /// Compile all input-independent L0 structural facts once for reuse across warm evaluations.
    /// `pruned_ops` and `kind` assume `all_ops_reachable(state)` holds (every stripped read-only
    /// guard across all strip+prune iterations is `> 0`, and every surviving op is reachable).
    #[must_use]
    pub fn compile(ops: &[CompactOp], width: usize) -> Self {
        let raw_ops = prune_dead_at_cut(ops, width);
        let mut cur = raw_ops.clone();
        let mut stripped_guard_mask = 0u64;
        let mut stripped_guards: SmallVec<[u16; 8]> = SmallVec::new();
        loop {
            let (stripped, chg) = strip_readonly_guards(&cur, width);
            if !chg {
                break;
            }
            for (before, after) in cur.iter().zip(&stripped) {
                if before.nguard != after.nguard {
                    for &g in before.guard_slice() {
                        if !after.guard_slice().contains(&g) {
                            if width <= 64 {
                                stripped_guard_mask |= 1u64 << g;
                            }
                            let gu16 = g as u16;
                            if !stripped_guards.contains(&gu16) {
                                stripped_guards.push(gu16);
                            }
                        }
                    }
                }
            }
            cur = prune_dead_at_cut(&stripped, width);
        }
        let op_masks: Box<[(u64, u64)]> = if width <= 64 {
            cur.iter()
                .map(|op| {
                    let req = op
                        .src_slice()
                        .iter()
                        .chain(op.guard_slice())
                        .fold(0u64, |m, &v| m | (1u64 << v));
                    let tgt = op.target_slice().iter().fold(0u64, |m, &v| m | (1u64 << v));
                    (req, tgt)
                })
                .collect::<Vec<_>>()
                .into_boxed_slice()
        } else {
            Box::default()
        };
        let deltas = cur.iter().filter(|op| op.is_delta()).count();
        let kind = if cur.is_empty() {
            L0PlanKind::Empty
        } else if deltas == 0 {
            let h = region_from_flat_ops(cur.clone(), width).ir_hash;
            if cur.iter().any(|op| op.nguard > 0) {
                L0PlanKind::GuardedD0(h)
            } else {
                L0PlanKind::PureD0(h)
            }
        } else if let Some(rows) = resolve_unguarded_linear_pass(&cur, width, &vec![false; width]) {
            L0PlanKind::LinearPass(Box::new(nat_matrix_from_rows(rows, width)))
        } else {
            let (mz_inv, tail_ops) = post_pass1_mz_inv(&cur, width);
            let post_pass1 = if tail_ops.len() < cur.len() {
                Some(PostPass1::ReducedOps(tail_ops.into_boxed_slice()))
            } else {
                resolve_unguarded_linear_pass(&tail_ops, width, &mz_inv).map(|rows| {
                    PostPass1::LinearAfterOne(Box::new(nat_matrix_from_rows(rows, width)))
                })
            };
            let topology = classify_l0_topology(&cur, width);
            let (pair_capable, returns_capable) = if matches!(topology, L0Topology::GeneralL0) {
                (
                    find_synchronized_pair(&cur, width).is_some(),
                    is_returns_eligible(&cur, width),
                )
            } else {
                (false, false)
            };
            L0PlanKind::Delta(Box::new(DeltaPlan {
                topology,
                post_pass1,
                dormant: None,
                cone_plan: None,
                pair_capable,
                returns_capable,
                ext: L0PlanExt::None,
            }))
        };
        let raw_ops_override = (cur != raw_ops).then(|| raw_ops.into_boxed_slice());
        Self {
            width,
            pruned_ops: cur.into_boxed_slice(),
            raw_ops_override,
            stripped_guard_mask,
            stripped_guards: stripped_guards.into_vec().into_boxed_slice(),
            op_masks,
            kind,
        }
    }

    #[inline]
    #[must_use]
    pub fn raw_ops(&self) -> &[CompactOp] {
        self.raw_ops_override.as_deref().unwrap_or(&self.pruned_ops)
    }

    #[inline]
    #[must_use]
    pub fn pruned_ops(&self) -> &[CompactOp] {
        &self.pruned_ops
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let op_sz = size_of::<CompactOp>();
        let kind_bytes = match &self.kind {
            L0PlanKind::Empty | L0PlanKind::PureD0(_) | L0PlanKind::GuardedD0(_) => 0,
            L0PlanKind::LinearPass(m) => size_of::<NatMatrix>() + m.approx_bytes(),
            L0PlanKind::Delta(dp) => {
                let topo_b = match &dp.topology {
                    L0Topology::FiniteSupply { finite_vars } => finite_vars.capacity() * 4,
                    L0Topology::ResourceLoop { finite_sources, .. } => {
                        finite_sources.capacity() * 4
                    }
                    _ => 0,
                };
                let pp1_b = match &dp.post_pass1 {
                    Some(PostPass1::LinearAfterOne(m)) => size_of::<NatMatrix>() + m.approx_bytes(),
                    Some(PostPass1::ReducedOps(ops)) => ops.len() * op_sz,
                    None => 0,
                };
                let dorm_b = dp
                    .dormant
                    .as_deref()
                    .map_or(0, |d| size_of::<DormantPlan>() + d.delta_cone.len() * op_sz);
                let cone_b = if let Some(Some(m)) = &dp.cone_plan {
                    let b = size_of::<ConeBranchPlan>();
                    m.lock().map_or(b, |c| {
                        b + c.leaves.len() * 128 + c.sink_vars.capacity() * size_of::<usize>()
                    })
                } else {
                    0
                };
                let ext_b = match &dp.ext {
                    L0PlanExt::None => 0,
                    L0PlanExt::Wave18(w18) => {
                        let q = &w18.periodic.quotient;
                        let dc: usize = q
                            .disjoint_components
                            .iter()
                            .map(|c| c.ops.capacity() * op_sz + 64)
                            .sum();
                        let g = w18.grading.as_ref();
                        let gb = g.map_or(0, |gr| gr.layers.len() * 128 + 64);
                        size_of::<Wave18Plan>() + q.core_ops.capacity() * op_sz + dc + gb
                    }
                };
                size_of::<DeltaPlan>() + topo_b + pp1_b + dorm_b + cone_b + ext_b
            }
        };
        let raw_b = self
            .raw_ops_override
            .as_ref()
            .map_or(0, |r| r.len() * op_sz);
        size_of::<Self>()
            + self.pruned_ops.len() * op_sz
            + raw_b
            + self.stripped_guards.len() * 2
            + self.op_masks.len() * 16
            + kind_bytes
    }

    /// Fast `u64` bitmask reachability check for `width <= 64`.
    #[inline]
    #[must_use]
    pub(crate) fn all_ops_reachable_mask(&self, mut reach: u64) -> bool {
        if (reach & self.stripped_guard_mask) != self.stripped_guard_mask {
            return false;
        }
        #[inline]
        fn sweep<'a>(reach: &mut u64, edges: impl Iterator<Item = &'a (u64, u64)>) -> Option<bool> {
            let prev = *reach;
            let mut blocked = 0;
            for &(req, tgt) in edges {
                let missing = req & !*reach;
                blocked |= missing;
                if missing == 0 {
                    *reach |= tgt;
                }
            }
            (blocked == 0 || *reach == prev).then_some(blocked == 0)
        }
        loop {
            if let Some(done) = sweep(&mut reach, self.op_masks.iter()) {
                return done;
            }
            if let Some(done) = sweep(&mut reach, self.op_masks.iter().rev()) {
                return done;
            }
        }
    }

    /// Fast register-only soundness & reachability check: returns `true` iff every stripped
    /// read-only guard across all strip+prune iterations is strictly positive in `state`, AND
    /// every op in `pruned_ops` is monotone-reachable from `state`.
    #[inline]
    #[must_use]
    pub fn all_ops_reachable(&self, state: &[Nat]) -> bool {
        if self.width <= 64 {
            let reach = state
                .iter()
                .enumerate()
                .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i));
            return self.all_ops_reachable_mask(reach);
        }
        if self
            .stripped_guards
            .iter()
            .any(|&g| state[g as usize].is_zero())
        {
            return false;
        }
        let mut reach: SmallVec<[bool; 128]> = state.iter().map(|v| !v.is_zero()).collect();
        let ok = |op: &CompactOp, r: &[bool]| {
            op.guard_slice().iter().all(|&g| r[g as usize])
                && op.src_slice().iter().all(|&s| r[s as usize])
        };
        while {
            let mut chg = false;
            for op in &self.pruned_ops {
                if ok(op, &reach) {
                    for &t in op.target_slice() {
                        chg |= !core::mem::replace(&mut reach[t as usize], true);
                    }
                }
            }
            chg
        } {}
        self.pruned_ops.iter().all(|op| ok(op, &reach))
    }

    /// Exact intra-pass check: returns `true` iff at least one delta op fires in the next pass.
    #[inline]
    #[must_use]
    pub fn any_delta_can_fire(&self, mask: &MaskKey) -> bool {
        any_delta_can_fire_ops(&self.pruned_ops, self.width, mask)
    }

    /// Lazily compile and cache [`DormantPlan`] on first dormant-delta phase.
    pub fn ensure_dormant_plan(&mut self) -> Option<&DormantPlan> {
        let L0PlanKind::Delta(ref mut dp) = self.kind else {
            return None;
        };
        let d = dp.dormant.get_or_insert_with(|| {
            let delta_cone = build_delta_cone(&self.pruned_ops, self.width);
            let triggers = extract_triggers(&delta_cone, self.width);
            Box::new(DormantPlan {
                delta_cone: delta_cone.into_boxed_slice(),
                triggers,
            })
        });
        Some(d)
    }

    /// Lazily compile and cache [`ConeBranchPlan`] (positive and negative) at most once.
    pub fn ensure_cone_plan(&mut self) -> Option<&Arc<Mutex<ConeBranchPlan>>> {
        let L0PlanKind::Delta(ref mut dp) = self.kind else {
            return None;
        };
        dp.cone_plan
            .get_or_insert_with(|| {
                compile_cone_branch_plan(&self.pruned_ops, self.width)
                    .map(|p| Arc::new(Mutex::new(p)))
            })
            .as_ref()
    }

    /// Lazily compile and cache [`L0PlanExt::Wave18`] (`PeriodicBlockPlan` + `GradingPlan`)
    /// at most once inside this `L0Plan`.
    pub fn ensure_wave18_plan(&mut self) -> Option<&Wave18Plan> {
        let L0PlanKind::Delta(ref mut dp) = self.kind else {
            return None;
        };
        if matches!(dp.ext, L0PlanExt::None) {
            let periodic = crate::l0::periodic_block::compile_periodic_block_plan(
                &self.pruned_ops,
                self.width,
            );
            let grading = crate::l0::grading::compile_grading_plan(&self.pruned_ops, self.width);
            dp.ext = L0PlanExt::Wave18(Box::new(Wave18Plan { periodic, grading }));
        }
        match &dp.ext {
            L0PlanExt::Wave18(w) => Some(w),
            L0PlanExt::None => None,
        }
    }
}

#[inline]
pub(crate) fn any_delta_can_fire_mask(ops: &[CompactOp], mut pos: u64) -> bool {
    for op in ops {
        if !op.guard_slice().iter().all(|&g| ((pos >> g) & 1) != 0) {
            continue;
        }
        if op.is_delta() {
            if ((pos >> op.sources[0]) & 1) != 0 && ((pos >> op.sources[1]) & 1) != 0 {
                return true;
            }
        } else if ((pos >> op.sources[0]) & 1) != 0 {
            pos &= !(1u64 << op.sources[0]);
            op.target_slice().iter().for_each(|&t| pos |= 1u64 << t);
        }
    }
    false
}

pub(crate) fn any_delta_can_fire_ops(ops: &[CompactOp], width: usize, entry: &MaskKey) -> bool {
    if width <= 64 {
        return any_delta_can_fire_mask(ops, entry.words[0]);
    }
    let mut pos = entry.clone();
    for op in ops {
        if !op.guard_slice().iter().all(|&g| pos.test(g as usize)) {
            continue;
        }
        if op.is_delta() {
            if pos.test(op.sources[0] as usize) && pos.test(op.sources[1] as usize) {
                return true;
            }
        } else if pos.test(op.sources[0] as usize) {
            let s = op.sources[0] as usize;
            pos.words[s / 64] &= !(1u64 << (s % 64));
            op.target_slice().iter().for_each(|&t| pos.set(t as usize));
        }
    }
    false
}

pub(crate) fn nat_matrix_from_rows(rows: Vec<Vec<u64>>, width: usize) -> NatMatrix {
    let mut data = Vec::with_capacity(width * width);
    for r in rows {
        data.extend(r.into_iter().map(Nat::from_u64));
    }
    NatMatrix::from_dense(width, width, data)
}

pub(crate) fn build_delta_cone(ops: &[CompactOp], width: usize) -> Vec<CompactOp> {
    let mut needed: SmallVec<[bool; 64]> = smallvec::smallvec![false; width];
    // A delta guarantees a nonempty cone. Tiny plans never need four slots.
    let mut cone = Vec::with_capacity(ops.len().min(4));
    for &op in ops.iter().rev() {
        let tgt_need = op.target_slice().iter().any(|&t| needed[t as usize]);
        if op.is_delta() || tgt_need || op.src_slice().iter().any(|&s| needed[s as usize]) {
            if op.is_delta() || tgt_need {
                op.src_slice()
                    .iter()
                    .for_each(|&s| needed[s as usize] = true);
            }
            op.guard_slice()
                .iter()
                .for_each(|&g| needed[g as usize] = true);
            cone.push(op);
        }
    }
    cone.reverse();
    cone
}

fn push_min<A: smallvec::Array<Item = u64>>(out: &mut SmallVec<A>, m: u64, cap: usize) -> bool {
    if out.iter().any(|&x| (m & x) == x) {
        return true;
    }
    out.retain(|x| (*x & m) != m);
    if out.len() >= cap {
        return false;
    }
    out.push(m);
    true
}

fn and_dnf(a: &[u64], b: &[u64], cap: usize) -> Option<SmallVec<[u64; 4]>> {
    let mut out = SmallVec::new();
    for &ca in a {
        for &cb in b {
            if !push_min(&mut out, ca | cb, cap) {
                return None;
            }
        }
    }
    Some(out)
}

fn or_dnf<A: smallvec::Array<Item = u64>>(a: &[u64], b: &[u64], cap: usize) -> Option<SmallVec<A>> {
    let mut out = SmallVec::from_slice(a);
    for &cb in b {
        if !push_min(&mut out, cb, cap) {
            return None;
        }
    }
    Some(out)
}

pub(crate) fn extract_triggers(
    delta_cone: &[CompactOp],
    width: usize,
) -> Option<SmallVec<[u64; 8]>> {
    if width > 64 {
        return None;
    }
    if delta_cone.iter().all(CompactOp::is_delta) {
        return Some(
            delta_cone
                .iter()
                .map(|d| {
                    d.guard_slice()
                        .iter()
                        .fold((1u64 << d.sources[0]) | (1u64 << d.sources[1]), |m, &g| {
                            m | (1u64 << g)
                        })
                })
                .collect(),
        );
    }
    if delta_cone.len() > 16 {
        return None;
    }
    let mut dnf: Vec<Option<SmallVec<[u64; 4]>>> = (0..width)
        .map(|v| Some(smallvec::smallvec![1u64 << v]))
        .collect();
    let mut triggers: SmallVec<[u64; 8]> = SmallVec::new();
    for op in delta_cone {
        let mut g_dnf: SmallVec<[u64; 4]> = smallvec::smallvec![0u64];
        for &g in op.guard_slice() {
            g_dnf = and_dnf(&g_dnf, dnf[g as usize].as_deref()?, 4)?;
        }
        if op.is_delta() {
            let d0 = and_dnf(&g_dnf, dnf[op.sources[0] as usize].as_deref()?, 4)?;
            let fire = and_dnf(&d0, dnf[op.sources[1] as usize].as_deref()?, 4)?;
            triggers = or_dnf(&triggers, &fire, 4)?;
        } else {
            let s = op.sources[0] as usize;
            let fire = and_dnf(&g_dnf, dnf[s].as_deref()?, 4)?;
            dnf[s] = (op.nguard == 0).then(SmallVec::new);
            for &t in op.target_slice() {
                dnf[t as usize] = Some(or_dnf(dnf[t as usize].as_deref()?, &fire, 4)?);
            }
        }
    }
    Some(triggers)
}

fn is_d0_dag(ops: &[CompactOp], w: usize, sel: Option<&[bool]>) -> bool {
    let mut rank = vec![0usize; w];
    for r in 0..=w {
        let mut ch = false;
        for (pc, op) in ops.iter().enumerate() {
            if op.is_delta() || sel.is_some_and(|s| !s[pc]) {
                continue;
            }
            let need = rank[op.sources[0] as usize] + 1;
            for &t in op.target_slice() {
                if need > rank[t as usize] {
                    if r == w {
                        return false;
                    }
                    (rank[t as usize], ch) = (need, true);
                }
            }
        }
        if !ch {
            return true;
        }
    }
    false
}

fn is_returns_eligible(ops: &[CompactOp], w: usize) -> bool {
    if w == 0 || w > 64 || ops.is_empty() {
        return false;
    }
    if !ops.iter().any(|o| o.nguard > 0)
        && ops.iter().filter(|o| o.is_delta()).count() == 1
        && is_d0_dag(ops, w, None)
    {
        return true;
    }
    let (mut own, mut banks) = (vec![usize::MAX; w], Vec::new());
    for op in ops.iter().filter(|o| o.is_delta()) {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        if a == b || own[a] != usize::MAX || own[b] != usize::MAX {
            return false;
        }
        (own[a], own[b]) = (banks.len(), banks.len());
        banks.push((a, b));
    }
    if banks.is_empty()
        || ops
            .iter()
            .any(|o| !o.is_delta() && own[o.sources[0] as usize] != usize::MAX)
    {
        return false;
    }
    let (mut need, mut sel, mut ch) = (vec![false; w], vec![false; ops.len()], true);
    banks
        .iter()
        .for_each(|&(a, b)| (need[a], need[b]) = (true, true));
    while core::mem::take(&mut ch) {
        for (pc, op) in ops.iter().enumerate() {
            if op
                .src_slice()
                .iter()
                .chain(op.target_slice())
                .any(|&v| need[v as usize])
            {
                sel[pc] = true;
                for &v in op.src_slice().iter().chain(op.guard_slice()) {
                    ch |= !core::mem::replace(&mut need[v as usize], true);
                }
            }
        }
    }
    !ops.iter()
        .enumerate()
        .any(|(pc, o)| sel[pc] && o.nguard > 0)
        && is_d0_dag(ops, w, Some(&sel))
}

#[inline]
fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros()).div_ceil(2));
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

#[inline]
pub(crate) fn eval_deg2_i128(a0: i128, a1: i128, a2: i128, k: u128) -> Option<i128> {
    let ki = i128::try_from(k).ok()?;
    let (p, q) = if k.is_multiple_of(2) {
        (k / 2, k.saturating_sub(1))
    } else {
        (k, (k - 1) / 2)
    };
    let pairs = i128::try_from(p.checked_mul(q)?).ok()?;
    a0.checked_add(a1.checked_mul(ki)?)?
        .checked_add(a2.checked_mul(pairs)?)
}

pub(crate) fn deg2_nonneg_horizon(a0: i128, a1: i128, a2: i128) -> Result<Option<u128>, ()> {
    if a0 < 0 {
        return Err(());
    }
    if a2 == 0 {
        return Ok((a1 < 0).then(|| (a0 / (-a1)) as u128));
    }
    let b = a1
        .checked_mul(2)
        .and_then(|v| v.checked_sub(a2))
        .ok_or(())?;
    let c = (a0 as u128).checked_mul(2).ok_or(())?;
    let eval = |k| eval_deg2_i128(a0, a1, a2, k).ok_or(());
    if a2 < 0 {
        let (a, ba) = ((-a2) as u128, b.unsigned_abs());
        let two_a = a.checked_mul(2).ok_or(())?;
        let disc = ba
            .checked_mul(ba)
            .and_then(|bb| a.checked_mul(4)?.checked_mul(c)?.checked_add(bb))
            .ok_or(())?;
        let s = i128::try_from(isqrt_u128(disc)).map_err(|_| ())?;
        let mut k = b.checked_add(s).ok_or(())?.max(0) as u128 / two_a;
        while eval(k.checked_add(1).ok_or(())?)? >= 0 {
            k += 1;
        }
        while k > 0 && eval(k)? < 0 {
            k -= 1;
        }
        return Ok(Some(k));
    }
    if b >= 0 {
        return Ok(None);
    }
    let (a, nb) = (a2 as u128, (-b) as u128);
    let two_a = a.checked_mul(2).ok_or(())?;
    let kv = nb / two_a;
    if eval(kv)? >= 0 && eval(kv.checked_add(1).ok_or(())?)? >= 0 {
        return Ok(None);
    }
    let disc = nb
        .checked_mul(nb)
        .and_then(|bb| bb.checked_sub(a.checked_mul(4)?.checked_mul(c)?))
        .ok_or(())?;
    let mut k = nb.saturating_sub(isqrt_u128(disc)) / two_a;
    while k > 0 && eval(k)? < 0 {
        k -= 1;
    }
    while k < kv && eval(k + 1)? >= 0 {
        k += 1;
    }
    (eval(k)? >= 0 && eval(k + 1)? < 0)
        .then_some(Some(k))
        .ok_or(())
}

fn step_fast_deg2_ops(
    ops: &[CompactOp],
    cur: &mut [[i128; 3]; 32],
    ks: &mut Option<u128>,
) -> Option<()> {
    let shrink = |ks: &mut Option<u128>, h: u128| *ks = Some(ks.map_or(h, |v| v.min(h)));
    for op in ops {
        let mut gz = false;
        for &g in op.guard_slice() {
            let [g0, g1, g2] = cur[g as usize];
            if g0 < 0 || (g0 == 0 && (g1 != 0 || g2 != 0)) {
                return None;
            }
            if g0 == 0 {
                gz = true;
            } else if let Some(h) = deg2_nonneg_horizon(g0 - 1, g1, g2).ok()? {
                shrink(ks, h);
            }
        }
        if gz {
            continue;
        }
        let amt = if !op.is_delta() {
            core::mem::take(&mut cur[op.sources[0] as usize])
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let (d0, d1, d2) = (
                cur[s0][0].checked_sub(cur[s1][0])?,
                cur[s0][1].checked_sub(cur[s1][1])?,
                cur[s0][2].checked_sub(cur[s1][2])?,
            );
            let (lo, hi, a0, a1, a2) = if (d0, d1, d2) <= (0, 0, 0) {
                (
                    s0,
                    s1,
                    d0.checked_neg()?,
                    d1.checked_neg()?,
                    d2.checked_neg()?,
                )
            } else {
                (s1, s0, d0, d1, d2)
            };
            if let Some(h) = deg2_nonneg_horizon(a0, a1, a2).ok()? {
                shrink(ks, h);
            }
            let a = core::mem::take(&mut cur[lo]);
            cur[hi] = [a0, a1, a2];
            a
        };
        for &t in op.target_slice() {
            let dst = &mut cur[t as usize];
            dst[0] = dst[0].checked_add(amt[0])?;
            dst[1] = dst[1].checked_add(amt[1])?;
            dst[2] = dst[2].checked_add(amt[2])?;
        }
    }
    Some(())
}

pub(crate) fn verify_fast_deg2(
    ops: &[CompactOp],
    c: &[[i128; 3]],
    w: usize,
) -> Option<Option<u128>> {
    let mut cur = [[0i128; 3]; 32];
    cur[..w].copy_from_slice(&c[..w]);
    let mut ks: Option<u128> = None;
    step_fast_deg2_ops(ops, &mut cur, &mut ks)?;
    (0..w)
        .all(|i| {
            let [a0, a1, a2] = c[i];
            a0.checked_add(a1) == Some(cur[i][0])
                && a1.checked_add(a2) == Some(cur[i][1])
                && a2 == cur[i][2]
        })
        .then_some(ks)
}

fn verify_fast_period_p_deg1(
    ops: &[CompactOp],
    c: &[[i128; 3]],
    w: usize,
    sv: Option<usize>,
    stride: usize,
) -> Option<Option<u128>> {
    let mut cur = [[0i128; 3]; 32];
    cur[..w].copy_from_slice(&c[..w]);
    let mut ks: Option<u128> = None;
    for pass in 0..stride {
        step_fast_deg2_ops(ops, &mut cur, &mut ks)?;
        if pass + 1 < stride {
            if let Some(si) = sv {
                let [o0, o1, o2] = cur[si];
                if o0 <= 0 {
                    return None;
                }
                if let Some(h) = deg2_nonneg_horizon(o0 - 1, o1, o2).ok()? {
                    ks = Some(ks.map_or(h, |v| v.min(h)));
                }
            }
        }
    }
    (0..w)
        .all(|i| {
            let [a0, a1, _] = c[i];
            a0.checked_add(a1) == Some(cur[i][0]) && a1 == cur[i][1] && cur[i][2] == 0
        })
        .then_some(ks)
}

#[inline]
fn try_match_stride_deg1(
    ops: &[CompactOp],
    s: &[[u64; 32]],
    t0: usize,
    stride: usize,
    w: usize,
    sv: Option<usize>,
    c: &mut [[i128; 3]; 32],
) -> Option<FastProbe> {
    let (i1, i2) = (t0 + stride, t0 + 2 * stride);
    if !(0..w).all(|i| {
        let (v0, v1, v2) = (s[t0][i] as i128, s[i1][i] as i128, s[i2][i] as i128);
        c[i] = [v0, v1 - v0, 0];
        v2 - v1 == v1 - v0
    }) {
        return None;
    }
    let ks = verify_fast_period_p_deg1(ops, c, w, sv, stride)?;
    Some(FastProbe::Verified {
        m: 2,
        stride: stride as u64,
        base_steps: i2 as u64,
        ks,
    })
}

pub(crate) enum FastProbe {
    Terminated(EvalResult),
    Verified {
        m: u64,
        stride: u64,
        base_steps: u64,
        ks: Option<u128>,
    },
    None,
}

/// Probe `u64`-fitting states (`width <= 32`) for an exact stride-1 (deg 1..=2) or
/// stride-2..=4 (deg 1, with transient offset `t0 <= 4`) polynomial leap without heap allocations.
#[allow(clippy::too_many_arguments)]
pub(crate) fn probe_fast_deg12(
    ops: &[CompactOp],
    w: usize,
    state: &[Nat],
    done: &Nat,
    rem: &Nat,
    sv: Option<usize>,
    budget: &BitBudget,
    c: &mut [[i128; 3]; 32],
) -> Result<FastProbe, EvalError> {
    if w == 0
        || w > 32
        || rem.to_u64().is_some_and(|t| t < 4)
        || budget.max_value_bits.is_some_and(|b| b < 64)
    {
        return Ok(FastProbe::None);
    }
    let mut s = [[0u64; 32]; 13];
    for (i, v) in state.iter().enumerate() {
        let Some(u) = v.to_u64() else {
            return Ok(FastProbe::None);
        };
        s[0][i] = u;
    }
    let max_step = match rem.to_u64() {
        None => 12usize,
        Some(t) if t >= 14 => 12usize,
        Some(t) if t >= 10 => 9usize,
        Some(t) if t >= 7 => 6usize,
        Some(_) => 3usize,
    };
    for step_idx in 1..=max_step {
        let (prev, curr) = s.split_at_mut(step_idx);
        curr[0][..w].copy_from_slice(&prev[step_idx - 1][..w]);
        if !try_step_ops_u64(ops, &mut curr[0][..w]) {
            return Ok(FastProbe::None);
        }
        if sv.is_some_and(|i| s[step_idx][i] == 0) {
            let vals: Vec<Nat> = s[step_idx][..w].iter().map(|&u| Nat::from_u64(u)).collect();
            check_state_budget(&vals, budget)?;
            let d = done.add_u64(step_idx as u64);
            return Ok(FastProbe::Terminated(EvalResult {
                values: vals,
                steps: d.clone(),
                first_zero: StopResult::Found(d),
                terminated: true,
            }));
        }
        if s[step_idx][..w] == s[step_idx - 1][..w] {
            let vals: Vec<Nat> = s[step_idx][..w].iter().map(|&u| Nat::from_u64(u)).collect();
            check_state_budget(&vals, budget)?;
            return Ok(FastProbe::Terminated(EvalResult {
                values: vals,
                steps: done.add_ref(rem),
                first_zero: StopResult::Never,
                terminated: false,
            }));
        }
        if step_idx == 2
            && (0..w).all(|i| {
                let (v0, v1, v2) = (s[0][i] as i128, s[1][i] as i128, s[2][i] as i128);
                c[i] = [v0, v1 - v0, 0];
                v2 - v1 == v1 - v0
            })
        {
            if let Some(ks) = verify_fast_deg2(ops, c, w) {
                return Ok(FastProbe::Verified {
                    m: 2,
                    stride: 1,
                    base_steps: 2,
                    ks,
                });
            }
        }
        if step_idx == 3
            && (0..w).all(|i| {
                let (v0, v1, v2, v3) = (
                    s[0][i] as i128,
                    s[1][i] as i128,
                    s[2][i] as i128,
                    s[3][i] as i128,
                );
                c[i] = [v0, v1 - v0, v2 - 2 * v1 + v0];
                v3 - 3 * v2 + 3 * v1 - v0 == 0
            })
        {
            if let Some(ks) = verify_fast_deg2(ops, c, w) {
                return Ok(FastProbe::Verified {
                    m: 3,
                    stride: 1,
                    base_steps: 3,
                    ks,
                });
            }
        }
        // Check affine periodic strides 2..=4 as soon as `t0 + 2*stride == step_idx` is reached.
        let checks: &[(usize, usize)] = match step_idx {
            5 => &[(1, 2)],
            6 => &[(2, 2)],
            7 => &[(1, 3)],
            8 => &[(2, 3)],
            9 => &[(1, 4)],
            10 => &[(2, 4)],
            11 => &[(3, 4)],
            12 => &[(4, 4)],
            _ => &[],
        };
        for &(t0, stride) in checks {
            if let Some(fp) = try_match_stride_deg1(ops, &s, t0, stride, w, sv, c) {
                return Ok(fp);
            }
        }
    }
    Ok(FastProbe::None)
}
