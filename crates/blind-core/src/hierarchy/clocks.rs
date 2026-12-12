use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::d0::{MaskKey, NatMatrix};
use crate::hierarchy::inductive::feedback_clock::stride_never_hits;
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::{eval_call_fast, eval_region_with_pool};
use crate::literal::step_ops_nat;
pub use crate::pool::evict::ChildOrbit;
use crate::pool::evict::{
    CachedCalendar, ChildPayment, CompiledCalendar, PayItem, PayOp, PaymentShape,
};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_PAY_WIDTH: usize = 32;
const MAX_PAY_ROWS: usize = 96;
const MAX_PAY_CALLS: usize = 8;
const MAX_ROOT_PHASES: usize = 32;
const MAX_CHILD_PHASES: usize = 64;
const MAX_PAY_WORK: i32 = 8192;
const MAX_CLOCK_BITS: u64 = 256;

#[inline]
fn mask_from_nats(vals: &[Nat]) -> u64 {
    vals.iter()
        .enumerate()
        .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i))
}

fn compile_pay_ops(ops: &[CompactOp], slots: &[Option<u8>], l2p: Option<&[u32]>) -> Vec<PayOp> {
    let mv = |v: u32| l2p.map_or(v as usize, |m| m[v as usize] as usize);
    ops.iter()
        .map(|op| {
            let src = mv(op.sources[0]);
            let grd = op
                .guard_slice()
                .iter()
                .fold(0u64, |m, &g| m | (1u64 << mv(g)));
            let (mut target_mask, mut targets, mut target_slots) =
                (0u64, SmallVec::new(), SmallVec::new());
            for &t in op.target_slice() {
                let pt = mv(t);
                target_mask |= 1u64 << pt;
                targets.push(pt as u8);
                target_slots.extend(slots[pt]);
            }
            PayOp {
                src: src as u8,
                need_mask: (1u64 << src) | grd,
                target_mask,
                targets,
                src_slot: slots[src],
                target_slots,
            }
        })
        .collect()
}

fn build_payment_shape(region: &RegionIr) -> Option<PaymentShape> {
    if region.has_deltas || !region.has_calls || region.width == 0 || region.width > MAX_PAY_WIDTH {
        return None;
    }
    let (mut rows, mut calls, mut cm) = (0usize, 0usize, 0u64);
    let mut lowered_bodies: Vec<Option<Vec<CompactOp>>> = Vec::with_capacity(region.items.len());
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                rows += ops.len();
                lowered_bodies.push(None);
            }
            RegionItem::CallNode { timer, child, .. } => {
                calls += 1;
                cm |= 1u64 << *timer;
                let ops = try_macro_lower_child_flat_direct(child)
                    .filter(|o| !o.iter().any(CompactOp::is_delta))?;
                rows += ops.len();
                lowered_bodies.push(Some(ops));
            }
        }
        (rows <= MAX_PAY_ROWS && calls <= MAX_PAY_CALLS).then_some(())?;
    }
    loop {
        let prev = cm;
        for (idx, item) in region.items.iter().enumerate() {
            let (ops, l2p) = match item {
                RegionItem::FlatBlock(o) => (&o[..], None),
                RegionItem::CallNode {
                    local_to_parent: l, ..
                } => (lowered_bodies[idx].as_deref().unwrap(), Some(&l[..])),
            };
            let mv = |v: u32| l2p.map_or(v as usize, |m| m[v as usize] as usize);
            for op in ops {
                if op.target_slice().iter().any(|&t| (cm >> mv(t)) & 1 != 0) {
                    cm |= 1u64 << mv(op.sources[0]);
                }
            }
        }
        if cm == prev {
            break;
        }
    }
    let (mut control, mut slots) = (Vec::new(), vec![None; region.width]);
    for (v, slot) in slots
        .iter_mut()
        .enumerate()
        .filter(|(v, _)| (cm >> *v) & 1 != 0)
    {
        *slot = Some(control.len() as u8);
        control.push(v);
    }
    let items = region
        .items
        .iter()
        .enumerate()
        .map(|(idx, it)| match it {
            RegionItem::FlatBlock(ops) => PayItem::Flat(compile_pay_ops(ops, &slots, None)),
            RegionItem::CallNode {
                timer: t,
                guard: g,
                counter: c,
                local_to_parent: l,
                ..
            } => PayItem::Call {
                timer: *t as u8,
                timer_slot: slots[*t as usize].unwrap(),
                guard_bit: g.map_or(0, |x| 1u64 << x),
                counter: c.map(|x| x as u8),
                counter_slot: c.and_then(|x| slots[x as usize]),
                body: compile_pay_ops(lowered_bodies[idx].as_deref().unwrap(), &slots, Some(l)),
            },
        })
        .collect();
    Some(PaymentShape {
        width: region.width,
        control,
        items,
    })
}

#[inline]
fn run_pay_ops(ops: &[PayOp], mut mask: u64, ctrl: &mut [Nat], work: &mut i32) -> Option<u64> {
    *work -= ops.len() as i32;
    (*work >= 0).then_some(())?;
    for op in ops {
        if (mask & op.need_mask) != op.need_mask {
            continue;
        }
        mask = (mask & !(1u64 << op.src)) | op.target_mask;
        if let Some(sl) = op.src_slot {
            let amt = core::mem::take(&mut ctrl[sl as usize]);
            if !amt.is_zero() {
                for &ts in &op.target_slots {
                    ctrl[ts as usize].add_assign_owned(&amt);
                    (ctrl[ts as usize].bit_len() <= MAX_CLOCK_BITS).then_some(())?;
                }
            }
        }
    }
    Some(mask)
}

fn simulate_pay_child(
    body: &[PayOp],
    guard_bit: u64,
    mut mask: u64,
    ctrl: &mut SmallVec<[Nat; 4]>,
    avail: &Nat,
    work: &mut i32,
) -> Option<(u64, ChildPayment)> {
    let cap = avail.to_u64().map_or(MAX_CHILD_PHASES + 1, |a| {
        (a as usize).min(MAX_CHILD_PHASES + 1)
    });
    let mut seen: FxHashMap<(u64, SmallVec<[Nat; 4]>), usize> = FxHashMap::default();
    let mut states: Vec<(u64, SmallVec<[Nat; 4]>)> = Vec::new();
    let mk = |sts: Vec<(u64, SmallVec<[Nat; 4]>)>, r, paid, residual| ChildPayment {
        masks: sts.into_iter().map(|(m, _)| m).collect(),
        repeat: r,
        paid,
        residual,
    };
    for paid in 0..cap {
        let key = (mask, ctrl.clone());
        if let Some(&rep) = seen.get(&key) {
            let cyc = (paid - rep) as u64;
            let off = avail
                .sub_u64_checked(rep as u64)
                .unwrap()
                .div_rem_u64(cyc)
                .1;
            let (end_mask, end_ctrl) = &states[rep + off as usize];
            *ctrl = end_ctrl.clone();
            return Some((*end_mask, mk(states, rep, avail.clone(), Nat::ZERO)));
        }
        if paid == MAX_CHILD_PHASES {
            return None;
        }
        seen.insert(key.clone(), paid);
        states.push(key);
        mask = run_pay_ops(body, mask, ctrl, work)?;
        if guard_bit != 0 && (mask & guard_bit) == 0 {
            let done_n = Nat::from_u64((paid + 1) as u64);
            let rem = avail.sub_checked(&done_n).unwrap();
            return Some((mask, mk(states, paid + 1, done_n, rem)));
        }
    }
    Some((mask, mk(states, cap, avail.clone(), Nat::ZERO)))
}

fn schedule_calendar(
    shape: &PaymentShape,
    init_mask: u64,
    exact_control: SmallVec<[Nat; 4]>,
    stop_bit: u64,
) -> Option<CachedCalendar> {
    if exact_control.iter().any(|v| v.bit_len() > MAX_CLOCK_BITS) {
        return None;
    }
    let (mut seen, mut masks, mut phases, mut work) =
        (FxHashMap::default(), Vec::new(), Vec::new(), MAX_PAY_WORK);
    let (mut mask, mut ctrl) = (init_mask, exact_control.clone());
    let mk = |masks, phases: Vec<Vec<Option<ChildPayment>>>, repeat| CachedCalendar {
        mask: init_mask,
        exact_control: exact_control.clone(),
        masks,
        phases,
        repeat,
        compiled: None,
    };
    for elapsed in 0..=MAX_ROOT_PHASES {
        if stop_bit != 0 && (mask & stop_bit) == 0 {
            masks.push(mask);
            let rep = phases.len();
            return Some(mk(masks, phases, rep));
        }
        let state = (mask, ctrl.clone());
        if let Some(&rep) = seen.get(&state) {
            return Some(mk(masks, phases, rep));
        }
        if elapsed == MAX_ROOT_PHASES {
            break;
        }
        seen.insert(state, elapsed);
        masks.push(mask);
        let mut cuts = Vec::new();
        for item in &shape.items {
            match item {
                PayItem::Flat(ops) => mask = run_pay_ops(ops, mask, &mut ctrl, &mut work)?,
                PayItem::Call {
                    timer,
                    timer_slot,
                    guard_bit,
                    counter,
                    counter_slot,
                    body,
                } => {
                    let avail = ctrl[*timer_slot as usize].clone();
                    let mut pay_out = None;
                    if !avail.is_zero() && (*guard_bit == 0 || (mask & *guard_bit) != 0) {
                        let (nm, pay) = simulate_pay_child(
                            body, *guard_bit, mask, &mut ctrl, &avail, &mut work,
                        )?;
                        mask = if pay.residual.is_zero() {
                            nm & !(1u64 << *timer)
                        } else {
                            nm
                        };
                        ctrl[*timer_slot as usize] = pay.residual.clone();
                        if let Some(c) = *counter {
                            mask |= 1u64 << c;
                            if let Some(cs) = *counter_slot {
                                ctrl[cs as usize].add_assign_owned(&pay.paid);
                                if ctrl[cs as usize].bit_len() > MAX_CLOCK_BITS {
                                    return None;
                                }
                            }
                        }
                        pay_out = Some(pay);
                    }
                    cuts.push(pay_out);
                }
            }
        }
        phases.push(cuts);
    }
    None
}

fn diag_mask_matrix(mask: u64, dim: usize) -> NatMatrix {
    let mut data = vec![Nat::ZERO; dim * dim];
    for i in 0..dim - 1 {
        if (mask >> i) & 1 != 0 {
            data[i * dim + i] = Nat::ONE;
        }
    }
    data[dim * dim - 1] = Nat::ONE;
    NatMatrix::from_dense(dim, dim, data)
}

fn apply_plain(ops: &[PayOp], mut mask: u64, mat: &mut NatMatrix, b: &BitBudget) -> Option<u64> {
    let dim = mat.cols;
    for op in ops {
        if (mask & op.need_mask) != op.need_mask {
            continue;
        }
        mask = (mask & !(1u64 << op.src)) | op.target_mask;
        let s = op.src as usize;
        let mut src_row = vec![Nat::ZERO; dim];
        src_row.swap_with_slice(&mut mat.data[s * dim..(s + 1) * dim]);
        if src_row.iter().all(Nat::is_zero) {
            continue;
        }
        for &t in &op.targets {
            let dst = &mut mat.data[(t as usize) * dim..(t as usize + 1) * dim];
            for (d, sv) in dst.iter_mut().zip(&src_row).filter(|(_, sv)| !sv.is_zero()) {
                d.add_assign_owned(sv);
                b.check_value_bits(d.bit_len()).ok()?;
            }
        }
    }
    *mat = NatMatrix::from_dense(dim, dim, core::mem::take(&mut mat.data));
    Some(mask)
}

fn build_phase_matrix(
    shape: &PaymentShape,
    cal: &CachedCalendar,
    p: usize,
    b: &BitBudget,
) -> Option<NatMatrix> {
    let dim = shape.width + 1;
    let (mut mask, mut mat) = (cal.masks[p], diag_mask_matrix(cal.masks[p], dim));
    let mut pay_iter = cal.phases[p].iter();
    let step_seq = |ops: &[PayOp], sms: &[u64], mut m: u64, mat: &mut NatMatrix| -> Option<u64> {
        for &sm in sms {
            m = apply_plain(ops, sm, mat, b)?;
        }
        Some(m)
    };
    for item in &shape.items {
        match item {
            PayItem::Flat(ops) => mask = apply_plain(ops, mask, &mut mat, b)?,
            PayItem::Call {
                timer,
                counter,
                body,
                ..
            } => {
                let Some(pay) = pay_iter.next().unwrap() else {
                    continue;
                };
                let rep = pay.repeat;
                mask = step_seq(body, &pay.masks[..rep], mask, &mut mat)?;
                if rep < pay.masks.len() {
                    let cyc_len = (pay.masks.len() - rep) as u64;
                    let (laps, part) = pay
                        .paid
                        .sub_u64_checked(rep as u64)
                        .unwrap()
                        .div_rem_u64(cyc_len);
                    let id_cyc = diag_mask_matrix(pay.masks[rep], dim);
                    let mut cyc_mat = id_cyc.clone();
                    mask = step_seq(body, &pay.masks[rep..], mask, &mut cyc_mat)?;
                    if !laps.is_zero() && cyc_mat != id_cyc {
                        mat = cyc_mat.pow(&laps, b).ok()?.mul_mat(&mat, b).ok()?;
                    }
                    mask = step_seq(body, &pay.masks[rep..rep + part as usize], mask, &mut mat)?;
                }
                let t = *timer as usize;
                mat.data[t * dim..(t + 1) * dim].fill(Nat::ZERO);
                mat.data[t * dim + (dim - 1)] = pay.residual.clone();
                mask = if pay.residual.is_zero() {
                    mask & !(1u64 << t)
                } else {
                    mask | (1u64 << t)
                };
                if let Some(c) = *counter {
                    let ci = c as usize;
                    mat.data[ci * dim + (dim - 1)].add_assign_owned(&pay.paid);
                    b.check_value_bits(mat.data[ci * dim + (dim - 1)].bit_len())
                        .ok()?;
                    mask |= 1u64 << ci;
                }
                mat = NatMatrix::from_dense(dim, dim, core::mem::take(&mut mat.data));
            }
        }
    }
    Some(mat)
}

fn mul_mat_seq(mats: &[NatMatrix], dim: usize, b: &BitBudget) -> Option<NatMatrix> {
    mats.iter()
        .try_fold(NatMatrix::identity(dim), |acc, m| m.mul_mat(&acc, b).ok())
}

fn mul_vec_seq(mats: &[NatMatrix], v: Vec<Nat>, b: &BitBudget) -> Result<Vec<Nat>, EvalError> {
    mats.iter().try_fold(v, |acc, m| m.mul_vec(&acc, b))
}

/// Evaluate D0/L1 hierarchical payment rings & siblings using cached `(mask, exact_control)` calendars.
pub fn try_eval_payment_calendar(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if region.has_deltas
        || !region.has_calls
        || region.width > MAX_PAY_WIDTH
        || steps.to_u64().is_some_and(|t| t < 64)
    {
        return Ok(None);
    }
    let Some(shape) =
        pool.get_or_build_payment_shape(region.ir_hash, || build_payment_shape(region))
    else {
        return Ok(None);
    };
    let init_mask = mask_from_nats(initial);
    let stop_bit = stop_variable.map_or(0u64, |sv| 1u64 << sv);
    let exact_ctrl: SmallVec<[Nat; 4]> =
        shape.control.iter().map(|&v| initial[v].clone()).collect();
    if exact_ctrl.iter().any(|v| v.bit_len() > MAX_CLOCK_BITS) {
        return Ok(None);
    }
    let mut cal = match pool.lookup_payment_calendar(region.ir_hash, init_mask, &exact_ctrl) {
        Some(hit) => hit,
        None => {
            let Some(built) = schedule_calendar(&shape, init_mask, exact_ctrl.clone(), stop_bit)
            else {
                return Ok(None);
            };
            if built.repeat < built.phases.len() {
                pool.insert_payment_calendar(region.ir_hash, built.clone(), 4);
            }
            built
        }
    };
    let fz = (stop_bit != 0)
        .then(|| cal.masks.iter().position(|&m| (m & stop_bit) == 0))
        .flatten();
    let (elapsed, first_zero, terminated) = match fz {
        Some(at) if &Nat::from_u64(at as u64) <= steps => {
            let n = Nat::from_u64(at as u64);
            (n.clone(), StopResult::Found(n), true)
        }
        _ => (steps.clone(), StopResult::Never, false),
    };
    if !terminated
        && cal.repeat == cal.phases.len()
        && elapsed > Nat::from_u64(cal.phases.len() as u64)
    {
        return Ok(None);
    }
    let budget = pool.config().bit_budget;
    if cal.compiled.is_none() {
        let dim = shape.width + 1;
        let phase_mats = (0..cal.phases.len())
            .map(|i| build_phase_matrix(&shape, &cal, i, &budget))
            .collect::<Option<Vec<_>>>();
        let Some(phase_mats) = phase_mats else {
            return Ok(None);
        };
        let (Some(prefix_mat), Some(cycle_mat)) = (
            mul_mat_seq(&phase_mats[..cal.repeat], dim, &budget),
            mul_mat_seq(&phase_mats[cal.repeat..], dim, &budget),
        ) else {
            return Ok(None);
        };
        cal.compiled = Some(CompiledCalendar {
            phase_mats,
            prefix_mat,
            cycle_mat,
        });
    }
    let comp = cal.compiled.as_ref().unwrap();
    if cal.repeat < cal.phases.len() {
        pool.store_compiled_calendar(region.ir_hash, init_mask, &exact_ctrl, comp.clone());
    }
    let mut aug = [initial, &[Nat::ONE]].concat();
    if let Some(e) = elapsed.to_u64().filter(|&e| e <= cal.repeat as u64) {
        aug = mul_vec_seq(&comp.phase_mats[..e as usize], aug, &budget)?;
    } else {
        if cal.repeat > 0 {
            aug = comp.prefix_mat.mul_vec(&aug, &budget)?;
        }
        let cyc_len = (cal.phases.len() - cal.repeat) as u64;
        let (laps, part) = elapsed
            .sub_u64_checked(cal.repeat as u64)
            .unwrap()
            .div_rem_u64(cyc_len);
        if !laps.is_zero() && !comp.cycle_mat.is_identity() {
            aug = pool.eval_matrix_power_cached(&comp.cycle_mat, &aug, &laps)?;
        }
        let tail = &comp.phase_mats[cal.repeat..cal.repeat + part as usize];
        aug = mul_vec_seq(tail, aug, &budget)?;
    }
    aug.pop();
    for v in &aug {
        budget.check_value_bits(v.bit_len())?;
    }
    Ok(Some(EvalResult {
        values: aug,
        steps: elapsed,
        first_zero,
        terminated,
    }))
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

fn verify_linear_jump(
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
    let mask = if child.width <= 64 {
        mask_from_nats(sub_in)
    } else {
        0
    };
    if child.width <= 24
        && (child.flat_ops().is_some() || try_macro_lower_child_flat_direct(child).is_some())
    {
        let orb = if !crate::hierarchy::lift::has_deltas_anywhere(child) {
            pool.get_or_build_child_orbit(child.ir_hash, mask, child_sv, 4, || {
                build_child_orbit(child, sub_in, child_sv)
            })
        } else {
            build_child_orbit(child, sub_in, child_sv)
        };
        if let Some(res) = orb.and_then(|o| clock.sample_orbit(&o, horizon)) {
            return Ok(Some(res?));
        }
    }
    let upto = || Ok(Some(StopResult::UpTo(horizon.clone())));
    let limit = clock.ticks(pool, horizon)?;
    if limit.is_zero() {
        return upto();
    }
    let absorbing = !child.ports.writes().contains(&(child_sv as u32))
        || !var_targeted_in_region(child, child_sv as u32);
    if !child.has_deltas && !child.has_guards && !child.has_calls && child.width <= 64 {
        let mut sg = pool.get_or_build_support_for_d0(child);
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
