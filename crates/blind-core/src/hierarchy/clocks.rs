use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::NatMatrix;
#[allow(unused_imports)]
pub(crate) use crate::hierarchy::clock_query::build_child_orbit;
pub use crate::hierarchy::clock_query::{resolve_autonomous_child_stop, ClockQuery};
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::region_summary::get_or_build_region_summary;
pub use crate::pool::evict::ChildOrbit;
use crate::pool::evict::{
    CachedCalendar, ChildPayment, CompiledCalendar, PayItem, PayOp, PaymentShape,
};
use crate::pool::hier_aux::DISPATCH_NO_PAYMENT;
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
    if !region.has_calls
        || region.width > MAX_PAY_WIDTH
        || steps.to_u64().is_some_and(|t| t < 64)
        || (pool.hier_dispatch_mask(region.ir_hash) & DISPATCH_NO_PAYMENT) != 0
    {
        return Ok(None);
    }
    let summary = get_or_build_region_summary(pool, region);
    if !summary.is_pure_d0_tree {
        pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_PAYMENT);
        return Ok(None);
    }
    let Some(shape) =
        pool.get_or_build_payment_shape(region.ir_hash, || build_payment_shape(region))
    else {
        pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_PAYMENT);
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
