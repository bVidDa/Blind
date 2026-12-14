use blind_bigint::Nat;
use blind_ir::{CompactOp, IrHash, RegionIr};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::d0::crt::{compute_face_watches_u64, ComponentOrbitPlan, CrtQueryResult128};
use crate::d0::mortality::prove_d0_never;
use crate::d0::{MaskKey, NatMatrix, SupportGraph, SupportHash, SupportMatrix};
use crate::hierarchy::stop::{
    compute_date_slice, first_zero_until, DateSlice, MAX_CACHED_DATE_SLICES,
};
use crate::l0::bounds::{first_zero_saturated, try_eval_core_quotient_first_zero};
use crate::l0::cvass_never::try_prove_never_cvass_mod;
use crate::l0::parametric_util::try_prove_never_parametric;
use crate::l0::past_basin::try_prove_never_backward_basin;
use crate::l0::periodic_stride::try_prove_never_periodic_stride;
use crate::l0::plan::{L0PlanKind, PostPass1};
use crate::l0::positive_regime::try_prove_never_positive_regime;
use crate::l0::tropical_octagon::try_prove_never_octagon;
use crate::literal::step_ops_nat;
use crate::pool::evict::EvictKey;
use crate::pool::Pool;
use crate::types::{EvalError, StopResult};

const MAX_GUARD_DATE_FACES: usize = 16_384;
const MAX_WIDE_GUARD_STEPS: u64 = 2048;

pub(crate) enum FastStopOutcome {
    Resolved(StopResult),
    Fallback { budget_upto: Option<Nat> },
}

#[inline]
fn clip_stop(sr: StopResult, eff_steps: &Nat) -> StopResult {
    match sr {
        StopResult::Found(t) if &t <= eff_steps => StopResult::Found(t),
        StopResult::Found(_) => StopResult::UpTo(eff_steps.clone()),
        StopResult::Never => StopResult::Never,
        StopResult::UpTo(t) => StopResult::UpTo(t.min_ref(eff_steps).clone()),
    }
}

/// Pure `SupportGraph` date-only `first_zero` for unguarded D0 without computing `M^T v`.
fn eval_pure_d0_date_only(
    pool: &mut Pool,
    ir_hash: IrHash,
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    eff_steps: &Nat,
    stop_var: usize,
) -> StopResult {
    let shash = ensure_d0_support_hash(pool, ir_hash, ops, width);
    let start_mask = MaskKey::from_state(initial);
    let stop_res = query_pool_support_first_zero(pool, shash, &start_mask, stop_var);
    clip_stop(stop_res, eff_steps)
}

fn ensure_d0_support_hash(
    pool: &mut Pool,
    ir_hash: IrHash,
    ops: &[CompactOp],
    width: usize,
) -> SupportHash {
    let persist = pool.is_canonical_ir(&ir_hash);
    let (mhash, shash) = if let Some(&pair) = pool.d0_ir_to_pair.get(&ir_hash) {
        pair
    } else {
        let mat = NatMatrix::from_d0_ops(ops, width);
        let (mh, sh, _) = pool.intern_matrix_and_support(mat);
        pool.d0_ir_to_pair.insert(ir_hash, (mh, sh));
        if persist {
            pool.dirty_d0_links.insert(ir_hash);
        }
        (mh, sh)
    };
    if !pool.support_cache.contains_key(&shash) {
        let mat = NatMatrix::from_d0_ops(ops, width);
        pool.intern_matrix_and_support(mat);
    } else {
        let now = pool.tick();
        if let Some(se) = pool.support_cache.get_mut(&shash) {
            se.last_used = now;
            pool.stats.support_hits += 1;
            pool.record_touch(now, EvictKey::Support(shash));
        }
        let _ = mhash;
    }
    shash
}

fn query_pool_support_first_zero(
    pool: &mut Pool,
    shash: SupportHash,
    start_mask: &MaskKey,
    sv: usize,
) -> StopResult {
    let sentry = pool.support_cache.get_mut(&shash).unwrap();
    let (fz_h0, fz_m0) = (sentry.value.first_zero_hits, sentry.value.first_zero_misses);
    let old_nodes_len = sentry.value.nodes.len();
    let old_fz_len = sentry.value.first_zeros.len();
    let old_bytes = sentry.bytes;
    let stop_res = sentry.value.first_zero(start_mask, sv);
    let new_bytes = sentry.value.approx_bytes();
    sentry.bytes = new_bytes;
    let d_hits = sentry.value.first_zero_hits - fz_h0;
    let d_misses = sentry.value.first_zero_misses - fz_m0;
    let dirty = new_bytes != old_bytes
        || sentry.value.nodes.len() != old_nodes_len
        || sentry.value.first_zeros.len() != old_fz_len
        || !sentry.value.dirty_first_zeros.is_empty();
    if dirty {
        pool.dirty_supports.insert(shash);
    }
    pool.first_zero_hits += d_hits;
    pool.first_zero_misses += d_misses;
    pool.tracked_bytes = pool.tracked_bytes.saturating_sub(old_bytes) + new_bytes;
    pool.enforce_budget();
    stop_res
}

/// Backward dependency cone slicing for delta-free guarded D0 ops.
fn slice_d0_backward_cone(
    ops: &[CompactOp],
    width: usize,
    stop_var: usize,
) -> Option<(Vec<CompactOp>, Vec<usize>, usize)> {
    let mut in_cone = vec![false; width];
    in_cone[stop_var] = true;
    loop {
        let mut changed = false;
        for op in ops {
            let affects = op.src_slice().iter().any(|&v| in_cone[v as usize])
                || op.target_slice().iter().any(|&v| in_cone[v as usize]);
            if affects {
                for &v in op.src_slice().iter().chain(op.guard_slice()) {
                    if !core::mem::replace(&mut in_cone[v as usize], true) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let vars: Vec<usize> = (0..width).filter(|&v| in_cone[v]).collect();
    let mut remap = vec![u32::MAX; width];
    for (li, &pv) in vars.iter().enumerate() {
        remap[pv] = li as u32;
    }
    let mut kept = Vec::new();
    for op in ops {
        let s_in = op.src_slice().iter().any(|&v| in_cone[v as usize]);
        let t_in = op.target_slice().iter().any(|&v| in_cone[v as usize]);
        if !s_in && !t_in {
            continue;
        }
        let s: SmallVec<[u32; 2]> = op.src_slice().iter().map(|&v| remap[v as usize]).collect();
        let g: SmallVec<[u32; 2]> = op
            .guard_slice()
            .iter()
            .map(|&v| remap[v as usize])
            .collect();
        let t: SmallVec<[u32; 2]> = op
            .target_slice()
            .iter()
            .filter(|&&v| in_cone[v as usize])
            .map(|&v| remap[v as usize])
            .collect();
        kept.push(CompactOp::from_slices(&s, &g, &t));
    }
    let sub_sv = remap[stop_var] as usize;
    (!kept.is_empty()).then_some((kept, vars, sub_sv))
}

fn compile_face_support_u64(ops: &[CompactOp], width: usize, fk: u64) -> SupportMatrix {
    let mut pos = fk;
    let mut cols = [0u64; 64];
    for (i, c) in cols.iter_mut().enumerate().take(width) {
        *c = 1u64 << i;
    }
    for op in ops {
        if op.guard_slice().iter().all(|&g| ((pos >> g) & 1) != 0) {
            let s = op.sources[0] as usize;
            let sp = (pos >> s) & 1;
            pos &= !(1u64 << s);
            for &t in op.target_slice() {
                pos |= sp << t;
            }
            let sbit = 1u64 << s;
            let tmask = op.target_slice().iter().fold(0u64, |m, &t| m | (1u64 << t));
            for c in cols.iter_mut().take(width) {
                if (*c & sbit) != 0 {
                    *c = (*c & !sbit) | tmask;
                }
            }
        }
    }
    SupportMatrix {
        width,
        cols_reach: cols[..width]
            .iter()
            .map(|&m| MaskKey::from_u64(m))
            .collect(),
        hash: SupportHash([0u8; 16]),
    }
}

fn step_guard_d0_mask_wide(ops: &[CompactOp], width: usize, mask: &MaskKey) -> MaskKey {
    let mut pos = vec![false; width];
    for (i, p) in pos.iter_mut().enumerate() {
        *p = mask.test(i);
    }
    for op in ops {
        if op.guard_slice().iter().all(|&g| pos[g as usize]) {
            let s = op.sources[0] as usize;
            if core::mem::replace(&mut pos[s], false) {
                for &t in op.target_slice() {
                    pos[t as usize] = true;
                }
            }
        }
    }
    let mut out = MaskKey::zeros(width);
    for (i, &p) in pos.iter().enumerate() {
        if p {
            out.set(i);
        }
    }
    out
}

/// Exact date-only `first_zero` for flat `GuardFlowD0` (`!has_deltas`), using backward cone slicing
/// and pure boolean-support CRT face jumps without ever materializing `NatMatrix` or `M^T v`.
fn eval_guard_flow_date_only(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    eff_steps: &Nat,
    stop_var: usize,
) -> Option<StopResult> {
    if initial[stop_var].is_zero() {
        return Some(StopResult::Found(Nat::ZERO));
    }
    let Some((kept, vars, sub_sv)) = slice_d0_backward_cone(ops, width, stop_var) else {
        return Some(StopResult::Never);
    };
    let cw = vars.len();
    if !kept
        .iter()
        .any(|o| o.src_slice().contains(&(sub_sv as u32)))
    {
        return Some(StopResult::Never);
    }
    if !kept.iter().any(|o| o.nguard > 0) {
        let mut sub_mask = MaskKey::zeros(cw);
        for (li, &pv) in vars.iter().enumerate() {
            if !initial[pv].is_zero() {
                sub_mask.set(li);
            }
        }
        let smat = SupportMatrix::from_nat_matrix(&NatMatrix::from_d0_ops(&kept, cw));
        let sr = SupportGraph::new(smat).first_zero_cone_crt(&sub_mask, sub_sv);
        return Some(clip_stop(sr, eff_steps));
    }
    if cw <= 64 {
        return eval_guard_flow_date_only_u64(&kept, cw, &vars, initial, eff_steps, sub_sv);
    }
    let mut cur = MaskKey::zeros(cw);
    for (li, &pv) in vars.iter().enumerate() {
        if !initial[pv].is_zero() {
            cur.set(li);
        }
    }
    let mut seen = FxHashSet::default();
    seen.insert(cur.clone());
    let cap = eff_steps
        .to_u64()
        .map_or(MAX_WIDE_GUARD_STEPS, |s| s.min(MAX_WIDE_GUARD_STEPS));
    for step in 1..=cap {
        cur = step_guard_d0_mask_wide(&kept, cw, &cur);
        if !cur.test(sub_sv) {
            return Some(StopResult::Found(Nat::from_u64(step)));
        }
        if !seen.insert(cur.clone()) {
            return Some(StopResult::Never);
        }
    }
    (eff_steps <= &Nat::from_u64(cap)).then(|| StopResult::UpTo(eff_steps.clone()))
}

fn eval_guard_flow_date_only_u64(
    kept: &[CompactOp],
    cw: usize,
    vars: &[usize],
    initial: &[Nat],
    eff_steps: &Nat,
    sub_sv: usize,
) -> Option<StopResult> {
    let mut cur = 0u64;
    for (li, &pv) in vars.iter().enumerate() {
        if !initial[pv].is_zero() {
            cur |= 1u64 << li;
        }
    }
    let mut rel_b = vec![false; cw];
    loop {
        let mut ch = false;
        for op in kept.iter().rev() {
            if op.target_slice().iter().any(|&t| rel_b[t as usize]) {
                for &s in op.src_slice() {
                    ch |= !core::mem::replace(&mut rel_b[s as usize], true);
                }
            }
            for &g in op.guard_slice() {
                ch |= !core::mem::replace(&mut rel_b[g as usize], true);
            }
        }
        if !ch {
            break;
        }
    }
    let rel_u64 = rel_b
        .iter()
        .enumerate()
        .fold(0u64, |m, (i, &r)| m | (u64::from(r) << i));
    let stop_bit = 1u64 << sub_sv;
    let mut faces: FxHashMap<u64, (SupportMatrix, u64, SmallVec<[u64; 16]>)> = FxHashMap::default();
    let mut seen: FxHashSet<u64> = FxHashSet::default();
    let (mut done, mut rem) = (Nat::ZERO, eff_steps.clone());

    for _ in 0..MAX_GUARD_DATE_FACES {
        if rem.is_zero() {
            let dummy: Vec<Nat> = (0..cw)
                .map(|i| {
                    if ((cur >> i) & 1) != 0 {
                        Nat::ONE
                    } else {
                        Nat::ZERO
                    }
                })
                .collect();
            return Some(if prove_d0_never(kept, cw, &dummy, sub_sv) {
                StopResult::Never
            } else {
                StopResult::UpTo(eff_steps.clone())
            });
        }
        if !seen.insert(cur) {
            return Some(StopResult::Never);
        }
        let fk = cur & rel_u64;
        let (smat, wz, fc) = faces.entry(fk).or_insert_with(|| {
            let sm = compile_face_support_u64(kept, cw, fk);
            let (w, c) = compute_face_watches_u64(kept, fk);
            (sm, w, c)
        });
        let m1 = smat.step_u64(cur);
        if (m1 & stop_bit) == 0 {
            return Some(StopResult::Found(done.add_u64(1)));
        }
        let m1_exit = (m1 & *wz) != *wz || fc.iter().any(|&r| (m1 & r) == r);
        if m1_exit || rem.is_one() {
            cur = m1;
            done = done.add_u64(1);
            rem = rem.sub_u64_checked(1).unwrap();
            continue;
        }
        let Some(plan) = ComponentOrbitPlan::from_support_u64(smat, cw, cur) else {
            cur = m1;
            done = done.add_u64(1);
            rem = rem.sub_u64_checked(1).unwrap();
            continue;
        };
        let rem_u128 = rem.to_u128();
        let max_t = rem_u128.unwrap_or(u128::MAX);
        match plan.earliest_any_event_u128(1, max_t, Some(sub_sv), *wz, fc) {
            CrtQueryResult128::ProvenNever => return Some(StopResult::Never),
            CrtQueryResult128::NoneInWindow => {
                if rem_u128.is_some() {
                    return Some(StopResult::UpTo(eff_steps.clone()));
                }
                return None;
            }
            CrtQueryResult128::HitAt(k) => {
                if k <= u64::MAX as u128 {
                    let next_m = plan.mask_at(k as u64);
                    let kn = Nat::from_u128(k);
                    done = done.add_ref(&kn);
                    rem = rem.sub_checked(&kn).unwrap();
                    if (next_m & stop_bit) == 0 {
                        return Some(StopResult::Found(done));
                    }
                    cur = next_m;
                } else {
                    if matches!(
                        plan.earliest_any_event_u128(k, k, Some(sub_sv), 0, &[]),
                        CrtQueryResult128::HitAt(_)
                    ) {
                        return Some(StopResult::Found(done.add_ref(&Nat::from_u128(k))));
                    }
                    return None;
                }
            }
            CrtQueryResult128::TooComplex => return None,
        }
    }
    None
}

fn try_fast_probe_stop(
    ops: &[CompactOp],
    w: usize,
    initial: &[Nat],
    eff_steps: &Nat,
    stop_var: usize,
    bgt: &blind_bigint::BitBudget,
    budget_upto: Option<Nat>,
) -> Result<Option<FastStopOutcome>, EvalError> {
    let mut fast_c = [[0i128; 3]; 32];
    match crate::l0::plan::probe_fast_deg12(
        ops,
        w,
        initial,
        &Nat::ZERO,
        eff_steps,
        Some(stop_var),
        bgt,
        &mut fast_c,
    )? {
        crate::l0::plan::FastProbe::Terminated(res) => {
            Ok(Some(FastStopOutcome::Resolved(res.first_zero)))
        }
        crate::l0::plan::FastProbe::Verified { ks: None, .. } => {
            let [a0, a1, a2] = fast_c[stop_var];
            if a0 > 0 && crate::l0::plan::deg2_nonneg_horizon(a0 - 1, a1, a2) == Ok(None) {
                return Ok(Some(FastStopOutcome::Resolved(StopResult::Never)));
            }
            Ok(Some(FastStopOutcome::Fallback { budget_upto }))
        }
        crate::l0::plan::FastProbe::Verified {
            ks: Some(k),
            stride,
            base_steps,
            ..
        } => {
            let end_step = Nat::from_u128(k)
                .mul_ref(&Nat::from_u64(stride))
                .add_u64(base_steps);
            if &end_step <= eff_steps {
                Ok(Some(FastStopOutcome::Fallback { budget_upto }))
            } else {
                Ok(None)
            }
        }
        crate::l0::plan::FastProbe::None => Ok(None),
    }
}

/// Date-only zero-materialization stop solver + L0 stop solver dispatch for `Pool::first_zero_until`.
pub(crate) fn try_first_zero_fast(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    eff_steps: &Nat,
    stop_var: usize,
) -> Result<FastStopOutcome, EvalError> {
    if let Some(slice) =
        pool.get_or_build_date_slice(region, stop_var, MAX_CACHED_DATE_SLICES, || {
            compute_date_slice(region, stop_var)
        })
    {
        match slice {
            DateSlice::ConstantNever => return Ok(FastStopOutcome::Resolved(StopResult::Never)),
            DateSlice::Projected {
                sliced_ir,
                mapping,
                sliced_stop,
            } => {
                if sliced_ir.ir_hash != region.ir_hash {
                    let sub_in: Vec<Nat> = mapping
                        .iter()
                        .map(|&pv| initial[pv as usize].clone())
                        .collect();
                    let sr = first_zero_until(pool, &sliced_ir, &sub_in, eff_steps, sliced_stop)?;
                    return Ok(FastStopOutcome::Resolved(sr));
                }
            }
        }
    }

    if let Some(atlas) = pool.get_phase_atlas(&region.ir_hash, stop_var) {
        if atlas.classify_state(initial).phase.is_never_halt() {
            return Ok(FastStopOutcome::Resolved(StopResult::Never));
        }
    }

    let Some(ops) = region.flat_ops() else {
        return Ok(FastStopOutcome::Fallback { budget_upto: None });
    };
    let w = region.width;
    if !region.has_deltas && !region.has_guards {
        let sr = eval_pure_d0_date_only(pool, region.ir_hash, ops, w, initial, eff_steps, stop_var);
        return Ok(FastStopOutcome::Resolved(sr));
    }
    if !region.has_deltas && region.has_guards {
        if let Some(sr) = eval_guard_flow_date_only(ops, w, initial, eff_steps, stop_var) {
            return Ok(FastStopOutcome::Resolved(sr));
        }
        return Ok(FastStopOutcome::Fallback { budget_upto: None });
    }

    // Flat L0 with deltas: inspect compiled L0Plan for date-only LinearPass / D0 / PostPass1.
    let plan = pool.get_or_compile_l0_plan(region.ir_hash, ops, w);
    if plan.all_ops_reachable(initial) {
        match &plan.kind {
            L0PlanKind::Empty => return Ok(FastStopOutcome::Resolved(StopResult::Never)),
            L0PlanKind::PureD0(h) => {
                let sr = eval_pure_d0_date_only(
                    pool,
                    *h,
                    &plan.pruned_ops,
                    w,
                    initial,
                    eff_steps,
                    stop_var,
                );
                return Ok(FastStopOutcome::Resolved(sr));
            }
            L0PlanKind::GuardedD0(_) => {
                if let Some(sr) =
                    eval_guard_flow_date_only(&plan.pruned_ops, w, initial, eff_steps, stop_var)
                {
                    return Ok(FastStopOutcome::Resolved(sr));
                }
            }
            L0PlanKind::LinearPass(mat) => {
                let sg = SupportGraph::new(SupportMatrix::from_nat_matrix(mat));
                let sr = sg.first_zero_cone_crt(&MaskKey::from_state(initial), stop_var);
                return Ok(FastStopOutcome::Resolved(clip_stop(sr, eff_steps)));
            }
            L0PlanKind::Delta(dp) => {
                if let Some(PostPass1::LinearAfterOne(mat)) = &dp.post_pass1 {
                    let mut s1 = initial.to_vec();
                    step_ops_nat(&plan.pruned_ops, &mut s1);
                    if s1[stop_var].is_zero() {
                        return Ok(FastStopOutcome::Resolved(StopResult::Found(Nat::ONE)));
                    }
                    if eff_steps.is_one() {
                        return Ok(FastStopOutcome::Resolved(StopResult::UpTo(Nat::ONE)));
                    }
                    let rem1 = eff_steps.sub_u64_checked(1).unwrap();
                    let sg = SupportGraph::new(SupportMatrix::from_nat_matrix(mat));
                    let sr = match sg.first_zero_cone_crt(&MaskKey::from_state(&s1), stop_var) {
                        StopResult::Found(t) if t <= rem1 => StopResult::Found(t.add_u64(1)),
                        StopResult::Found(_) => StopResult::UpTo(eff_steps.clone()),
                        StopResult::Never => StopResult::Never,
                        StopResult::UpTo(t) => {
                            StopResult::UpTo(t.min_ref(&rem1).clone().add_u64(1))
                        }
                    };
                    return Ok(FastStopOutcome::Resolved(sr));
                }
            }
        }
    }

    // Zero-alloc polynomial/periodic-stride fast check (`stride 1..=4`): resolves infinite
    // polynomial `Never` in ~1-2 us and skips expensive 256-step core probes / O(W^3) octagon
    // widening whenever an exact finite countdown ends within `eff_steps`.
    let bgt = pool.config().bit_budget;
    if plan.all_ops_reachable(initial) && eff_steps.bit_len() <= 256 {
        if let Some(out) = try_fast_probe_stop(
            &plan.pruned_ops,
            w,
            initial,
            eff_steps,
            stop_var,
            &bgt,
            None,
        )? {
            return Ok(out);
        }
    }

    // Wire existing L0 stop solvers: core-quotient first_zero + P-saturated produced-reservoir stop.
    let mut budget_upto = None;
    match try_eval_core_quotient_first_zero(ops, w, initial, eff_steps, stop_var, 256) {
        StopResult::Found(t) => return Ok(FastStopOutcome::Resolved(StopResult::Found(t))),
        StopResult::Never => return Ok(FastStopOutcome::Resolved(StopResult::Never)),
        StopResult::UpTo(t) if &t == eff_steps => budget_upto = Some(t),
        StopResult::UpTo(_) => {}
    }
    if let Some(sr) = first_zero_saturated(ops, w, initial, eff_steps, stop_var, &bgt)? {
        match sr {
            StopResult::Found(t) => return Ok(FastStopOutcome::Resolved(StopResult::Found(t))),
            StopResult::Never => return Ok(FastStopOutcome::Resolved(StopResult::Never)),
            StopResult::UpTo(t) => budget_upto = Some(t),
        }
    }
    if try_prove_never_cvass_mod(ops, w, initial, stop_var).is_some() {
        return Ok(FastStopOutcome::Resolved(StopResult::Never));
    }
    if plan.all_ops_reachable(initial) && eff_steps.bit_len() > 256 {
        if let Some(out) = try_fast_probe_stop(
            &plan.pruned_ops,
            w,
            initial,
            eff_steps,
            stop_var,
            &bgt,
            budget_upto.clone(),
        )? {
            return Ok(out);
        }
    }
    if try_prove_never_octagon(ops, w, initial, stop_var).is_some() {
        return Ok(FastStopOutcome::Resolved(StopResult::Never));
    }
    if eff_steps.to_u64().is_none_or(|t| t > 256)
        && (try_prove_never_positive_regime(ops, w, initial, stop_var).is_some()
            || try_prove_never_parametric(ops, w, initial, stop_var)
            || try_prove_never_periodic_stride(ops, w, initial, stop_var).is_some()
            || try_prove_never_backward_basin(ops, w, initial, stop_var).is_some())
    {
        return Ok(FastStopOutcome::Resolved(StopResult::Never));
    }
    Ok(FastStopOutcome::Fallback { budget_upto })
}
