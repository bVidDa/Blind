use super::*;

/// Propagate syntactic `must_zero` across a `FlatBlock` starting from `z`.
pub(super) fn propagate_must_zero_flat(ops: &[CompactOp], z: &mut [bool]) {
    for op in ops {
        let dead = op.src_slice().iter().any(|&s| z[s as usize])
            || op.guard_slice().iter().any(|&g| z[g as usize]);
        if dead {
            continue;
        }
        for &t in op.target_slice() {
            z[t as usize] = false;
        }
        if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
            let s = op.sources[0];
            if !op.target_slice().contains(&s) {
                z[s as usize] = true;
            }
        }
    }
}

/// Compute parent coordinates unconditionally `0` after 1 execution of `ops` from any `Nat^width`.
#[must_use]
pub(crate) fn compute_body_must_zero(ops: &[CompactOp], width: usize) -> Vec<bool> {
    let mut z = vec![false; width];
    propagate_must_zero_flat(ops, &mut z);
    z
}

/// Return `true` iff every op in `ops` is a guaranteed no-op whenever all `must_zero` vars are `0`.
#[must_use]
pub(crate) fn body_is_noop_under_zeros(ops: &[CompactOp], must_zero: &[bool]) -> bool {
    ops.iter().all(|op| {
        op.src_slice().iter().any(|&s| must_zero[s as usize])
            || op.guard_slice().iter().any(|&g| must_zero[g as usize])
    })
}

#[must_use]
pub(crate) fn ops_write_var(ops: &[CompactOp], var: usize) -> bool {
    let vu = var as u32;
    ops.iter()
        .any(|op| op.src_slice().contains(&vu) || op.target_slice().contains(&vu))
}

pub(crate) fn validate_call_node_disjoint(
    width: usize,
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child_width: usize,
    local_to_parent: &[u32],
) -> bool {
    if timer as usize >= width
        || guard.is_some_and(|g| g as usize >= width || g == timer)
        || counter.is_some_and(|c| c as usize >= width || c == timer || guard == Some(c))
        || local_to_parent.len() != child_width
    {
        return false;
    }
    let mut seen = vec![false; width];
    for &pv in local_to_parent {
        let pu = pv as usize;
        if pu >= width || pv == timer || counter == Some(pv) || seen[pu] {
            return false;
        }
        seen[pu] = true;
    }
    true
}

/// Remap flat child ops to parent coordinates, checking `CallNode` structural disjointness.
pub(crate) fn extract_flat_call_ops(
    width: usize,
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child: &RegionIr,
    local_to_parent: &[u32],
) -> Option<Vec<CompactOp>> {
    if !validate_call_node_disjoint(width, timer, guard, counter, child.width, local_to_parent) {
        return None;
    }
    Some(
        child
            .flat_ops()?
            .iter()
            .map(|op| op.remap(local_to_parent))
            .collect(),
    )
}

#[derive(Clone)]
pub(super) struct BodyBranch {
    pub(super) state: Vec<ItsLinExpr>,
    pub(super) guard: ItsConjunction,
}

pub(super) fn sym_exec_flat_ops(
    ops: &[CompactOp],
    init: Vec<BodyBranch>,
) -> Option<Vec<BodyBranch>> {
    let mut branches = init;
    for op in ops {
        let mut next = Vec::new();
        let mut guards = Vec::new();
        for &g in op.guard_slice() {
            if !guards.contains(&(g as usize)) {
                guards.push(g as usize);
            }
        }
        for br in branches {
            let (mut active, mut skipped) = (vec![br], Vec::new());
            for &g in &guards {
                let mut still = Vec::new();
                for cur in active {
                    let eg = cur.state[g].clone();
                    if lin_is_zero(&eg) {
                        skipped.push(cur);
                    } else if lin_pos(&eg) {
                        still.push(cur);
                    } else {
                        let (mut bt, mut bf) = (cur.clone(), cur);
                        bt.guard.ineqs.push(ineq_ge(&eg, 1)?);
                        bf.guard.ineqs.push(ineq_le(&eg, 0)?);
                        still.push(bt);
                        skipped.push(bf);
                    }
                }
                active = still;
                if active.len() + skipped.len() + next.len() > MAX_ITS_BRANCHES {
                    return None;
                }
            }
            next.extend(skipped);

            for mut cur in active {
                let dim = cur.state[0].coeffs.len();
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    let s = op.sources[0] as usize;
                    let amt = core::mem::replace(&mut cur.state[s], lin_const(dim, 0));
                    for &t in op.target_slice() {
                        cur.state[t as usize] = lin_add(&cur.state[t as usize], &amt)?;
                    }
                    next.push(cur);
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (ea, eb) = (cur.state[a].clone(), cur.state[b].clone());
                    if lin_is_zero(&ea) || lin_is_zero(&eb) {
                        next.push(cur);
                        continue;
                    }
                    let (diff_ba, diff_ab) = (eb.sub(&ea)?, ea.sub(&eb)?);
                    let apply_delta = |mut br: BodyBranch,
                                       sm: usize,
                                       bg: usize,
                                       rem: ItsLinExpr,
                                       amt: &ItsLinExpr|
                     -> Option<BodyBranch> {
                        br.state[sm] = lin_const(dim, 0);
                        br.state[bg] = rem;
                        for &t in op.target_slice() {
                            br.state[t as usize] = lin_add(&br.state[t as usize], amt)?;
                        }
                        Some(br)
                    };
                    if lin_nonneg(&diff_ab) {
                        next.push(apply_delta(cur, b, a, diff_ab, &eb)?);
                    } else if lin_nonneg(&diff_ba) {
                        next.push(apply_delta(cur, a, b, diff_ba, &ea)?);
                    } else {
                        let (mut b1, mut b2) = (cur.clone(), cur);
                        b1.guard.ineqs.push(ineq_le(&diff_ab, 0)?);
                        b2.guard.ineqs.push(ineq_le(&diff_ba, -1)?);
                        next.push(apply_delta(b1, a, b, diff_ba, &ea)?);
                        next.push(apply_delta(b2, b, a, diff_ab, &eb)?);
                    }
                }
                if next.len() > MAX_ITS_BRANCHES {
                    return None;
                }
            }
        }
        branches = next;
    }
    Some(branches)
}

fn verify_affine_drain_with_exec<F>(
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    aff: &AffineDrainSummary,
    exec: F,
) -> bool
where
    F: Fn(Vec<BodyBranch>) -> Option<Vec<BodyBranch>>,
{
    if aff.drain_step != 1
        || !aff.fixed_vars.windows(2).all(|w| w[0].0 < w[1].0)
        || !aff.deltas.windows(2).all(|w| w[0].0 < w[1].0)
    {
        return false;
    }
    let (mut fixed_map, mut delta_map) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &aff.fixed_vars {
        if v >= width || c < 0 || v == timer || counter == Some(v) || guard == Some(v) {
            return false;
        }
        fixed_map[v] = Some(c);
    }
    for &(v, d) in &aff.deltas {
        if v >= width || d == 0 || v == timer || counter == Some(v) || fixed_map[v].is_some() {
            return false;
        }
        if (Some(v) == guard && d != -1) || (Some(v) != guard && d < 0) {
            return false;
        }
        delta_map[v] = d;
    }
    let mut init_state: Vec<ItsLinExpr> = (0..width)
        .map(|v| fixed_map[v].map_or_else(|| ItsLinExpr::var(width, v), |c| lin_const(width, c)))
        .collect();
    let guard_shifted = guard.filter(|&g| delta_map[g] == -1);
    if let Some(g) = guard {
        init_state[g] = ItsLinExpr::new(ItsLinExpr::var(width, g).coeffs, 1);
    }
    let Some(branches) = exec(vec![BodyBranch {
        state: init_state.clone(),
        guard: ItsConjunction::truth(),
    }]) else {
        return false;
    };
    !branches.is_empty()
        && branches.iter().all(|br| {
            (0..width).all(|v| {
                let exp = if let Some(c) = fixed_map[v] {
                    lin_const(width, c)
                } else if guard_shifted == Some(v) {
                    ItsLinExpr::var(width, v)
                } else if guard == Some(v) {
                    init_state[v].clone()
                } else {
                    ItsLinExpr::new(ItsLinExpr::var(width, v).coeffs, delta_map[v])
                };
                br.state[v] == exp
            })
        })
}

pub(crate) fn verify_affine_drain_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    aff: &AffineDrainSummary,
) -> bool {
    verify_affine_drain_with_exec(width, timer, guard, counter, aff, |init| {
        sym_exec_flat_ops(ops, init)
    })
}

fn verify_divmod_with_exec<F>(
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    dm: &DivModSummary,
    exec: F,
) -> bool
where
    F: Fn(Vec<BodyBranch>) -> Option<Vec<BodyBranch>>,
{
    let (d, q, r, s) = (
        dm.divisor,
        dm.quotient_var,
        dm.remainder_var,
        dm.complement_var,
    );
    if !(2..=MAX_DIVMOD_DIVISOR).contains(&d)
        || q >= width
        || r >= width
        || s >= width
        || q == r
        || q == s
        || r == s
        || [q, r, s].contains(&timer)
        || counter.is_some_and(|c| [q, r, s].contains(&c))
        || !dm.fixed_vars.windows(2).all(|w| w[0].0 < w[1].0)
        || !dm.extra_deltas.windows(2).all(|w| w[0].0 < w[1].0)
    {
        return false;
    }
    let (mut fixed_map, mut extra_map) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &dm.fixed_vars {
        if v >= width || c < 0 || [timer, q, r, s].contains(&v) || counter == Some(v) {
            return false;
        }
        fixed_map[v] = Some(c);
    }
    for &(v, delta) in &dm.extra_deltas {
        if v >= width
            || delta <= 0
            || [timer, q, r, s].contains(&v)
            || counter == Some(v)
            || fixed_map[v].is_some()
        {
            return false;
        }
        extra_map[v] = delta;
    }
    for rv in 0..d {
        let (rv_i, sv_i) = (rv as i64, (d - 1 - rv) as i64);
        let mut init_state: Vec<ItsLinExpr> = (0..width)
            .map(|v| {
                if v == r {
                    lin_const(width, rv_i)
                } else if v == s {
                    lin_const(width, sv_i)
                } else if let Some(c) = fixed_map[v] {
                    lin_const(width, c)
                } else {
                    ItsLinExpr::var(width, v)
                }
            })
            .collect();
        if let Some(g) = guard {
            if fixed_map[g].is_none() && ![q, r, s].contains(&g) {
                init_state[g] = ItsLinExpr::new(ItsLinExpr::var(width, g).coeffs, 1);
            }
        }
        let Some(branches) = exec(vec![BodyBranch {
            state: init_state.clone(),
            guard: ItsConjunction::truth(),
        }]) else {
            return false;
        };
        let (exp_r, exp_s, exp_qd) = if rv + 1 < d {
            (rv_i + 1, sv_i - 1, 0)
        } else {
            (0, (d - 1) as i64, 1)
        };
        if branches.is_empty()
            || !branches.iter().all(|br| {
                (0..width).all(|v| {
                    let exp = if v == r {
                        lin_const(width, exp_r)
                    } else if v == s {
                        lin_const(width, exp_s)
                    } else if v == q {
                        ItsLinExpr::new(ItsLinExpr::var(width, q).coeffs, exp_qd)
                    } else if let Some(c) = fixed_map[v] {
                        lin_const(width, c)
                    } else if guard == Some(v) {
                        init_state[v].clone()
                    } else {
                        ItsLinExpr::new(ItsLinExpr::var(width, v).coeffs, extra_map[v])
                    };
                    br.state[v] == exp
                })
            })
        {
            return false;
        }
    }
    true
}

pub(crate) fn verify_divmod_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    dm: &DivModSummary,
) -> bool {
    if guard.is_some_and(|g| ops_write_var(ops, g)) {
        return false;
    }
    verify_divmod_with_exec(width, timer, guard, counter, dm, |init| {
        sym_exec_flat_ops(ops, init)
    })
}

pub(crate) fn verify_onehot_ring_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    ring: &OneHotRingDivModSummary,
) -> bool {
    let d = ring.ring_vars.len();
    let q = ring.quotient_var;
    if !(2..=MAX_DIVMOD_DIVISOR as usize).contains(&d)
        || q >= width
        || q == timer
        || counter == Some(q)
        || guard.is_some_and(|g| ops_write_var(ops, g))
        || !ring.fixed_vars.windows(2).all(|w| w[0].0 < w[1].0)
        || !ring.extra_deltas.windows(2).all(|w| w[0].0 < w[1].0)
    {
        return false;
    }
    let mut ring_pos = vec![None; width];
    for (idx, &rv) in ring.ring_vars.iter().enumerate() {
        if rv >= width || rv == q || rv == timer || counter == Some(rv) || ring_pos[rv].is_some() {
            return false;
        }
        ring_pos[rv] = Some(idx);
    }
    let (mut fixed_map, mut extra_map) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &ring.fixed_vars {
        if v >= width
            || c < 0
            || v == timer
            || v == q
            || counter == Some(v)
            || ring_pos[v].is_some()
        {
            return false;
        }
        fixed_map[v] = Some(c);
    }
    for &(v, delta) in &ring.extra_deltas {
        if v >= width
            || delta <= 0
            || v == timer
            || v == q
            || counter == Some(v)
            || ring_pos[v].is_some()
            || fixed_map[v].is_some()
        {
            return false;
        }
        extra_map[v] = delta;
    }
    for phase in 0..d {
        let mut init_state: Vec<ItsLinExpr> = (0..width)
            .map(|v| {
                if let Some(rp) = ring_pos[v] {
                    lin_const(width, i64::from(rp == phase))
                } else if let Some(c) = fixed_map[v] {
                    lin_const(width, c)
                } else {
                    ItsLinExpr::var(width, v)
                }
            })
            .collect();
        if let Some(g) = guard {
            if fixed_map[g].is_none() && ring_pos[g].is_none() && g != q {
                init_state[g] = ItsLinExpr::new(ItsLinExpr::var(width, g).coeffs, 1);
            }
        }
        let Some(branches) = sym_exec_flat_ops(
            ops,
            vec![BodyBranch {
                state: init_state.clone(),
                guard: ItsConjunction::truth(),
            }],
        ) else {
            return false;
        };
        let next_phase = (phase + 1) % d;
        let carry = i64::from(phase + 1 == d);
        if branches.is_empty()
            || !branches.iter().all(|br| {
                (0..width).all(|v| {
                    let exp = if let Some(rp) = ring_pos[v] {
                        lin_const(width, i64::from(rp == next_phase))
                    } else if v == q {
                        ItsLinExpr::new(ItsLinExpr::var(width, q).coeffs, carry)
                    } else if let Some(c) = fixed_map[v] {
                        lin_const(width, c)
                    } else if guard == Some(v) {
                        init_state[v].clone()
                    } else {
                        ItsLinExpr::new(ItsLinExpr::var(width, v).coeffs, extra_map[v])
                    };
                    br.state[v] == exp
                })
            })
        {
            return false;
        }
    }
    true
}

pub(crate) fn verify_call_summary_static(
    region: &RegionIr,
    item_index: usize,
    summary: &CallSummaryKind,
) -> bool {
    let Some(RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    }) = region.items.get(item_index)
    else {
        return false;
    };
    let (tu, gu, cu) = (
        *timer as usize,
        guard.map(|g| g as usize),
        counter.map(|c| c as usize),
    );
    match summary {
        CallSummaryKind::DeadCall { reason } => match reason {
            DeadCallReason::TimerZero => tu < region.width,
            DeadCallReason::GuardZero { guard_var } => gu == Some(*guard_var),
        },
        _ => {
            let Some(ops) = extract_flat_call_ops(
                region.width,
                *timer,
                *guard,
                *counter,
                child,
                local_to_parent,
            ) else {
                return false;
            };
            match summary {
                CallSummaryKind::SingleStepCall { mode } => {
                    let mz = compute_body_must_zero(&ops, region.width);
                    match mode {
                        SingleStepMode::IdempotentBody => {
                            gu.is_none_or(|g| !ops_write_var(&ops, g))
                                && body_is_noop_under_zeros(&ops, &mz)
                        }
                        SingleStepMode::GuardClearedInOne { guard_var } => {
                            gu == Some(*guard_var) && mz[*guard_var]
                        }
                    }
                }
                CallSummaryKind::AffineDrainCall(aff) => {
                    verify_affine_drain_body(&ops, region.width, tu, gu, cu, aff)
                }
                CallSummaryKind::DivModCall(dm) => {
                    verify_divmod_body(&ops, region.width, tu, gu, cu, dm)
                }
                CallSummaryKind::OneHotRingDivMod(ring) => {
                    verify_onehot_ring_body(&ops, region.width, tu, gu, cu, ring)
                }
                CallSummaryKind::DeadCall { .. } => unreachable!(),
            }
        }
    }
}

/// Symbolically execute a (possibly nested `L2+`) `RegionIr` mapped to parent coordinates via
/// `map`, replacing inner `CallNode`s by their verified `child_summaries`.
pub(super) fn sym_exec_region_with_summaries(
    region: &RegionIr,
    map: &[u32],
    child_summaries: &[CallSummaryEntry],
    init: Vec<BodyBranch>,
) -> Option<Vec<BodyBranch>> {
    let expected: Vec<usize> = region
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| matches!(it, RegionItem::CallNode { .. }).then_some(i))
        .collect();
    if expected.len() != child_summaries.len() {
        return None;
    }
    let mut by_item = vec![None; region.items.len()];
    for (entry, &exp_idx) in child_summaries.iter().zip(&expected) {
        if entry.item_index != exp_idx {
            return None;
        }
        by_item[exp_idx] = Some(entry);
    }

    let mut branches = init;
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                let remapped: Vec<CompactOp> = ops.iter().map(|op| op.remap(map)).collect();
                branches = sym_exec_flat_ops(&remapped, branches)?;
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let entry = by_item[idx]?;
                let tu = map[*timer as usize] as usize;
                let gu = guard.map(|g| map[g as usize] as usize);
                let cu = counter.map(|c| map[c as usize] as usize);
                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                branches = apply_child_summary_to_branches(
                    branches, tu, gu, cu, map, child, &sub_map, entry,
                )?;
            }
        }
    }
    Some(branches)
}

#[allow(clippy::too_many_arguments)]
fn apply_child_summary_to_branches(
    branches: Vec<BodyBranch>,
    tu: usize,
    gu: Option<usize>,
    cu: Option<usize>,
    map: &[u32],
    child: &RegionIr,
    sub_map: &[u32],
    entry: &CallSummaryEntry,
) -> Option<Vec<BodyBranch>> {
    let mut next = Vec::new();
    for br in branches {
        let dim = br.state[0].coeffs.len();
        match &entry.summary {
            CallSummaryKind::DeadCall { reason } => {
                let zv = match reason {
                    DeadCallReason::TimerZero => tu,
                    DeadCallReason::GuardZero { guard_var } => map[*guard_var] as usize,
                };
                if !lin_is_zero(&br.state[zv]) {
                    return None;
                }
                next.push(br);
            }
            CallSummaryKind::SingleStepCall { mode } => {
                let te = br.state[tu].clone();
                if lin_is_zero(&te) {
                    next.push(br);
                    continue;
                }
                if !lin_pos(&te) {
                    return None;
                }
                if let Some(g) = gu {
                    if lin_is_zero(&br.state[g]) {
                        next.push(br);
                        continue;
                    }
                    if !lin_pos(&br.state[g]) {
                        return None;
                    }
                }
                for mut bd in sym_exec_region_with_summaries(
                    child,
                    sub_map,
                    &entry.child_summaries,
                    vec![br],
                )? {
                    match mode {
                        SingleStepMode::IdempotentBody => {
                            bd.state[tu] = lin_const(dim, 0);
                            if let Some(c) = cu {
                                bd.state[c] = lin_add(&bd.state[c], &te)?;
                            }
                        }
                        SingleStepMode::GuardClearedInOne { .. } => {
                            bd.state[tu] = te.sub(&lin_const(dim, 1))?;
                            if let Some(c) = cu {
                                bd.state[c] = lin_add(&bd.state[c], &lin_const(dim, 1))?;
                            }
                        }
                    }
                    next.push(bd);
                }
            }
            CallSummaryKind::AffineDrainCall(aff) => {
                for &(fv, fc) in &aff.fixed_vars {
                    let pv = map[fv] as usize;
                    if lin_as_const(&br.state[pv]) != Some(fc) {
                        return None;
                    }
                }
                let g_drains = gu.is_some_and(|g| {
                    aff.deltas
                        .iter()
                        .any(|&(v, d)| map[v] as usize == g && d == -1)
                });
                let mut b = br;
                let te = b.state[tu].clone();
                let (done, t_after) = if g_drains {
                    let g = gu?;
                    let ge = b.state[g].clone();
                    let diff = ge.sub(&te)?;
                    if lin_nonneg(&diff) {
                        (te, lin_const(dim, 0))
                    } else if lin_nonneg(&te.sub(&ge)?) {
                        (ge.clone(), te.sub(&ge)?)
                    } else {
                        return None;
                    }
                } else if let Some(g) = gu {
                    if lin_is_zero(&b.state[g]) {
                        next.push(b);
                        continue;
                    }
                    if !lin_pos(&b.state[g]) {
                        return None;
                    }
                    (te, lin_const(dim, 0))
                } else {
                    (te, lin_const(dim, 0))
                };
                for &(dv, delta) in &aff.deltas {
                    let pv = map[dv] as usize;
                    b.state[pv] = lin_add(&b.state[pv], &lin_scale(&done, delta)?)?;
                }
                b.state[tu] = t_after;
                if let Some(c) = cu {
                    b.state[c] = lin_add(&b.state[c], &done)?;
                }
                next.push(b);
            }
            CallSummaryKind::DivModCall(dm) => {
                let d = dm.divisor as i64;
                for &(fv, fc) in &dm.fixed_vars {
                    if lin_as_const(&br.state[map[fv] as usize]) != Some(fc) {
                        return None;
                    }
                }
                let (pq, pr, ps) = (
                    map[dm.quotient_var] as usize,
                    map[dm.remainder_var] as usize,
                    map[dm.complement_var] as usize,
                );
                let sum_rs = lin_add(&br.state[pr], &br.state[ps])?;
                if lin_as_const(&sum_rs) != Some(d - 1) {
                    return None;
                }
                if let Some(g) = gu {
                    if lin_is_zero(&br.state[g]) {
                        next.push(br);
                        continue;
                    }
                    if !lin_pos(&br.state[g]) {
                        return None;
                    }
                }
                let t_c = lin_as_const(&br.state[tu])?;
                let r_c = lin_as_const(&br.state[pr])?;
                if t_c < 0 || r_c < 0 || r_c >= d {
                    return None;
                }
                let mut b = br;
                let total_r = r_c.checked_add(t_c)?;
                let carry = total_r.div_euclid(d);
                let rem = total_r.rem_euclid(d);
                b.state[pq] = lin_add(&b.state[pq], &lin_const(dim, carry))?;
                b.state[pr] = lin_const(dim, rem);
                b.state[ps] = lin_const(dim, d - 1 - rem);
                b.state[tu] = lin_const(dim, 0);
                if let Some(c) = cu {
                    b.state[c] = lin_add(&b.state[c], &lin_const(dim, t_c))?;
                }
                for &(ev, ed) in &dm.extra_deltas {
                    let pv = map[ev] as usize;
                    b.state[pv] = lin_add(&b.state[pv], &lin_const(dim, t_c.checked_mul(ed)?))?;
                }
                next.push(b);
            }
            CallSummaryKind::OneHotRingDivMod(ring) => {
                let d = ring.ring_vars.len() as i64;
                for &(fv, fc) in &ring.fixed_vars {
                    if lin_as_const(&br.state[map[fv] as usize]) != Some(fc) {
                        return None;
                    }
                }
                let pq = map[ring.quotient_var] as usize;
                let mut phase_opt = None;
                for (i, &rv) in ring.ring_vars.iter().enumerate() {
                    let c = lin_as_const(&br.state[map[rv] as usize])?;
                    if c == 1 && phase_opt.is_none() {
                        phase_opt = Some(i as i64);
                    } else if c != 0 {
                        return None;
                    }
                }
                let ph = phase_opt?;
                if let Some(g) = gu {
                    if lin_is_zero(&br.state[g]) {
                        next.push(br);
                        continue;
                    }
                    if !lin_pos(&br.state[g]) {
                        return None;
                    }
                }
                let t_c = lin_as_const(&br.state[tu])?;
                if t_c < 0 {
                    return None;
                }
                let mut b = br;
                let total_r = ph.checked_add(t_c)?;
                let carry = total_r.div_euclid(d);
                let rem = total_r.rem_euclid(d);
                b.state[pq] = lin_add(&b.state[pq], &lin_const(dim, carry))?;
                for (i, &rv) in ring.ring_vars.iter().enumerate() {
                    b.state[map[rv] as usize] = lin_const(dim, i64::from(i as i64 == rem));
                }
                b.state[tu] = lin_const(dim, 0);
                if let Some(c) = cu {
                    b.state[c] = lin_add(&b.state[c], &lin_const(dim, t_c))?;
                }
                for &(ev, ed) in &ring.extra_deltas {
                    let pv = map[ev] as usize;
                    b.state[pv] = lin_add(&b.state[pv], &lin_const(dim, t_c.checked_mul(ed)?))?;
                }
                next.push(b);
            }
        }
        if next.len() > MAX_ITS_BRANCHES {
            return None;
        }
    }
    Some(next)
}

/// Recursively verify a [`CallSummaryEntry`] (both `L1` flat bodies and `L2+` nested call bodies).
pub(crate) fn verify_call_entry_static(region: &RegionIr, entry: &CallSummaryEntry) -> bool {
    let Some(RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    }) = region.items.get(entry.item_index)
    else {
        return false;
    };
    if !child.has_calls {
        return entry.child_summaries.is_empty()
            && verify_call_summary_static(region, entry.item_index, &entry.summary);
    }
    // L2+ nested CallNode: validate disjointness and recursively verify every child summary!
    let width = region.width;
    if !validate_call_node_disjoint(
        width,
        *timer,
        *guard,
        *counter,
        child.width,
        local_to_parent,
    ) {
        return false;
    }
    let expected: Vec<usize> = child
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| matches!(it, RegionItem::CallNode { .. }).then_some(i))
        .collect();
    if expected.is_empty() || entry.child_summaries.len() != expected.len() {
        return false;
    }
    for (sub, &exp_idx) in entry.child_summaries.iter().zip(&expected) {
        if sub.item_index != exp_idx || !verify_call_entry_static(child, sub) {
            return false;
        }
    }
    let (tu, gu, cu) = (
        *timer as usize,
        guard.map(|g| g as usize),
        counter.map(|c| c as usize),
    );
    match &entry.summary {
        CallSummaryKind::DeadCall { reason } => match reason {
            DeadCallReason::TimerZero => tu < width,
            DeadCallReason::GuardZero { guard_var } => gu == Some(*guard_var),
        },
        CallSummaryKind::AffineDrainCall(aff) => {
            verify_affine_drain_with_exec(width, tu, gu, cu, aff, |init| {
                sym_exec_region_with_summaries(child, local_to_parent, &entry.child_summaries, init)
            })
        }
        CallSummaryKind::DivModCall(dm) => verify_divmod_with_exec(width, tu, gu, cu, dm, |init| {
            sym_exec_region_with_summaries(child, local_to_parent, &entry.child_summaries, init)
        }),
        CallSummaryKind::OneHotRingDivMod(_) | CallSummaryKind::SingleStepCall { .. } => false,
    }
}

// ---- Parent pass lowering into `blind_its::NondetIts` ----
