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

/// Remap flat child ops to parent coordinates, checking `CallNode` structural disjointness.
pub(crate) fn extract_flat_call_ops(
    width: usize,
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child: &RegionIr,
    local_to_parent: &[u32],
) -> Option<Vec<CompactOp>> {
    if timer as usize >= width
        || guard.is_some_and(|g| g as usize >= width || g == timer)
        || counter.is_some_and(|c| c as usize >= width || c == timer || guard == Some(c))
        || local_to_parent.len() != child.width
    {
        return None;
    }
    let mut seen = vec![false; width];
    for &pv in local_to_parent {
        let pu = pv as usize;
        if pu >= width || pv == timer || counter == Some(pv) || seen[pu] {
            return None;
        }
        seen[pu] = true;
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

pub(crate) fn verify_affine_drain_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    aff: &AffineDrainSummary,
) -> bool {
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
    if let Some(g) = guard_shifted {
        init_state[g] = ItsLinExpr::new(ItsLinExpr::var(width, g).coeffs, 1);
    }
    let Some(branches) = sym_exec_flat_ops(
        ops,
        vec![BodyBranch {
            state: init_state,
            guard: ItsConjunction::truth(),
        }],
    ) else {
        return false;
    };
    !branches.is_empty()
        && branches.iter().all(|br| {
            (0..width).all(|v| {
                let exp = if let Some(c) = fixed_map[v] {
                    lin_const(width, c)
                } else if guard_shifted == Some(v) {
                    ItsLinExpr::var(width, v)
                } else {
                    ItsLinExpr::new(ItsLinExpr::var(width, v).coeffs, delta_map[v])
                };
                br.state[v] == exp
            })
        })
}

pub(crate) fn verify_divmod_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    dm: &DivModSummary,
) -> bool {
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
        || guard.is_some_and(|g| ops_write_var(ops, g))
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
        let Some(branches) = sym_exec_flat_ops(
            ops,
            vec![BodyBranch {
                state: init_state.clone(),
                guard: ItsConjunction::truth(),
            }],
        ) else {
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

// ---- Parent pass lowering into `blind_its::NondetIts` ----
