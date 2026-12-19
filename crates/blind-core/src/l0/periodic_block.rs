use blind_bigint::{BitBudget, Nat};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::dynamic::{fit_newton_strided, step_symbolic_pass};
use crate::l0::grading::{compile_grading_plan, is_ker_face_covered, try_eval_graded, KerFaceKind};
use crate::l0::phase::{eval_l0_collaborative, eval_l0_collaborative_no_wave18};
use crate::l0::resources::{eval_pure_d0, mk_res, offset_tail, stopped_res};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_BLOCK_PERIOD: usize = 16;
const MAX_PROBE_STEPS: usize = 48;
const MAX_MULTI_JUMPS: usize = 8;

/// Independent sub-component extracted from a flat L0 program (shares only read-only guards).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubComponent {
    pub orig_vars: Vec<usize>,
    pub written_vars: Vec<usize>,
    pub ops: Vec<CompactOp>,
    pub has_deltas: bool,
}

/// Certified `(delta_core, outer_d0_mask)` quotient and independent component factorization.
/// Clean `Clone + Debug` descriptor suitable for storage in `L0PlanCache`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreOuterQuotient {
    pub width: usize,
    pub delta_core_mask: Vec<bool>,
    pub outer_d0_mask: Vec<bool>,
    pub has_outer_d0: bool,
    pub outer_d0_independent: bool,
    pub core_vars: Vec<usize>,
    pub core_ops: Vec<CompactOp>,
    pub disjoint_components: Vec<SubComponent>,
}

/// Certified multi-phase periodic block & quotient plan (`Clone + Debug` for `L0PlanCache`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeriodicBlockPlan {
    pub width: usize,
    pub quotient: CoreOuterQuotient,
    pub max_period: usize,
}

fn uf_find(p: &mut [usize], mut x: usize) -> usize {
    while p[x] != x {
        p[x] = p[p[x]];
        x = p[x];
    }
    x
}

fn remap_op(op: &CompactOp, remap: &[u32], drop_unmapped_targets: bool) -> Option<CompactOp> {
    let s: SmallVec<[u32; 2]> = op.src_slice().iter().map(|&v| remap[v as usize]).collect();
    let g: SmallVec<[u32; 2]> = op
        .guard_slice()
        .iter()
        .map(|&v| remap[v as usize])
        .collect();
    if s.contains(&u32::MAX) || g.contains(&u32::MAX) {
        return None;
    }
    let t: SmallVec<[u32; 2]> = op
        .target_slice()
        .iter()
        .filter_map(|&v| {
            let m = remap[v as usize];
            if m == u32::MAX && drop_unmapped_targets {
                None
            } else {
                Some(m)
            }
        })
        .collect();
    (!t.contains(&u32::MAX)).then(|| CompactOp::from_slices(&s, &g, &t))
}

fn op_touches_mask(op: &CompactOp, width: usize, mask: &[bool]) -> bool {
    op.src_slice()
        .iter()
        .chain(op.target_slice())
        .any(|&v| (v as usize) < width && mask[v as usize])
}

/// Compute the exact `(delta_core, outer_d0_mask)` quotient and independent components of `ops`.
#[must_use]
pub fn analyze_core_outer_quotient(ops: &[CompactOp], width: usize) -> CoreOuterQuotient {
    let (mut written, mut used, mut core) =
        (vec![false; width], vec![false; width], vec![false; width]);
    for op in ops {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            if (v as usize) < width {
                (written[v as usize], used[v as usize]) = (true, true);
            }
        }
        for &g in op.guard_slice() {
            if (g as usize) < width {
                used[g as usize] = true;
            }
        }
        if op.is_delta() {
            for &v in op.src_slice().iter().chain(op.guard_slice()) {
                if (v as usize) < width {
                    core[v as usize] = true;
                }
            }
        }
    }
    while ops.iter().fold(false, |mut ch, op| {
        if op_touches_mask(op, width, &core) {
            for &v in op.src_slice().iter().chain(op.guard_slice()) {
                let idx = v as usize;
                if idx < width && !core[idx] {
                    core[idx] = true;
                    ch = true;
                }
            }
        }
        ch
    }) {}

    let outer_d0_mask: Vec<bool> = (0..width).map(|v| used[v] && !core[v]).collect();
    let has_outer_d0 = outer_d0_mask.iter().any(|&b| b);
    let outer_d0_independent = has_outer_d0
        && ops.iter().all(|op| {
            !(op_touches_mask(op, width, &core) && op_touches_mask(op, width, &outer_d0_mask))
        });

    let core_vars: Vec<usize> = (0..width).filter(|&v| core[v]).collect();
    let mut core_remap = vec![u32::MAX; width];
    core_vars
        .iter()
        .enumerate()
        .for_each(|(i, &v)| core_remap[v] = i as u32);
    let core_ops: Vec<CompactOp> = ops
        .iter()
        .filter(|op| op_touches_mask(op, width, &core))
        .filter_map(|op| remap_op(op, &core_remap, true))
        .collect();

    // Union-Find over written variables (read-only guards are constants and do NOT couple components).
    let mut parent: Vec<usize> = (0..width).collect();
    for op in ops {
        let mut first_w: Option<usize> = None;
        for &v in op
            .src_slice()
            .iter()
            .chain(op.target_slice())
            .chain(op.guard_slice())
        {
            let idx = v as usize;
            if idx < width && written[idx] {
                if let Some(f) = first_w {
                    let (ra, rb) = (uf_find(&mut parent, f), uf_find(&mut parent, idx));
                    if ra != rb {
                        parent[rb] = ra;
                    }
                } else {
                    first_w = Some(idx);
                }
            }
        }
    }
    let mut comp_ops_map: FxHashMap<usize, Vec<CompactOp>> = FxHashMap::default();
    let mut comp_order = Vec::new();
    for &op in ops {
        let Some(a) = op
            .src_slice()
            .iter()
            .chain(op.target_slice())
            .map(|&v| v as usize)
            .find(|&v| v < width && written[v])
        else {
            continue;
        };
        let root = uf_find(&mut parent, a);
        comp_ops_map
            .entry(root)
            .or_insert_with(|| {
                comp_order.push(root);
                Vec::new()
            })
            .push(op);
    }

    let mut disjoint_components = Vec::new();
    if comp_order.len() >= 2 {
        for root in comp_order {
            let raw_ops = comp_ops_map.remove(&root).unwrap_or_default();
            let (mut in_c, mut w_c) = (vec![false; width], vec![false; width]);
            for op in &raw_ops {
                for &v in op.src_slice().iter().chain(op.target_slice()) {
                    if (v as usize) < width {
                        (in_c[v as usize], w_c[v as usize]) = (true, true);
                    }
                }
                for &g in op.guard_slice() {
                    if (g as usize) < width {
                        in_c[g as usize] = true;
                    }
                }
            }
            let orig_vars: Vec<usize> = (0..width).filter(|&v| in_c[v]).collect();
            let written_vars: Vec<usize> = (0..width).filter(|&v| w_c[v]).collect();
            let mut remap = vec![u32::MAX; width];
            orig_vars
                .iter()
                .enumerate()
                .for_each(|(i, &v)| remap[v] = i as u32);
            let remapped: Vec<CompactOp> = raw_ops
                .iter()
                .filter_map(|op| remap_op(op, &remap, false))
                .collect();
            let has_deltas = remapped.iter().any(CompactOp::is_delta);
            disjoint_components.push(SubComponent {
                orig_vars,
                written_vars,
                ops: remapped,
                has_deltas,
            });
        }
    }

    CoreOuterQuotient {
        width,
        delta_core_mask: core,
        outer_d0_mask,
        has_outer_d0,
        outer_d0_independent,
        core_vars,
        core_ops,
        disjoint_components,
    }
}

/// Compile a `PeriodicBlockPlan` for a flat L0 program.
#[must_use]
pub fn compile_periodic_block_plan(ops: &[CompactOp], width: usize) -> PeriodicBlockPlan {
    PeriodicBlockPlan {
        width,
        quotient: analyze_core_outer_quotient(ops, width),
        max_period: MAX_BLOCK_PERIOD,
    }
}

fn is_ops_covered_standalone(ops: &[CompactOp], width: usize) -> bool {
    is_ker_face_covered(ops, width) != KerFaceKind::ReducedDelta
        || compile_grading_plan(ops, width).is_some_and(|p| p.is_fully_covered())
}

/// Returns `true` when `(delta_core, outer_d0_mask)` quotient or independent component
/// factoring strictly reduces `ops` to covered sub-components (used by exact L0 census).
#[must_use]
pub fn is_outer_d0_quotient_covered(ops: &[CompactOp], width: usize) -> bool {
    let q = analyze_core_outer_quotient(ops, width);
    if q.disjoint_components.len() >= 2 {
        return q
            .disjoint_components
            .iter()
            .all(|c| is_ops_covered_standalone(&c.ops, c.orig_vars.len()));
    }
    q.has_outer_d0
        && q.core_vars.len() < width
        && !q.core_ops.is_empty()
        && is_ops_covered_standalone(&q.core_ops, q.core_vars.len())
}

fn eval_and_scatter(
    comp: &SubComponent,
    full_init: &[Nat],
    steps: &Nat,
    sv_local: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    out: &mut [Nat],
) -> Result<EvalResult, EvalError> {
    let local_init: Vec<Nat> = comp
        .orig_vars
        .iter()
        .map(|&v| full_init[v].clone())
        .collect();
    let res = if !comp.has_deltas {
        eval_pure_d0(
            &comp.ops,
            comp.orig_vars.len(),
            &local_init,
            steps,
            sv_local,
            budget,
        )?
    } else {
        eval_l0_collaborative(
            &comp.ops,
            comp.orig_vars.len(),
            &local_init,
            steps,
            sv_local,
            budget,
            enable_dynamic,
        )?
    };
    for (li, &gv) in comp.orig_vars.iter().enumerate() {
        if comp.written_vars.contains(&gv) {
            out[gv] = res.values[li].clone();
        }
    }
    Ok(res)
}

/// Evaluate `ops` by factoring independent components whenever `quotient.disjoint_components.len() >= 2`.
pub fn try_eval_quotient_components(
    quotient: &CoreOuterQuotient,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<Option<EvalResult>, EvalError> {
    if quotient.disjoint_components.len() < 2 {
        return Ok(None);
    }
    let comps = &quotient.disjoint_components;
    let mut out = initial.to_vec();
    let owner = stop_variable.and_then(|sv| {
        comps
            .iter()
            .enumerate()
            .find_map(|(i, c)| c.written_vars.contains(&sv).then_some((i, sv)))
    });
    let (actual_steps, first_zero, terminated) = if let Some((oi, sv)) = owner {
        let sv_local = comps[oi].orig_vars.iter().position(|&v| v == sv).unwrap();
        let r = eval_and_scatter(
            &comps[oi],
            initial,
            steps,
            Some(sv_local),
            budget,
            enable_dynamic,
            &mut out,
        )?;
        for (idx, c) in comps.iter().enumerate() {
            if idx != oi {
                eval_and_scatter(c, initial, &r.steps, None, budget, enable_dynamic, &mut out)?;
            }
        }
        (r.steps, r.first_zero, r.terminated)
    } else {
        for c in comps {
            eval_and_scatter(c, initial, steps, None, budget, enable_dynamic, &mut out)?;
        }
        (steps.clone(), StopResult::Never, false)
    };
    check_state_budget(&out, budget)?;
    Ok(Some(mk_res(out, actual_steps, first_zero, terminated)))
}

fn step_with_branch_sig(ops: &[CompactOp], state: &mut [Nat]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mix = |acc: &mut u64, v: u64| *acc = (*acc ^ v).wrapping_mul(0x0000_0100_0000_01b3);
    for (pc, op) in ops.iter().enumerate() {
        if !op
            .guard_slice()
            .iter()
            .all(|&g| !state[g as usize].is_zero())
        {
            mix(&mut h, (pc as u64) << 3);
            continue;
        }
        if !op.is_delta() {
            let amt = core::mem::take(&mut state[op.sources[0] as usize]);
            mix(
                &mut h,
                ((pc as u64) << 3) | if amt.is_zero() { 1 } else { 2 },
            );
            if !amt.is_zero() {
                for &t in op.target_slice() {
                    state[t as usize] = state[t as usize].add_ref(&amt);
                }
            }
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let br = match state[s0].cmp(&state[s1]) {
                core::cmp::Ordering::Less => 3u64,
                core::cmp::Ordering::Equal => 4,
                core::cmp::Ordering::Greater => 5,
            };
            mix(&mut h, ((pc as u64) << 3) | br);
            let amt = state[s0].min_ref(&state[s1]).clone();
            if !amt.is_zero() {
                state[s0] = state[s0].sub_checked(&amt).unwrap();
                state[s1] = state[s1].sub_checked(&amt).unwrap();
                for &t in op.target_slice() {
                    state[t as usize] = state[t as usize].add_ref(&amt);
                }
            }
        }
    }
    h
}

fn certify_periodic_block(
    ops: &[CompactOp],
    width: usize,
    samples: &[Vec<Nat>],
    (period, deg): (usize, usize),
    rem: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<(Nat, Vec<Nat>, bool)>, EvalError> {
    let Some(polys) = fit_newton_strided(samples, width, deg, period) else {
        return Ok(None);
    };
    let (m_cycles, rem_cycles) = ((deg + 1) as u64, rem.div_rem_u64(period as u64).0);
    if rem_cycles.is_zero() {
        return Ok(None);
    }
    let (mut sym, mut k_safe, mut valid_forever) =
        (polys.clone(), rem_cycles.add_u64(m_cycles), true);
    let mut sub_phases = Vec::with_capacity(period);
    for _ in 0..period {
        sub_phases.push(sym.clone());
        if !step_symbolic_pass(ops, &mut sym, &(), &mut k_safe, &mut valid_forever) {
            return Ok(None);
        }
    }
    if !polys
        .iter()
        .zip(sym.iter())
        .all(|(b, a)| &b.shift_one() == a)
    {
        return Ok(None);
    }
    let valid_up_to = k_safe.add_u64(1);
    let (mut sv_never, mut safe_k) = (
        valid_forever && stop_variable.is_some(),
        valid_up_to.clone(),
    );
    if let Some(sv) = stop_variable {
        for (j, phase) in sub_phases.iter().enumerate() {
            let lim = if j == 0 { &valid_up_to } else { &k_safe };
            match phase[sv].same_sign_horizon(lim) {
                Some(hp) => {
                    sv_never = false;
                    safe_k = safe_k.min_ref(&hp.add_u64(1)).clone();
                }
                None if !phase[sv].c[0].is_positive() => return Ok(None),
                None => {}
            }
        }
    }
    if safe_k <= Nat::from_u64(m_cycles) {
        return Ok(None);
    }
    let actual_cycles = safe_k
        .sub_u64_checked(m_cycles)
        .unwrap()
        .min_ref(&rem_cycles)
        .clone();
    if actual_cycles.is_zero() || (actual_cycles == Nat::ONE && actual_cycles < rem_cycles) {
        return Ok(None);
    }
    let target_k = actual_cycles.add_u64(m_cycles);
    let mut next_state = Vec::with_capacity(width);
    for p in &polys {
        let Some(nat) = p.eval(&target_k).to_nat() else {
            return Ok(None);
        };
        budget.check_value_bits(nat.bit_len())?;
        next_state.push(nat);
    }
    Ok(Some((
        actual_cycles.mul_ref(&Nat::from_u64(period as u64)),
        next_state,
        sv_never,
    )))
}

fn finish_at_horizon(
    ops: &[CompactOp],
    width: usize,
    state: Vec<Nat>,
    done: Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> EvalResult {
    let fz = match sv {
        Some(s) if try_prove_never_after_horizon(ops, width, &state, s, budget) => {
            StopResult::Never
        }
        Some(_) => StopResult::UpTo(done.clone()),
        None => StopResult::Never,
    };
    mk_res(state, done, fz, false)
}

/// Attempt exact evaluation via independent-component quotienting, directed SCC DAG / triangular
/// `core -> outer_d0` powering, OR certified multi-phase periodic blocks (`P in 1..=16`, degree `0..=2`).
pub fn try_eval_periodic_block(
    ops: &[CompactOp],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    plan: &PeriodicBlockPlan,
) -> Result<Option<EvalResult>, EvalError> {
    if steps.is_zero() {
        return Ok(None);
    }
    if let Some(res) = crate::l0::cone_unroll::try_eval_cone_unroll(
        ops,
        plan.width,
        initial,
        steps,
        stop_variable,
        budget,
    )? {
        return Ok(Some(res));
    }
    if let Some(res) = try_eval_quotient_components(
        &plan.quotient,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
    )? {
        return Ok(Some(res));
    }
    if let Some(res) = crate::l0::scc_dag::try_eval_scc_dag(
        ops,
        &plan.quotient,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
    )? {
        return Ok(Some(res));
    }
    try_eval_periodic_block_probe(
        ops,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
        plan,
    )
}

const MAX_ORBIT_SEEN: usize = 2048;

#[allow(clippy::too_many_arguments)]
fn try_close_orbit_seen(
    ops: &[CompactOp],
    width: usize,
    sink_vars: &[usize],
    t0_done: &Nat,
    st0: &[Nat],
    state: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<Option<EvalResult>, EvalError> {
    let Some(p_nat) = done.sub_checked(t0_done) else {
        return Ok(None);
    };
    if p_nat.is_zero() {
        return Ok(None);
    }
    let (q, r_nat) = rem.div_rem(&p_nat);
    if !q.is_zero() {
        for &s in sink_vars {
            let u_s = state[s]
                .sub_checked(&st0[s])
                .expect("passive sink must be non-decreasing");
            if !u_s.is_zero() {
                let inc = q.checked_mul_budget(&u_s, budget)?;
                state[s] = state[s].add_ref(&inc);
                budget.check_value_bits(state[s].bit_len())?;
            }
        }
        let skipped = q.mul_ref(&p_nat);
        *done = done.add_ref(&skipped);
        *rem = r_nat;
    }
    if rem.is_zero() {
        return Ok(Some(mk_res(
            state.to_vec(),
            done.clone(),
            StopResult::Never,
            false,
        )));
    }
    if let Some(r_steps) = rem.to_usize().filter(|&r| r <= 256) {
        for _ in 0..r_steps {
            step_ops_nat(ops, state);
            check_state_budget(state, budget)?;
            *done = done.add_u64(1);
            *rem = rem.sub_u64_checked(1).unwrap();
            if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
                return Ok(Some(stopped_res(state.to_vec(), done.clone())));
            }
        }
        return Ok(Some(mk_res(
            state.to_vec(),
            done.clone(),
            StopResult::Never,
            false,
        )));
    }
    let mut tail = eval_l0_collaborative_no_wave18(
        ops,
        width,
        state,
        rem,
        stop_variable,
        budget,
        enable_dynamic,
    )?;
    if !tail.terminated {
        tail.first_zero = StopResult::Never;
    }
    Ok(Some(offset_tail(done, tail)))
}

fn try_eval_periodic_block_probe(
    ops: &[CompactOp],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    plan: &PeriodicBlockPlan,
) -> Result<Option<EvalResult>, EvalError> {
    let width = plan.width;
    if stop_variable.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(stopped_res(initial.to_vec(), Nat::ZERO)));
    }
    let (core_vars, sink_vars, _) = crate::l0::cone_algebra::split_core_and_sinks(ops, width);
    let core_key = |st: &[Nat]| -> Vec<Nat> { core_vars.iter().map(|&v| st[v].clone()).collect() };

    let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let (mut jumps_done, mut any_progress) = (0usize, false);
    let mut orbit_seen: FxHashMap<Vec<Nat>, (Nat, Vec<Nat>)> = FxHashMap::default();
    orbit_seen.insert(core_key(&state), (Nat::ZERO, state.clone()));

    while !rem.is_zero() && jumps_done < MAX_MULTI_JUMPS {
        let probe_lim = rem
            .to_usize()
            .map_or(MAX_PROBE_STEPS, |r| r.min(MAX_PROBE_STEPS));
        let (mut history, mut sigs) = (
            Vec::with_capacity(probe_lim + 1),
            Vec::with_capacity(probe_lim),
        );
        let mut seen: FxHashMap<Vec<Nat>, usize> = FxHashMap::default();
        history.push(state.clone());
        seen.insert(core_key(&state), 0);

        let mut jumped = false;
        for step_i in 1..=probe_lim {
            sigs.push(step_with_branch_sig(ops, &mut state));
            check_state_budget(&state, budget)?;
            (done, rem) = (done.add_u64(1), rem.sub_u64_checked(1).unwrap());
            if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
                return Ok(Some(stopped_res(state, done)));
            }
            if rem.is_zero() {
                return Ok(Some(finish_at_horizon(
                    ops,
                    width,
                    state,
                    done,
                    stop_variable,
                    budget,
                )));
            }
            let ck = core_key(&state);
            if let Some(&t0) = seen.get(&ck) {
                let p = (step_i - t0) as u64;
                let (q, r_u64) = rem.div_rem_u64(p);
                let mut out = history[t0 + r_u64 as usize].clone();
                if !sink_vars.is_empty() {
                    let q_plus_1 = q.add_u64(1);
                    for &s in &sink_vars {
                        let u_s = state[s]
                            .sub_checked(&history[t0][s])
                            .expect("passive sink must be non-decreasing");
                        if !u_s.is_zero() {
                            let inc = q_plus_1.checked_mul_budget(&u_s, budget)?;
                            out[s] = out[s].add_ref(&inc);
                            budget.check_value_bits(out[s].bit_len())?;
                        }
                    }
                }
                return Ok(Some(mk_res(
                    out,
                    done.add_ref(&rem),
                    StopResult::Never,
                    false,
                )));
            }
            if let Some((t0_done, st0)) = orbit_seen.get(&ck) {
                if let Some(res) = try_close_orbit_seen(
                    ops,
                    width,
                    &sink_vars,
                    t0_done,
                    st0,
                    &mut state,
                    &mut done,
                    &mut rem,
                    stop_variable,
                    budget,
                    enable_dynamic,
                )? {
                    return Ok(Some(res));
                }
            } else if orbit_seen.len() < MAX_ORBIT_SEEN {
                orbit_seen.insert(ck.clone(), (done.clone(), state.clone()));
            }
            seen.insert(ck, step_i);
            history.push(state.clone());

            'scan: for p in 1..=plan.max_period.min(step_i / 2) {
                if sigs[step_i - p..step_i] != sigs[step_i - 2 * p..step_i - p] {
                    continue;
                }
                for deg in [1usize, 2] {
                    let need = (deg + 1) * p;
                    if step_i < need
                        || (deg == 2
                            && sigs[step_i - 2 * p..step_i - p]
                                != sigs[step_i - 3 * p..step_i - 2 * p])
                    {
                        continue;
                    }
                    if let Some((j_steps, next_st, sv_never)) = certify_periodic_block(
                        ops,
                        width,
                        &history[step_i - need..=step_i],
                        (p, deg),
                        &rem,
                        stop_variable,
                        budget,
                    )? {
                        state = next_st;
                        done = done.add_ref(&j_steps);
                        rem = rem.sub_checked(&j_steps).unwrap();
                        if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
                            return Ok(Some(stopped_res(state, done)));
                        }
                        if sv_never && rem < Nat::from_u64(p as u64) {
                            while !rem.is_zero() {
                                step_ops_nat(ops, &mut state);
                                check_state_budget(&state, budget)?;
                                (done, rem) = (done.add_u64(1), rem.sub_u64_checked(1).unwrap());
                                if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
                                    return Ok(Some(stopped_res(state, done)));
                                }
                            }
                            return Ok(Some(mk_res(state, done, StopResult::Never, false)));
                        }
                        if rem.is_zero() {
                            let fz = if stop_variable.is_none() || sv_never {
                                StopResult::Never
                            } else {
                                StopResult::UpTo(done.clone())
                            };
                            return Ok(Some(mk_res(state, done, fz, false)));
                        }
                        let jck = core_key(&state);
                        if let Some((t0_done, st0)) = orbit_seen.get(&jck) {
                            if let Some(res) = try_close_orbit_seen(
                                ops,
                                width,
                                &sink_vars,
                                t0_done,
                                st0,
                                &mut state,
                                &mut done,
                                &mut rem,
                                stop_variable,
                                budget,
                                enable_dynamic,
                            )? {
                                return Ok(Some(res));
                            }
                        } else if orbit_seen.len() < MAX_ORBIT_SEEN {
                            orbit_seen.insert(jck, (done.clone(), state.clone()));
                        }
                        (jumps_done, any_progress, jumped) = (jumps_done + 1, true, true);
                        break 'scan;
                    }
                }
            }
            if jumped {
                break;
            }
        }
        if !jumped {
            break;
        }
    }

    if any_progress && !rem.is_zero() {
        let tail = eval_l0_collaborative_no_wave18(
            ops,
            width,
            &state,
            &rem,
            stop_variable,
            budget,
            enable_dynamic,
        )?;
        return Ok(Some(offset_tail(&done, tail)));
    }
    Ok(None)
}

/// Cached-plan Wave 18/21 L0 dispatch (quotient, directed SCC DAG, grading, periodic blocks).
/// Callers are expected to have already attempted `try_eval_cone_unroll`.
#[allow(clippy::too_many_arguments)]
pub fn try_eval_wave18_with_plan(
    ops: &[CompactOp],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    pb_plan: &PeriodicBlockPlan,
    grading: Option<&crate::l0::grading::GradingPlan>,
) -> Result<Option<EvalResult>, EvalError> {
    if steps.is_zero() {
        return Ok(None);
    }
    if let Some(res) = try_eval_quotient_components(
        &pb_plan.quotient,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
    )? {
        return Ok(Some(res));
    }
    if let Some(res) = crate::l0::scc_dag::try_eval_scc_dag(
        ops,
        &pb_plan.quotient,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
    )? {
        return Ok(Some(res));
    }
    if let Some(gplan) = grading {
        if let Some(res) = try_eval_graded(
            ops,
            initial,
            steps,
            stop_variable,
            budget,
            enable_dynamic,
            gplan,
        )? {
            return Ok(Some(res));
        }
    }
    if enable_dynamic && *steps > Nat::from_u64(16) {
        return try_eval_periodic_block_probe(
            ops,
            initial,
            steps,
            stop_variable,
            budget,
            enable_dynamic,
            pb_plan,
        );
    }
    Ok(None)
}

/// Combined Wave 18/21 L0 dispatch: `(delta_core, outer_d0_mask)` quotient factoring,
/// directed SCC condensation DAG, exact rational grading + `kerFace` peeling, and periodic blocks.
/// Callers are expected to have already attempted `try_eval_cone_unroll`.
pub(crate) fn try_eval_wave18_l0(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<Option<EvalResult>, EvalError> {
    if steps.is_zero() {
        return Ok(None);
    }
    let pb_plan = compile_periodic_block_plan(ops, width);
    let grading = compile_grading_plan(ops, width);
    try_eval_wave18_with_plan(
        ops,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
        &pb_plan,
        grading.as_ref(),
    )
}
