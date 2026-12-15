use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::decompose::strip_readonly_guards;
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::{GuardFlowPlan, MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::positive_fir::{
    add_deb_mul, ceil_div_nat, ceil_log_nat, try_shortcut_reservoir_step, ReservoirShortcutOutcome,
};
use crate::l0::resources::{
    eval_doubling_jump, eval_l0_component, eval_pure_d0, m_mat_dot, mk_res, offset_tail,
    op_can_fire, reachable_from_state, row_mul_mat_acc, stopped_res,
};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_PHASE_TRACE: usize = 512;
fn n64(v: usize) -> Nat {
    Nat::from_u64(v as u64)
}
fn sub1(x: &Nat) -> Nat {
    x.sub_u64_checked(1).unwrap()
}
fn sub_v(v: &[Nat], idx: &[usize]) -> Vec<Nat> {
    idx.iter().map(|&i| v[i].clone()).collect()
}

#[derive(Clone, Debug)]
struct CycleRate(Vec<Nat>, Vec<Nat>, Nat, Nat);

impl CycleRate {
    fn recognize(m: &NatMatrix, b: &[Nat], u: &[Nat], budget: &BitBudget) -> Option<Self> {
        let cap = m.rows.saturating_mul(4).clamp(16, 64);
        let (mut rows, mut debs) = (vec![b.to_vec()], vec![m_mat_dot(b, u, budget).ok()?]);
        for t in 1..=cap {
            let next = row_mul_mat_acc(&rows[t - 1], m, false, budget).ok()?;
            if next.iter().all(Nat::is_zero) {
                return Some(Self(debs, vec![], Nat::ZERO, Nat::ZERO));
            }
            for (p, prev) in rows.iter().enumerate() {
                let Some((i, pv)) = prev.iter().enumerate().find(|(_, v)| !v.is_zero()) else {
                    continue;
                };
                let (q, rem) = next[i].div_rem(pv);
                if rem.is_zero()
                    && !q.is_zero()
                    && prev.iter().zip(&next).all(|(x, y)| q.mul_ref(x) == *y)
                {
                    let cyc = debs[p..].to_vec();
                    let cs = cyc.iter().fold(Nat::ZERO, |a, c| a.add_ref(c));
                    return Some(Self(debs[..p].to_vec(), cyc, cs, q));
                }
            }
            debs.push(m_mat_dot(&next, u, budget).ok()?);
            rows.push(next);
        }
        None
    }

    fn cum_debit(&self, count: &Nat, cap: &Nat, b: &BitBudget) -> Result<Nat, EvalError> {
        if count.is_zero() || cap.is_zero() {
            return Ok(Nat::ZERO);
        }
        let mut tot = Nat::ZERO;
        let pn = count.to_usize().unwrap_or(self.0.len()).min(self.0.len());
        for d in &self.0[..pn] {
            tot = tot.add_ref(d).min_ref(cap).clone();
            if &tot == cap {
                return Ok(cap.clone());
            }
        }
        let rk = count
            .sub_u64_checked(self.0.len() as u64)
            .unwrap_or(Nat::ZERO);
        if rk.is_zero() || self.1.is_empty() || self.2.is_zero() {
            return Ok(tot);
        }
        let (m, rem) = rk.div_rem_u64(self.1.len() as u64);
        let qm = if self.3.is_one() {
            let s = m.checked_mul_budget(&self.2, b)?;
            tot = tot.add_ref(&s).min_ref(cap).clone();
            Nat::ONE
        } else {
            let (qm1, need) = (sub1(&self.3), cap.sub_checked(&tot).unwrap_or(Nat::ZERO));
            let lim = ceil_div_nat(&need, &self.2).mul_ref(&qm1).add_u64(1);
            if !m.is_zero() && m >= ceil_log_nat(&self.3, &lim) {
                return Ok(cap.clone());
            }
            let (mut qb, ex) = (*b, self.3.bit_len() + 2);
            qb.max_value_bits = qb.max_value_bits.map(|mb| mb.max(cap.bit_len()) + ex);
            let qm = self.3.pow_nat_budget(&m, &qb)?;
            let gs = self.2.mul_ref(&sub1(&qm)).div_rem(&qm1).0;
            tot = tot.add_ref(&gs).min_ref(cap).clone();
            qm
        };
        if &tot < cap && rem > 0 {
            let tl = self.1[..rem as usize]
                .iter()
                .fold(Nat::ZERO, |a, x| a.add_ref(x));
            tot = tot
                .add_ref(&qm.checked_mul_budget(&tl, b)?)
                .min_ref(cap)
                .clone();
        }
        b.check_value_bits(tot.bit_len())?;
        Ok(tot)
    }

    fn first_crossing(&self, fuel: &Nat, limit: &Nat) -> Option<Nat> {
        let ub = BitBudget::unbounded();
        let hit = |k: &Nat| &self.cum_debit(k, fuel, &ub).unwrap() >= fuel;
        if fuel.is_zero() || limit.is_zero() || !hit(limit) {
            return None;
        }
        let (mut lo, mut hi) = (Nat::ZERO, Nat::ONE);
        while &hi < limit && !hit(&hi) {
            (lo, hi) = (hi.clone(), hi.mul_ref(&Nat::from_u64(2)).min(limit.clone()));
        }
        while lo.add_u64(1) < hi {
            let mid = lo.add_ref(&hi).div_rem_u64(2).0;
            if hit(&mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        Some(hi)
    }
}

/// Cycle mean-rate / periodic geometric debit shortcut alongside `positive_fir.rs`.
#[allow(clippy::too_many_arguments)]
pub fn try_cycle_mean_rate_step(
    m: &NatMatrix,
    dr: &[Vec<Nat>],
    u: &[Nat],
    av: &[Nat],
    md: &[Nat],
    rem: &Nat,
    sv: Option<&Nat>,
    b: &BitBudget,
) -> Result<Option<ReservoirShortcutOutcome>, EvalError> {
    if rem.is_zero() || dr.is_empty() {
        return Ok(None);
    }
    let live = live_indices(m, u);
    if live.is_empty() || b.check_matrix_dims(live.len(), live.len()).is_err() {
        return Ok(None);
    }
    let (ml, ul) = (m.submatrix(&live), sub_v(u, &live));
    let mut kinds = Vec::with_capacity(dr.len());
    for r in dr {
        let Some(k) = CycleRate::recognize(&ml, &sub_v(r, &live), &ul, b) else {
            return Ok(None);
        };
        kinds.push(k);
    }
    if let Some(t) = sv {
        let mut debs = Vec::with_capacity(kinds.len());
        for (r, k) in kinds.iter().enumerate() {
            debs.push(k.cum_debit(t, &md[r].add_u64(1), b)?);
        }
        if debs.iter().zip(md).all(|(d, x)| d <= x) {
            let (next_u, next_debits, steps) = (m.apply_power(u, t, b)?, debs, t.clone());
            return Ok(Some(ReservoirShortcutOutcome::Stopped {
                next_u,
                next_debits,
                steps,
            }));
        }
    }
    let (mut steps, lim) = (rem.clone(), rem.add_u64(1));
    for (r, k) in kinds.iter().enumerate() {
        if let Some(kc) = k.first_crossing(&av[r].add_u64(1), &lim) {
            steps = steps.min(sub1(&kc));
        }
    }
    let mut debits = Vec::with_capacity(kinds.len());
    for (r, k) in kinds.iter().enumerate() {
        debits.push(k.cum_debit(&steps, &av[r].add_u64(1), b)?);
    }
    let next_u = if steps.is_zero() {
        u.to_vec()
    } else {
        m.apply_power(u, &steps, b)?
    };
    Ok(Some(ReservoirShortcutOutcome::Jumped {
        next_u,
        debits,
        steps,
    }))
}

fn live_indices(m: &NatMatrix, u: &[Nat]) -> Vec<usize> {
    let (w, mut chg) = (m.rows, true);
    let mut live: Vec<bool> = u.iter().map(|v| !v.is_zero()).collect();
    while core::mem::take(&mut chg) {
        for c in 0..w {
            for r in 0..w {
                if live[c] && !live[r] && !m.get(r, c).is_zero() {
                    (live[r], chg) = (true, true);
                }
            }
        }
    }
    (0..w).filter(|&i| live[i]).collect()
}

/// Remove instructions guaranteed dead at their intra-pass cut on every pass.
#[must_use]
pub fn strip_intrapass_dead(ops: &[CompactOp], width: usize) -> Vec<CompactOp> {
    let (mut dead, mut out) = (vec![false; width], Vec::with_capacity(ops.len()));
    for &op in ops {
        if op.src_slice().iter().any(|&s| dead[s as usize])
            || op.guard_slice().iter().any(|&g| dead[g as usize])
        {
            continue;
        }
        out.push(op);
        if !op.is_delta() && op.nguard == 0 {
            let s = op.sources[0];
            dead[s as usize] = !op.target_slice().contains(&s);
        }
        op.target_slice()
            .iter()
            .for_each(|&t| dead[t as usize] = false);
    }
    out
}

/// Evaluate `ResourceLoop` with `GuardFlowPlan` over non-reservoir `u_vars`.
#[allow(clippy::too_many_arguments)]
pub fn try_eval_guarded_reservoir(
    ops: &[CompactOp],
    width: usize,
    finite_sources: &[u32],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<Option<EvalResult>, EvalError> {
    if steps.is_zero() || width == 0 || finite_sources.is_empty() {
        return Ok(None);
    }
    if stop_variable.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(stopped_res(initial.to_vec(), Nat::ZERO)));
    }
    let mut ops1 = strip_intrapass_dead(ops, width);
    let pos0 = reachable_from_state(&ops1, initial);
    ops1.retain(|op| op_can_fire(op, &pos0));
    let (clean, _) = strip_readonly_guards(&ops1, width);
    if clean.is_empty() {
        let res = mk_res(initial.to_vec(), steps.clone(), StopResult::Never, false);
        return Ok(Some(res));
    }
    if !clean.iter().any(CompactOp::is_delta) {
        let (sv, b) = (stop_variable, budget);
        return Ok(Some(eval_pure_d0(&clean, width, initial, steps, sv, b)?));
    }
    let mut is_res = vec![false; width];
    for &f in finite_sources {
        is_res[f as usize] = true;
    }
    for op in &clean {
        for &t in op.target_slice() {
            is_res[t as usize] = false;
        }
        if !op.is_delta() {
            is_res[op.sources[0] as usize] = false;
        }
    }
    let res_vars: Vec<usize> = (0..width).filter(|&v| is_res[v]).collect();
    let same = |op: &CompactOp| is_res[op.sources[0] as usize] == is_res[op.sources[1] as usize];
    if res_vars.is_empty() || clean.iter().filter(|op| op.is_delta()).any(same) {
        return Ok(None);
    }
    let rpos = |v: u32| res_vars.iter().position(|&rv| rv == v as usize);
    let (mut fg, mut u_ops) = (vec![false; res_vars.len()], Vec::with_capacity(clean.len()));
    for op in &clean {
        let mut ug: SmallVec<[u32; 4]> = SmallVec::new();
        for &g in op.guard_slice() {
            if let Some(r) = rpos(g) {
                if initial[g as usize].is_zero() {
                    return Ok(None);
                }
                fg[r] = true;
            } else {
                ug.push(g);
            }
        }
        let (s0, s1) = (op.sources[0], op.sources.get(1).copied().unwrap_or(0));
        let (u_src, dr) = match (op.is_delta(), is_res[s0 as usize]) {
            (false, _) => (s0, None),
            (true, true) => (s1, rpos(s0)),
            (true, false) => (s0, rpos(s1)),
        };
        u_ops.push((CompactOp::from_slices(&[u_src], &ug, op.target_slice()), dr));
    }
    let gf = GuardFlowPlan::new(u_ops.iter().map(|(o, _)| *o).collect(), width);
    Runner {
        ops: &clean,
        width,
        res_vars: &res_vars,
        fg: &fg,
        u_ops: &u_ops,
        sv: stop_variable,
        budget,
        gf,
        faces: FxHashMap::default(),
        state: initial.to_vec(),
        done: Nat::ZERO,
        rem: steps.clone(),
        proven_never: false,
    }
    .run(enable_dynamic)
}

struct Blk(NatMatrix, Vec<Vec<Nat>>, Vec<NatMatrix>, usize);

struct Runner<'a> {
    ops: &'a [CompactOp],
    width: usize,
    res_vars: &'a [usize],
    fg: &'a [bool],
    u_ops: &'a [(CompactOp, Option<usize>)],
    sv: Option<usize>,
    budget: &'a BitBudget,
    gf: GuardFlowPlan,
    faces: FxHashMap<MaskKey, (Arc<NatMatrix>, Vec<Vec<Nat>>)>,
    state: Vec<Nat>,
    done: Nat,
    rem: Nat,
    proven_never: bool,
}

fn any_debit_can_fire(u_ops: &[(CompactOp, Option<usize>)], width: usize, entry: &MaskKey) -> bool {
    if width <= 64 {
        let mut pos = entry.words[0];
        for &(op, deb_r) in u_ops {
            if !op.guard_slice().iter().all(|&g| ((pos >> g) & 1) != 0) {
                continue;
            }
            let s = op.sources[0];
            if ((pos >> s) & 1) != 0 {
                if deb_r.is_some() {
                    return true;
                }
                pos &= !(1u64 << s);
                op.target_slice().iter().for_each(|&t| pos |= 1u64 << t);
            }
        }
        return false;
    }
    let mut pos: SmallVec<[bool; 64]> = (0..width).map(|i| entry.test(i)).collect();
    for &(op, deb_r) in u_ops {
        if !op.guard_slice().iter().all(|&g| pos[g as usize]) {
            continue;
        }
        let s = op.sources[0] as usize;
        if pos[s] {
            if deb_r.is_some() {
                return true;
            }
            pos[s] = false;
            op.target_slice()
                .iter()
                .for_each(|&t| pos[t as usize] = true);
        }
    }
    false
}

fn push_min_conj<A: smallvec::Array<Item = u64>>(
    out: &mut SmallVec<A>,
    m: u64,
    cap: usize,
) -> bool {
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

fn debit_trigger_cone(
    u_ops: &[(CompactOp, Option<usize>)],
    width: usize,
) -> Vec<(CompactOp, Option<usize>)> {
    let mut needed: SmallVec<[bool; 64]> = smallvec::smallvec![false; width];
    let mut cone = Vec::new();
    for &(op, deb_r) in u_ops.iter().rev() {
        let tgt_need = op.target_slice().iter().any(|&t| needed[t as usize]);
        let keep = deb_r.is_some() || tgt_need || needed[op.sources[0] as usize];
        if keep {
            if deb_r.is_some() || tgt_need {
                needed[op.sources[0] as usize] = true;
            }
            op.guard_slice()
                .iter()
                .for_each(|&g| needed[g as usize] = true);
            cone.push((op, deb_r));
        }
    }
    cone.reverse();
    cone
}

fn extract_debit_triggers(
    u_ops: &[(CompactOp, Option<usize>)],
    width: usize,
) -> Option<SmallVec<[u64; 8]>> {
    if width > 64 {
        return None;
    }
    let cone = debit_trigger_cone(u_ops, width);
    if cone.len() > 24 {
        return None;
    }
    let mut dnf: Vec<Option<SmallVec<[u64; 4]>>> = (0..width)
        .map(|v| Some(smallvec::smallvec![1u64 << v]))
        .collect();
    let mut triggers: SmallVec<[u64; 8]> = SmallVec::new();
    for &(op, deb_r) in &cone {
        let mut g_dnf: SmallVec<[u64; 4]> = smallvec::smallvec![0u64];
        for &g in op.guard_slice() {
            let rhs = dnf[g as usize].as_deref()?;
            let mut next = SmallVec::new();
            for &a in &g_dnf {
                for &b in rhs {
                    if !push_min_conj(&mut next, a | b, 4) {
                        return None;
                    }
                }
            }
            g_dnf = next;
        }
        let s = op.sources[0] as usize;
        let s_dnf = dnf[s].as_deref()?;
        let mut fire: SmallVec<[u64; 4]> = SmallVec::new();
        for &a in &g_dnf {
            for &b in s_dnf {
                if !push_min_conj(&mut fire, a | b, 4) {
                    return None;
                }
            }
        }
        if deb_r.is_some() {
            for &m in &fire {
                if !push_min_conj(&mut triggers, m, 8) {
                    return None;
                }
            }
        } else {
            dnf[s] = (op.nguard == 0).then(SmallVec::new);
            for &t in op.target_slice() {
                let mut merged = SmallVec::from_slice(dnf[t as usize].as_deref()?);
                for &m in &fire {
                    if !push_min_conj(&mut merged, m, 4) {
                        return None;
                    }
                }
                dnf[t as usize] = Some(merged);
            }
        }
    }
    Some(triggers)
}

impl<'a> Runner<'a> {
    fn try_supercycle_leap(
        &mut self,
        prev_u: &[Nat],
        prev_st: &[Nat],
        prev_done: &Nat,
        u_s: &[Nat],
    ) -> bool {
        if u_s != prev_u {
            return false;
        }
        let cyc_steps = self.done.sub_checked(prev_done).unwrap_or(Nat::ZERO);
        if cyc_steps.is_zero() {
            return false;
        }
        let mut debs = Vec::with_capacity(self.res_vars.len());
        for &r in self.res_vars {
            let Some(d) = prev_st[r].sub_checked(&self.state[r]) else {
                return false;
            };
            debs.push(d);
        }
        let full_rem = self.rem.div_rem(&cyc_steps).0;
        if full_rem.is_zero() {
            return false;
        }
        let mut q = full_rem.clone();
        let mut all_zero_deb = true;
        for (i, &r) in self.res_vars.iter().enumerate() {
            if !debs[i].is_zero() {
                all_zero_deb = false;
                let avail = sub1(&self.state[r]);
                q = q.min(avail.div_rem(&debs[i]).0);
            }
        }
        if q.is_zero() {
            return false;
        }
        for (i, &r) in self.res_vars.iter().enumerate() {
            if !debs[i].is_zero() {
                self.state[r].sub_assign_ref(&q.mul_ref(&debs[i]));
            }
        }
        let jump_steps = q.mul_ref(&cyc_steps);
        self.done = self.done.add_ref(&jump_steps);
        self.rem = self.rem.sub_checked(&jump_steps).unwrap();
        if all_zero_deb && q == full_rem {
            self.proven_never = true;
        }
        true
    }

    fn run(&mut self, dyn_en: bool) -> Result<Option<EvalResult>, EvalError> {
        let debit_triggers = extract_debit_triggers(self.u_ops, self.width);
        let mut stalls = 0usize;
        let mut last_wake: Option<(MaskKey, Vec<Nat>, Vec<Nat>, Nat)> = None;
        while !self.rem.is_zero() && self.res_vars.iter().all(|&r| !self.state[r].is_zero()) {
            let mut u_s = self.state.clone();
            self.res_vars.iter().for_each(|&r| u_s[r] = Nat::ZERO);
            let cm = MaskKey::from_state(&u_s);
            // Jump arbitrary-length dormant pre-periods via GuardFlowPlan + CRT when no debit fires.
            if !any_debit_can_fire(self.u_ops, self.width, &cm) {
                let sv_u = self.sv.filter(|sv| !self.res_vars.contains(sv));
                let mut pred_res = if let Some(ref conj) = debit_triggers {
                    self.gf
                        .evaluate_until_conjunctions(&u_s, &self.rem, sv_u, self.budget, conj)?
                } else {
                    let (u_ops, w) = (self.u_ops, self.width);
                    self.gf
                        .evaluate_until_predicate(&u_s, &self.rem, sv_u, self.budget, |m| {
                            any_debit_can_fire(u_ops, w, m)
                        })?
                };
                for &r in self.res_vars {
                    pred_res.eval.values[r] = self.state[r].clone();
                }
                self.state = pred_res.eval.values;
                self.done = self.done.add_ref(&pred_res.eval.steps);
                self.rem = self.rem.sub_checked(&pred_res.eval.steps).unwrap();
                if pred_res.eval.terminated {
                    return Ok(Some(stopped_res(self.state.clone(), self.done.clone())));
                }
                if !pred_res.triggered {
                    if self.sv.is_none()
                        || self.sv.is_some_and(|sv| self.res_vars.contains(&sv))
                        || pred_res.eval.first_zero == StopResult::Never
                    {
                        self.proven_never = true;
                    }
                    if self.rem.is_zero() {
                        break;
                    }
                }
                stalls = 0;
                continue;
            }
            // If we returned to the exact same wakeup state after a dormant+active super-cycle,
            // execute an O(1) constant-debit division leap across all full super-cycles!
            if let Some((ref wm, ref pu, ref pst, ref pd)) = last_wake {
                if wm == &cm && self.try_supercycle_leap(pu, pst, pd, &u_s) {
                    last_wake = None;
                    stalls = 0;
                    continue;
                }
            }
            let lim = self
                .rem
                .to_usize()
                .unwrap_or(MAX_PHASE_TRACE)
                .min(MAX_PHASE_TRACE);
            let (mut trace, mut seen, mut cur, mut cs) =
                (vec![], FxHashMap::default(), cm.clone(), None);
            for step in 0..lim {
                if let Some(&idx) = seen.get(&cur) {
                    cs = Some(idx);
                    break;
                }
                let fk = cur.bit_and(&self.gf.relevant_mask);
                self.gf.compile_face_support(&fk);
                let next = self.gf.face_support(&fk).step(&cur);
                seen.insert(cur.clone(), step);
                trace.push(fk);
                cur = next;
            }
            cs = cs.or_else(|| seen.get(&cur).copied());
            if cs.is_none() || cs.is_some_and(|c| c > 0) {
                if let Some(c) = cs {
                    if let Some(res) = self.step_lit(c)? {
                        return Ok(Some(res));
                    }
                    stalls = 0;
                } else {
                    last_wake = Some((cm.clone(), u_s, self.state.clone(), self.done.clone()));
                    if let Some(res) = self.step_lit(1)? {
                        return Ok(Some(res));
                    }
                    let mut u_next = self.state.clone();
                    self.res_vars.iter().for_each(|&r| u_next[r] = Nat::ZERO);
                    if !any_debit_can_fire(self.u_ops, self.width, &MaskKey::from_state(&u_next)) {
                        stalls = 0;
                        continue;
                    }
                    if let Some(res) = self.step_lit(trace.len().min(63))? {
                        return Ok(Some(res));
                    }
                    stalls += 1;
                }
                if stalls > 8 {
                    return Ok(None);
                }
                continue;
            }
            let Some(blk) = self.build_block(&trace)? else {
                return Ok(None);
            };
            if let Some(res) = self.exec_block(&blk, &u_s, &cm)? {
                return Ok(Some(res));
            }
            stalls = 0;
        }
        if !self.rem.is_zero() {
            let zr =
                |v: u32| self.res_vars.contains(&(v as usize)) && self.state[v as usize].is_zero();
            let mut live = self.ops.to_vec();
            live.retain(|o| {
                !o.src_slice().iter().copied().any(zr) && !o.guard_slice().iter().copied().any(zr)
            });
            let (w, st, r, sv, b) = (self.width, &self.state, &self.rem, self.sv, self.budget);
            let t = eval_l0_component(&live, w, st, r, sv, b, dyn_en)?;
            return Ok(Some(offset_tail(&self.done, t)));
        }
        let nev = self.proven_never
            || self.sv.is_none_or(|sv| {
                try_prove_never_after_horizon(self.ops, self.width, &self.state, sv, self.budget)
            });
        let (fz, st) = (
            if nev {
                StopResult::Never
            } else {
                StopResult::UpTo(self.done.clone())
            },
            core::mem::take(&mut self.state),
        );
        Ok(Some(mk_res(st, self.done.clone(), fz, false)))
    }

    fn face(&mut self, fk: &MaskKey) -> (Arc<NatMatrix>, Vec<Vec<Nat>>) {
        if let Some(e) = self.faces.get(fk) {
            return (Arc::clone(&e.0), e.1.clone());
        }
        let w = self.width;
        let mut pos: SmallVec<[bool; 64]> = (0..w).map(|i| fk.test(i)).collect();
        let mut rows = vec![Nat::ZERO; w * w];
        (0..w).for_each(|i| rows[i * w + i] = Nat::ONE);
        let mut debits = vec![vec![Nat::ZERO; w]; self.res_vars.len()];
        for &(op, deb_r) in self.u_ops {
            if !op.guard_slice().iter().all(|&g| pos[g as usize]) {
                continue;
            }
            let s = op.sources[0] as usize;
            if core::mem::replace(&mut pos[s], false) {
                for &d in op.target_slice() {
                    pos[d as usize] = true;
                }
            }
            let sr = rows[s * w..(s + 1) * w].to_vec();
            rows[s * w..(s + 1) * w].fill(Nat::ZERO);
            for (c, v) in sr.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
                if let Some(r) = deb_r {
                    debits[r][c].add_assign_owned(v);
                }
                for &d in op.target_slice() {
                    rows[(d as usize) * w + c].add_assign_owned(v);
                }
            }
        }
        let mat = Arc::new(NatMatrix::from_dense(w, w, rows));
        self.faces.insert(fk.clone(), (mat.clone(), debits.clone()));
        (mat, debits)
    }

    fn build_block(&mut self, trace: &[MaskKey]) -> Result<Option<Blk>, EvalError> {
        if trace.iter().all(|fk| fk == &trace[0]) {
            let (m, d) = self.face(&trace[0]);
            return Ok(Some(Blk((*m).clone(), d, vec![], 1)));
        }
        let w = self.width;
        if self.budget.check_matrix_dims(w, w).is_err() {
            return Ok(None);
        }
        let (m0, mut d) = self.face(&trace[0]);
        let (mut m, mut p) = ((*m0).clone(), Vec::with_capacity(trace.len() - 1));
        for fk in &trace[1..] {
            p.push(m.clone());
            let (mi, di) = self.face(fk);
            if add_deb_mul(&mut d, &di, &m, None, self.budget).is_err() {
                return Ok(None);
            }
            match mi.mul_mat(&m, self.budget) {
                Ok(nm) => m = nm,
                Err(EvalError::Budget(_)) => return Ok(None),
                Err(e) => return Err(e),
            }
        }
        Ok(Some(Blk(m, d, p, trace.len())))
    }

    fn verify_cycle(
        &self,
        u: &[Nat],
        cm: &MaskKey,
        b: &Blk,
        av: &[Nat],
    ) -> Result<bool, EvalError> {
        if self.rem < n64(b.3) {
            return Ok(true);
        }
        let mut deb = Vec::with_capacity(b.1.len());
        for r in &b.1 {
            let Ok(v) = m_mat_dot(r, u, self.budget) else {
                return Ok(false);
            };
            deb.push(v);
        }
        if deb.iter().zip(av).any(|(x, a)| x > a) {
            return Ok(true);
        }
        let Ok(eu) = b.0.mul_vec(u, self.budget) else {
            return Ok(false);
        };
        let (nm, rel) = (MaskKey::from_state(&eu), &self.gf.relevant_mask);
        if (b.3 > 1 && &nm != cm) || (b.3 == 1 && nm.bit_and(rel) != cm.bit_and(rel)) {
            return Ok(false);
        }
        let mut chk = self.state.clone();
        for _ in 0..b.3 {
            step_ops_nat(self.ops, &mut chk);
            check_state_budget(&chk, self.budget)?;
        }
        let u_ok = (0..self.width).all(|i| self.res_vars.contains(&i) || chk[i] == eu[i]);
        let r_ok = (0..self.res_vars.len()).all(|r| {
            self.state[self.res_vars[r]].sub_checked(&deb[r]).as_ref()
                == Some(&chk[self.res_vars[r]])
        });
        Ok(u_ok && r_ok)
    }

    fn exec_block(
        &mut self,
        b: &Blk,
        u: &[Nat],
        cm: &MaskKey,
    ) -> Result<Option<EvalResult>, EvalError> {
        let (mut av, mut md) = (vec![], vec![]);
        for (r, &f) in self.res_vars.iter().enumerate() {
            let s = &self.state[f];
            let a = if self.sv == Some(f) || self.fg[r] {
                sub1(s)
            } else {
                s.clone()
            };
            md.push(if self.fg[r] { a.clone() } else { s.clone() });
            av.push(a);
        }
        if !self.verify_cycle(u, cm, b, &av)? {
            return Ok(None);
        }
        let full = self.rem.div_rem_u64(b.3 as u64).0;
        if full.is_zero() {
            return self.step_lit(self.rem.to_usize().unwrap_or(b.3).min(b.3));
        }
        let (sv_hit, sv_nev) = self.sv_orbit(b, cm, &full);
        let (eff_lim, sv_b) = match &sv_hit {
            Some((kh, off)) => (kh.min_ref(&full).clone(), (*off == 0).then(|| kh.clone())),
            None => (full.clone(), None),
        };
        let live = live_indices(&b.0, u);
        let ok_dim = self
            .budget
            .check_matrix_dims(live.len(), live.len())
            .is_ok();
        let res = if eff_lim.is_zero() {
            None
        } else if live.is_empty() {
            Some((
                sv_b.is_some(),
                vec![],
                vec![Nat::ZERO; self.res_vars.len()],
                eff_lim,
            ))
        } else {
            let (ml, ul) = (b.0.submatrix(&live), sub_v(u, &live));
            let bl: Vec<Vec<Nat>> = b.1.iter().map(|r| sub_v(r, &live)).collect();
            let shortcut = match try_shortcut_reservoir_step(
                &ml,
                &bl,
                &ul,
                &av,
                &md,
                &eff_lim,
                sv_b.as_ref(),
                self.budget,
            )? {
                Some(o) => Some(o),
                None => try_cycle_mean_rate_step(
                    &ml,
                    &bl,
                    &ul,
                    &av,
                    &md,
                    &eff_lim,
                    sv_b.as_ref(),
                    self.budget,
                )?,
            };
            match shortcut {
                Some(ReservoirShortcutOutcome::Stopped {
                    next_u,
                    next_debits,
                    steps,
                }) => Some((true, next_u, next_debits, steps)),
                Some(ReservoirShortcutOutcome::Jumped {
                    next_u,
                    debits,
                    steps,
                }) if !steps.is_zero() => Some((false, next_u, debits, steps)),
                Some(ReservoirShortcutOutcome::Jumped { .. }) => None,
                None if ok_dim => {
                    let od: Vec<Nat> = bl
                        .iter()
                        .map(|r| m_mat_dot(r, &ul, self.budget))
                        .collect::<Result<_, _>>()?;
                    eval_doubling_jump(
                        &ml,
                        bl,
                        &ul,
                        &od,
                        &av,
                        &md,
                        &eff_lim,
                        sv_b.as_ref(),
                        self.budget,
                    )
                }
                None => None,
            }
        };
        let mut jumped = false;
        if let Some((stop, cu, deb, k)) = res {
            if sv_nev && !stop && deb.iter().all(Nat::is_zero) && k == full {
                self.proven_never = true;
            }
            for (&o, val) in live.iter().zip(cu) {
                self.state[o] = val;
            }
            for (r, &rv) in self.res_vars.iter().enumerate() {
                self.state[rv] = self.state[rv].sub_checked(&deb[r]).unwrap();
            }
            let sd = k.mul_ref(&n64(b.3));
            (self.done, self.rem) = (self.done.add_ref(&sd), self.rem.sub_checked(&sd).unwrap());
            if stop {
                return Ok(Some(stopped_res(self.state.clone(), self.done.clone())));
            }
            jumped = true;
        }
        if self.rem.is_zero() || self.res_vars.iter().any(|&r| self.state[r].is_zero()) {
            return Ok(None);
        }
        if !jumped || sv_hit.is_some() {
            return self.step_lit(self.rem.to_usize().unwrap_or(b.3).min(b.3));
        }
        Ok(None)
    }

    fn sv_orbit(&self, b: &Blk, cm: &MaskKey, full_cyc: &Nat) -> (Option<(Nat, usize)>, bool) {
        let Some(sv) = self.sv else {
            return (None, false);
        };
        if self.res_vars.contains(&sv) {
            return (None, true);
        }
        let mut sg = SupportGraph::new(SupportMatrix::from_nat_matrix(&b.0));
        sg.ensure_orbit(cm);
        let node = sg.nodes[cm].clone();
        let mut mk = cm.clone();
        for k in 0..(node.dist_to_cycle + sg.cycles[node.cycle_id].len()) {
            for (j, pm) in b.2.iter().enumerate() {
                if (0..self.width).all(|c| !mk.test(c) || pm.get(sv, c).is_zero()) {
                    let step = n64(k).mul_ref(&n64(b.3)).add_u64((j + 1) as u64);
                    return ((step <= self.rem).then(|| (n64(k), j + 1)), false);
                }
            }
            mk = sg.nodes[&mk].next.clone();
            if !mk.test(sv) {
                let k1 = n64(k + 1);
                return ((&k1 <= full_cyc).then_some((k1, 0)), false);
            }
        }
        (None, true)
    }

    fn step_lit(&mut self, count: usize) -> Result<Option<EvalResult>, EvalError> {
        for _ in 0..count {
            if self.rem.is_zero() {
                break;
            }
            step_ops_nat(self.ops, &mut self.state);
            check_state_budget(&self.state, self.budget)?;
            (self.done, self.rem) = (self.done.add_u64(1), sub1(&self.rem));
            if self.sv.is_some_and(|sv| self.state[sv].is_zero()) {
                return Ok(Some(stopped_res(self.state.clone(), self.done.clone())));
            }
            if self.res_vars.iter().any(|&r| self.state[r].is_zero()) {
                break;
            }
        }
        Ok(None)
    }
}
