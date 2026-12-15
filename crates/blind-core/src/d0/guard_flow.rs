use blind_bigint::{BitBudget, Nat};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::Arc;

use crate::d0::crt::{
    cols_to_support, compute_face_watches_u64, solve_relay_cycles, ComponentOrbitPlan,
    CrtQueryResult128, FacePowerPlan, RelayStack,
};
use crate::d0::matrix::NatMatrix;
use crate::d0::support::{MaskKey, SupportMatrix};
use crate::literal::{check_state_budget, step_ops_nat, try_step_ops_u64};
use crate::types::{EvalError, EvalResult, StopResult};

/// Outcome of [`GuardFlowPlan::evaluate_until_predicate`] and
/// [`GuardFlowPlan::evaluate_until_conjunctions`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PredicateEvalResult {
    pub eval: EvalResult,
    pub triggered: bool,
}

#[path = "guard_flow_table.rs"]
mod table;

use table::{ActiveEntry, CompiledFace, CrtFaceCache, CrtOrbitState, FaceEntry};

/// Lazy face compiler and mask-cycle / CRT accelerator for conditional D0 (`GuardFlow`).
#[derive(Clone, Debug)]
pub struct GuardFlowPlan {
    pub ops: Vec<CompactOp>,
    pub width: usize,
    pub relevant_mask: MaskKey,
    pub(crate) face_table: FxHashMap<MaskKey, FaceEntry>,
    pub(crate) active_table: FxHashMap<Box<[u64]>, ActiveEntry>,
    crt_cache: Option<Box<FxHashMap<u64, Box<CrtFaceCache>>>>,
}

struct EvalCursor<'a> {
    width: usize,
    sv: Option<usize>,
    budget: &'a BitBudget,
    state: Vec<Nat>,
    mask: MaskKey,
    done: Nat,
    rem: Nat,
    rem_u128: Option<u128>,
    done_u128: u128,
    vis: FxHashMap<MaskKey, (usize, usize)>,
    vis64: FxHashMap<u64, (usize, usize)>,
    segments: Vec<(Option<MaskKey>, u64, u128)>,
    u64_state: Option<SmallVec<[u64; 16]>>,
    proven_never: bool,
}

impl<'a> EvalCursor<'a> {
    #[inline]
    fn vis_get(&self, m: &MaskKey) -> Option<(usize, usize)> {
        match self.width <= 64 {
            true => self.vis64.get(&m.words[0]).copied(),
            false => self.vis.get(m).copied(),
        }
    }
    #[inline]
    fn vis_ins(&mut self, m: Option<&MaskKey>, v: (usize, usize)) -> bool {
        let k = m.unwrap_or(&self.mask);
        match self.width <= 64 {
            true => self.vis64.insert(k.words[0], v).is_some(),
            false => self.vis.insert(k.clone(), v).is_some(),
        }
    }
    fn done_nat(&self) -> Nat {
        self.rem_u128
            .map_or_else(|| self.done.clone(), |_| Nat::from_u128(self.done_u128))
    }

    fn rem_nat(&self) -> Nat {
        self.rem_u128
            .map_or_else(|| self.rem.clone(), Nat::from_u128)
    }

    fn rem_is_zero(&self) -> bool {
        self.rem_u128.map_or_else(|| self.rem.is_zero(), |r| r == 0)
    }

    fn sync_state(&mut self) {
        if let Some(u) = self.u64_state.take() {
            for (d, &v) in self.state.iter_mut().zip(u.iter()) {
                *d = Nat::from_u64(v);
            }
        }
    }

    fn finish(&mut self, fz: StopResult, term: bool, trig: bool) -> PredicateEvalResult {
        let done = self.done_nat();
        self.sync_state();
        mk(core::mem::take(&mut self.state), done, fz, term, trig)
    }

    fn advance(&mut self, k: u128, nw0: Option<u64>, trig: bool) -> Option<PredicateEvalResult> {
        if let Some(r) = self.rem_u128.as_mut() {
            self.done_u128 += k;
            *r -= k;
        } else {
            let kn = Nat::from_u128(k);
            self.done = self.done.add_ref(&kn);
            self.rem = self.rem.sub_checked(&kn).unwrap();
        }
        let w0 = nw0.unwrap_or_else(|| mask_w0(&self.u64_state, &self.state));
        if self.width <= 64 && !self.mask.words.is_empty() {
            self.mask.words[0] = w0;
        } else {
            self.mask = MaskKey::from_state(&self.state);
        }
        let stop_hit = self.sv.is_some_and(|sv| !self.mask.test(sv));
        if !stop_hit && !trig {
            return None;
        }
        let d = self.done_nat();
        let fz = if stop_hit {
            StopResult::Found(d)
        } else {
            self.sv.map_or(StopResult::Never, |_| StopResult::UpTo(d))
        };
        Some(self.finish(fz, stop_hit, !stop_hit))
    }

    fn apply_mat(&mut self, w: usize, mat: &NatMatrix, k: &Nat) -> Result<Option<u64>, EvalError> {
        self.sync_state();
        self.state = mat.apply_power(&self.state, k, self.budget)?;
        self.u64_state = to_u64_state(w, self.budget, &self.state);
        Ok(None)
    }

    fn step_done(
        &mut self,
        fk: Option<MaskKey>,
        fu: u64,
        k: u128,
        nw0: Option<u64>,
        trig: bool,
    ) -> Option<PredicateEvalResult> {
        let res = self.advance(k, nw0, trig);
        if res.is_none() {
            self.segments.push((fk, fu, k));
        }
        res
    }
}

impl GuardFlowPlan {
    #[must_use]
    pub fn new(mut ops: Vec<CompactOp>, width: usize) -> Self {
        ops.shrink_to_fit();
        let (mut rel, mut relevant_mask) = (vec![false; width], MaskKey::zeros(width));
        for op in ops.iter().rev() {
            if op.target_slice().iter().any(|&t| rel[t as usize]) {
                op.src_slice().iter().for_each(|&s| rel[s as usize] = true);
            }
            op.guard_slice()
                .iter()
                .for_each(|&g| rel[g as usize] = true);
        }
        (0..width)
            .filter(|&i| rel[i])
            .for_each(|i| relevant_mask.set(i));
        Self {
            ops,
            width,
            relevant_mask,
            face_table: FxHashMap::default(),
            active_table: FxHashMap::default(),
            crt_cache: None,
        }
    }

    pub(crate) fn compile_face_support(&mut self, key: &MaskKey) {
        if self
            .face_table
            .get(key)
            .is_some_and(|e| e.compiled.is_some())
        {
            return;
        }
        let mut pos: SmallVec<[bool; 64]> = (0..self.width).map(|i| key.test(i)).collect();
        let mut active = Vec::with_capacity(self.ops.len());
        let mut sig = vec![0u64; self.ops.len().div_ceil(64).max(1)].into_boxed_slice();
        for (idx, op) in self.ops.iter().enumerate() {
            if op.guard_slice().iter().all(|&g| pos[g as usize]) {
                sig[idx / 64] |= 1u64 << (idx % 64);
                if core::mem::replace(&mut pos[op.sources[0] as usize], false) {
                    op.target_slice()
                        .iter()
                        .for_each(|&d| pos[d as usize] = true);
                }
                let act = CompactOp::from_slices(op.src_slice(), &[], op.target_slice());
                active.push(act);
            }
        }
        let (smat, unit) = support_matrix_from_d0_ops(&active, self.width);
        if !self.active_table.contains_key(sig.as_ref()) {
            let exec = unit
                .then(|| FacePowerPlan::from_support_u64(&smat))
                .flatten()
                .map(Arc::new);
            self.active_table
                .insert(sig.clone(), ActiveEntry { matrix: None, exec });
        }
        let compiled = Box::new(CompiledFace {
            support: smat,
            ops: active.into_boxed_slice(),
            active_sig: sig,
        });
        self.face_table.entry(key.clone()).or_default().compiled = Some(compiled);
    }

    pub(crate) fn ensure_face_matrix(&mut self, key: &MaskKey) -> Arc<NatMatrix> {
        if let Some(m) = self.face_table.get(key).and_then(|e| e.matrix.as_ref()) {
            return Arc::clone(m);
        }
        let existing = self
            .face_table
            .get(key)
            .and_then(|e| e.compiled.as_deref())
            .and_then(|cf| self.active_table.get(cf.active_sig.as_ref()))
            .and_then(|ae| ae.matrix.as_ref())
            .map(Arc::clone);
        let mat = existing.unwrap_or_else(|| {
            let cf = self.face_table[key]
                .compiled
                .as_deref()
                .expect("face compiled");
            let m = Arc::new(NatMatrix::from_d0_ops(&cf.ops, self.width));
            if let Some(ae) = self.active_table.get_mut(cf.active_sig.as_ref()) {
                ae.matrix = Some(Arc::clone(&m));
            }
            m
        });
        self.face_table.entry(key.clone()).or_default().matrix = Some(Arc::clone(&mat));
        mat
    }

    pub fn evaluate(
        &mut self,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
        b: &BitBudget,
    ) -> Result<EvalResult, EvalError> {
        let mut r = self.evaluate_until_conjunctions(init, steps, sv, b, &[])?;
        if let (Some(v), StopResult::UpTo(_)) = (sv, &r.eval.first_zero) {
            if crate::d0::mortality::prove_d0_never(&self.ops, self.width, &r.eval.values, v) {
                r.eval.first_zero = StopResult::Never;
            }
        }
        Ok(r.eval)
    }

    /// Step D0 dynamics until `conj` matches, `sv` hits zero, `steps` finishes, or CRT proves Never.
    pub fn evaluate_until_conjunctions(
        &mut self,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
        b: &BitBudget,
        conj: &[u64],
    ) -> Result<PredicateEvalResult, EvalError> {
        let tr = (self.width <= 64).then_some(conj);
        self.eval_core(init, steps, sv, b, tr, |m| {
            conj.iter().any(|&r| (m.words[0] & r) == r)
        })
    }

    /// Step D0 dynamics until `pred(&mask)` is `true`, `sv` hits zero, `steps` completes, or a cycle closes.
    pub fn evaluate_until_predicate(
        &mut self,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
        b: &BitBudget,
        pred: impl FnMut(&MaskKey) -> bool,
    ) -> Result<PredicateEvalResult, EvalError> {
        self.eval_core(init, steps, sv, b, None, pred)
    }

    fn eval_core(
        &mut self,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
        budget: &BitBudget,
        triggers: Option<&[u64]>,
        mut pred: impl FnMut(&MaskKey) -> bool,
    ) -> Result<PredicateEvalResult, EvalError> {
        let (state, mask) = (init.to_vec(), MaskKey::from_state(init));
        let z = Nat::ZERO;
        if sv.is_some_and(|v| !mask.test(v)) {
            let fz = StopResult::Found(Nat::ZERO);
            return Ok(mk(state, z, fz, true, false));
        }
        let hit_p = pred(&mask);
        if steps.is_zero() || hit_p {
            let fz = sv.map_or(StopResult::Never, |_| StopResult::UpTo(Nat::ZERO));
            let tr = !steps.is_zero() || hit_p;
            return Ok(mk(state, z, fz, false, tr));
        }
        let rem_u128 = steps.to_u128();
        let (cap, wide) = (usize::from(triggers.is_some()) * 64, self.width > 64);
        let (cw, c64) = (cap * usize::from(wide), cap * usize::from(!wide));
        let mut cur = EvalCursor {
            width: self.width,
            sv,
            budget,
            u64_state: to_u64_state(self.width, budget, init),
            state,
            mask,
            done: Nat::ZERO,
            rem: rem_u128.map_or_else(|| steps.clone(), |_| Nat::ZERO),
            rem_u128,
            done_u128: 0,
            vis: FxHashMap::with_capacity_and_hasher(cw, Default::default()),
            vis64: FxHashMap::with_capacity_and_hasher(c64, Default::default()),
            segments: Vec::with_capacity(cap),
            proven_never: false,
        };
        let (mut relay, mut rexecs) = (None, Vec::new());
        let (rel, rel_w0) = (self.relevant_mask.clone(), self.relevant_mask.words[0]);
        while !cur.rem_is_zero() {
            if let Some((seg, off)) = cur.vis_get(&cur.mask) {
                return self.finish_visited_cycle(cur, seg, off);
            }
            let entry_w0 = cur.mask.words[0];
            let ran_crt = if let Some(trig) = triggers {
                match self.try_crt_step(entry_w0 & rel_w0, &mut cur, trig)? {
                    Some(Some(res)) => return Ok(res),
                    Some(None) => true,
                    None => false,
                }
            } else {
                false
            };
            if !ran_crt {
                let fk = cur.mask.bit_and(&rel);
                self.compile_face_support(&fk);
                if let Some(res) = self.step_literal_span(&fk, &rel, &mut cur, &mut pred)? {
                    return Ok(res);
                }
            }
            if let Some(trig) = triggers.filter(|_| cur.rem_u128.is_none_or(|r| r > 8192)) {
                if let Some(r) =
                    self.try_relay_compress(trig, entry_w0, &mut cur, &mut relay, &mut rexecs)?
                {
                    return Ok(r);
                }
            }
        }
        let fz = if cur.proven_never {
            StopResult::Never
        } else {
            self.probe_horizon(&mut cur, pred)
        };
        Ok(cur.finish(fz, false, false))
    }

    fn face_watch_u64(&mut self, fk: &MaskKey) -> (u64, SmallVec<[u64; 16]>) {
        if let Some(c) = self.crt_cache.as_ref().and_then(|m| m.get(&fk.words[0])) {
            return (c.wz, SmallVec::from_slice(&c.face_conj));
        }
        let (ops, fk_u64) = (&self.ops, fk.words[0]);
        let entry = self.face_table.entry(fk.clone()).or_default();
        let w = entry.watches.get_or_insert_with(|| {
            let (wz, conj) = compute_face_watches_u64(ops, fk_u64);
            Box::new((wz, conj.into_vec().into_boxed_slice()))
        });
        (w.0, SmallVec::from_slice(&w.1))
    }

    fn try_crt_step(
        &mut self,
        fk_u64: u64,
        cur: &mut EvalCursor<'_>,
        triggers: &[u64],
    ) -> Result<Option<Option<PredicateEvalResult>>, EvalError> {
        let cur_w0 = cur.mask.words[0];
        let fk = MaskKey::from_u64(fk_u64);
        let has_crt = self
            .crt_cache
            .as_ref()
            .is_some_and(|m| m.contains_key(&fk_u64));
        if !has_crt {
            self.compile_face_support(&fk);
            let exec = self.face_exec(&fk);
            let (wz, face_conj) = match self.face_table.get(&fk).and_then(|e| e.watches.as_deref())
            {
                Some((w, fc)) => (*w, fc.clone()),
                None => {
                    let (w, fc) = compute_face_watches_u64(&self.ops, fk_u64);
                    (w, fc.into_vec().into_boxed_slice())
                }
            };
            self.crt_cache.get_or_insert_with(Default::default).insert(
                fk_u64,
                Box::new(CrtFaceCache {
                    exec,
                    wz,
                    face_conj,
                    orbit: None,
                }),
            );
        }
        let smat = &self.face_table[&fk]
            .compiled
            .as_deref()
            .expect("face compiled")
            .support;
        let c = self.crt_cache.as_mut().unwrap().get_mut(&fk_u64).unwrap();
        let m1 = smat.step_u64(cur_w0);
        let m1_hit = cur.sv.is_some_and(|sv| ((m1 >> sv) & 1) == 0)
            || (m1 & c.wz) != c.wz
            || c.face_conj.iter().chain(triggers).any(|&r| (m1 & r) == r);
        let (k, check_hit) = if m1_hit {
            (1u128, true)
        } else {
            let Some((t0, earliest)) =
                query_cached_crt(c, smat, self.width, cur_w0, cur.sv, triggers)
            else {
                return Ok(None);
            };
            if earliest == u128::MAX {
                let (ex, jmp) = (c.exec.clone(), cur.rem_nat());
                self.apply_jump(&fk, ex.as_deref(), &jmp, cur)?;
                match cur.rem_u128 {
                    Some(r) => cur.done_u128 += r,
                    None => cur.done = cur.done.add_ref(&jmp),
                }
                return Ok(Some(Some(cur.finish(StopResult::Never, false, false))));
            }
            let diff = earliest - t0;
            match cur.rem_u128 {
                Some(r) if diff > r => (r, false),
                _ => {
                    if let Some(ref mut o) = c.orbit {
                        o.hint_t = earliest + 1;
                    }
                    (diff, true)
                }
            }
        };
        if check_hit {
            let seg = cur.segments.len();
            cur.vis_ins(None, (seg, 0));
        }
        let fast = cur
            .u64_state
            .as_mut()
            .zip(c.exec.as_deref())
            .zip(u64::try_from(k).ok())
            .and_then(|((u, ex), j)| ex.try_apply_u64(u, cur_w0, j, cur.budget));
        let nw0 = match fast {
            Some(r) => Some(r?),
            None => {
                let (exec, fk) = (c.exec.clone(), MaskKey::from_u64(fk_u64));
                self.apply_jump(&fk, exec.as_deref(), &Nat::from_u128(k), cur)?
            }
        };
        let w0 = nw0.unwrap_or_else(|| mask_w0(&cur.u64_state, &cur.state));
        let hit = check_hit && triggers.iter().any(|&r| (w0 & r) == r);
        Ok(Some(cur.step_done(None, fk_u64, k, nw0, hit)))
    }

    fn apply_jump(
        &mut self,
        fk: &MaskKey,
        exec: Option<&FacePowerPlan>,
        jump: &Nat,
        cur: &mut EvalCursor<'_>,
    ) -> Result<Option<u64>, EvalError> {
        if let (Some(u), Some(ex), Some(j64)) = (cur.u64_state.as_mut(), exec, jump.to_u64()) {
            if let Some(res) = ex.try_apply_u64(u, cur.mask.words[0], j64, cur.budget) {
                return res.map(Some);
            }
        }
        if let Some(j64) = jump.to_u64().filter(|&j| j <= 16) {
            flush_small_span(self.face_ops(fk), j64, cur)?;
            return Ok(None);
        }
        let mat = self.ensure_face_matrix(fk);
        cur.apply_mat(self.width, &mat, jump)
    }

    fn finish_visited_cycle(
        &mut self,
        mut cur: EvalCursor<'_>,
        seg: usize,
        off: usize,
    ) -> Result<PredicateEvalResult, EvalError> {
        cur.sync_state();
        let chunks: SmallVec<[(Arc<NatMatrix>, u128); 8]> = (seg..cur.segments.len())
            .filter_map(|i| {
                let (ref fk, fu, l0) = cur.segments[i];
                let l = l0 - if i == seg { off as u128 } else { 0 };
                let k = || fk.clone().unwrap_or_else(|| MaskKey::from_u64(fu));
                (l > 0).then(|| (self.ensure_face_matrix(&k()), l))
            })
            .collect();
        let (rem, mut done) = (cur.rem_nat(), cur.done_nat());
        if chunks.len() == 1 {
            cur.state = chunks[0].0.apply_power(&cur.state, &rem, cur.budget)?;
            return Ok(mk(
                cur.state,
                done.add_ref(&rem),
                StopResult::Never,
                false,
                false,
            ));
        }
        let cyc_len: u128 = chunks.iter().map(|(_, l)| *l).sum();
        let cl_opt = usize::try_from(cyc_len).ok();
        let cyc_mat = match cl_opt.and_then(|cl| {
            self.face_table
                .get(&cur.mask)
                .and_then(|e| e.cycle.as_deref())
                .filter(|(l, _)| *l == cl)
        }) {
            Some((_, m)) => Arc::clone(m),
            None => {
                let mut acc = chunks[0].0.pow(&Nat::from_u128(chunks[0].1), cur.budget)?;
                for (m, len) in &chunks[1..] {
                    let p = m.pow(&Nat::from_u128(*len), cur.budget)?;
                    acc = p.mul_mat(&acc, cur.budget)?;
                }
                let arc = Arc::new(acc);
                if let Some(cl) = cl_opt {
                    self.insert_cycle(cur.mask.clone(), cl, Arc::clone(&arc));
                }
                arc
            }
        };
        let cyc_nat = Nat::from_u128(cyc_len);
        let (laps, tail) = rem.div_rem(&cyc_nat);
        if !laps.is_zero() {
            cur.state = cyc_mat.apply_power(&cur.state, &laps, cur.budget)?;
            done = done.add_ref(&laps.mul_ref(&cyc_nat));
        }
        let mut rem_tail = tail.to_u128().unwrap_or(0);
        for (m, len) in &chunks {
            let take = rem_tail.min(*len);
            if take > 0 {
                cur.state = m.apply_power(&cur.state, &Nat::from_u128(take), cur.budget)?;
                done = done.add_ref(&Nat::from_u128(take));
                rem_tail -= take;
            }
        }
        Ok(mk(cur.state, done, StopResult::Never, false, false))
    }

    fn step_literal_span(
        &mut self,
        fk: &MaskKey,
        rel: &MaskKey,
        cur: &mut EvalCursor<'_>,
        pred: &mut impl FnMut(&MaskKey) -> bool,
    ) -> Result<Option<PredicateEvalResult>, EvalError> {
        let (rel_u64, face_u64, seg) = (rel.words[0], fk.words[0], cur.segments.len());
        let max_run = cur.rem_u128.map_or(65536, |r| r.min(65536) as u64);
        let (mut run, mut cm, smat) = (0u64, cur.mask.clone(), self.face_support(fk));
        let (mut stop_hit, mut pred_hit) = (false, false);
        while run < max_run {
            cur.vis_ins(Some(&cm), (seg, run as usize));
            let nm = smat.step(&cm);
            run += 1;
            stop_hit = cur.sv.is_some_and(|sv| !nm.test(sv));
            pred_hit = !stop_hit && pred(&nm);
            let same = (self.width <= 64 && (nm.words[0] & rel_u64) == face_u64)
                || (self.width > 64 && nm.bit_and(rel) == *fk);
            cm = nm;
            if stop_hit || pred_hit || run == max_run || !same || cur.vis_get(&cm).is_some() {
                break;
            }
        }
        let exec = self.face_exec(fk);
        let nw0 = self.apply_jump(fk, exec.as_deref(), &Nat::from_u64(run), cur)?;
        let sfk = (self.width > 64).then(|| fk.clone());
        Ok(cur.step_done(sfk, fk.words[0], run as u128, nw0, stop_hit || pred_hit))
    }

    fn probe_horizon(
        &mut self,
        cur: &mut EvalCursor<'_>,
        mut pred: impl FnMut(&MaskKey) -> bool,
    ) -> StopResult {
        let Some(sv) = cur.sv else {
            return StopResult::Never;
        };
        let (done, mut pm) = (cur.done_nat(), cur.mask.clone());
        let mut ps = done.clone();
        for _ in 0..128 {
            if cur.vis_ins(Some(&pm), (usize::MAX, 0)) {
                return StopResult::Never;
            }
            let fk = pm.bit_and(&self.relevant_mask);
            self.compile_face_support(&fk);
            pm = self.face_support(&fk).step(&pm);
            ps = ps.add_u64(1);
            if !pm.test(sv) {
                return StopResult::Found(ps);
            }
            if pred(&pm) {
                break;
            }
        }
        StopResult::UpTo(done)
    }

    fn try_relay_compress(
        &mut self,
        triggers: &[u64],
        entry_w0: u64,
        cur: &mut EvalCursor<'_>,
        relay: &mut Option<RelayStack>,
        rexecs: &mut Vec<Option<Option<FacePowerPlan>>>,
    ) -> Result<Option<PredicateEvalResult>, EvalError> {
        let Some((_, fk_u, k)) = cur
            .segments
            .last()
            .filter(|_| self.width <= 64 && cur.u64_state.is_some())
            .cloned()
        else {
            return Ok(None);
        };
        let relay = relay.get_or_insert_with(RelayStack::default);
        let fk = MaskKey::from_u64(fk_u);
        let ((wz, fc), sh) = (self.face_watch_u64(&fk), self.face_support(&fk).hash.0);
        relay.push_raw(sh, k, fk.words[0], entry_w0, wz, &fc);
        for m in 2..=(relay.stack.len() / 2).min(32) {
            let n = relay.stack.len();
            let (l, r) = relay.stack[n - 2 * m..n].split_at(m);
            if !l.iter().zip(r).all(|(a, b)| a.0 == b.0 && a.1 == b.1) {
                continue;
            }
            let mut all_unit = true;
            for i in (n - 2 * m)..n {
                if relay.stack[i].4 == usize::MAX {
                    let (pfk_u, len) = (relay.stack[i].2, relay.stack[i].1);
                    let pfk = MaskKey::from_u64(pfk_u);
                    if self.face_exec(&pfk).is_none() {
                        all_unit = false;
                        break;
                    }
                    let (pwz, pfc) = self.face_watch_u64(&pfk);
                    let mut am = 0u64;
                    for o in self.face_ops(&pfk) {
                        am |= 1 << o.sources[0];
                        o.target_slice().iter().for_each(|&t| am |= 1 << t);
                    }
                    relay.stack[i].4 =
                        relay.intern_prim(self.face_support(&pfk), am, len, pwz, pfc);
                    relay.stack[i].5 = 1;
                }
            }
            let (l, r) = relay.stack[n - 2 * m..n].split_at(m);
            if !all_unit || !l.iter().zip(r).all(|(a, b)| a.4 == b.4 && a.5 == b.5) {
                continue;
            }
            let Some(b_id) = relay.intern_comp(n - m, n, self.width) else {
                continue;
            };
            if rexecs.len() <= b_id {
                rexecs.resize(b_id + 1, None);
            }
            let b_len = relay.nodes[b_id].len;
            let max_r = match cur.rem_u128 {
                Some(r) => r / b_len,
                None => cur
                    .rem
                    .div_rem(&Nat::from_u128(b_len))
                    .0
                    .to_u128()
                    .unwrap_or(u128::MAX),
            };
            if max_r == 0 {
                continue;
            }
            let Some((k_cyc, is_never, smat)) = solve_relay_cycles(
                &relay.nodes,
                b_id,
                self.width,
                cur.mask.words[0],
                relay.stack[n - m].3,
                max_r,
                cur.sv,
                triggers,
            ) else {
                continue;
            };
            if !is_never && (k_cyc < 4 || k_cyc.saturating_mul(b_len) < 256) {
                continue;
            }
            let n2 = n - 2 * m;
            let ent = (
                0x8000_0000_0000_0000 | (b_id as u64),
                2 + k_cyc,
                0,
                relay.stack[n2].3,
                b_id,
                2 + k_cyc,
            );
            relay.stack.truncate(n2);
            relay.stack.push(ent);
            let nw0 = match (cur.u64_state.as_mut(), u64::try_from(k_cyc).ok()) {
                (Some(u), Some(k64)) => {
                    let ex =
                        rexecs[b_id].get_or_insert_with(|| FacePowerPlan::from_support_u64(&smat));
                    match ex
                        .as_ref()
                        .and_then(|e| e.try_apply_u64(u, cur.mask.words[0], k64, cur.budget))
                    {
                        Some(res) => Some(res?),
                        None => self.apply_support_01(&smat, k_cyc, cur)?,
                    }
                }
                _ => self.apply_support_01(&smat, k_cyc, cur)?,
            };
            cur.vis.clear();
            cur.vis64.clear();
            cur.segments.clear();
            cur.proven_never |= is_never;
            let w0 = nw0.unwrap_or_else(|| mask_w0(&cur.u64_state, &cur.state));
            if let Some(res) =
                cur.advance(k_cyc * b_len, nw0, triggers.iter().any(|&r| (w0 & r) == r))
            {
                return Ok(Some(res));
            }
            if is_never && cur.rem_is_zero() {
                return Ok(Some(cur.finish(StopResult::Never, false, false)));
            }
            return Ok(None);
        }
        Ok(None)
    }

    fn apply_support_01(
        &self,
        smat: &SupportMatrix,
        k: u128,
        cur: &mut EvalCursor<'_>,
    ) -> Result<Option<u64>, EvalError> {
        let (s, d, m) = (
            self.width,
            (0..self.width * self.width)
                .map(|i| {
                    Nat::from(u64::from(
                        smat.cols_reach[i % self.width].test(i / self.width),
                    ))
                })
                .collect(),
            &Nat::from_u128(k),
        );
        cur.apply_mat(s, &NatMatrix::from_dense(s, s, d), m)
    }
}

fn query_cached_crt(
    c: &mut CrtFaceCache,
    smat: &SupportMatrix,
    w: usize,
    w0: u64,
    sv: Option<usize>,
    triggers: &[u64],
) -> Option<(u128, u128)> {
    if c.orbit.is_none() {
        let plan = Box::new(ComponentOrbitPlan::from_support_u64(smat, w, w0)?);
        c.orbit = Some(Box::new(CrtOrbitState {
            plan,
            hint_t: 0,
            last_t0: u128::MAX,
            event_key: (None, Vec::new()),
            all_conj: Vec::new(),
            zero_next: None,
            conj_next: Vec::new(),
        }));
    }
    let o = c.orbit.as_deref_mut().unwrap();
    let t0 = [0u128, 1, 2]
        .into_iter()
        .filter_map(|d| o.hint_t.checked_add(d))
        .chain(Some(0))
        .find(|&t| {
            u64::try_from(t)
                .ok()
                .is_some_and(|u| o.plan.mask_at(u) == w0)
        })
        .unwrap_or_else(|| {
            if let Some(p) = ComponentOrbitPlan::from_support_u64(smat, w, w0) {
                *o.plan = p;
            }
            o.last_t0 = u128::MAX;
            0
        });
    if t0 == 0 && o.plan.mask_at(0) != w0 {
        return None;
    }
    if t0 < o.last_t0 || o.event_key.0 != sv || o.event_key.1.as_slice() != triggers {
        let mut all = c.face_conj.to_vec();
        triggers.iter().for_each(|&r| {
            if !all.contains(&r) {
                all.push(r);
            }
        });
        o.conj_next = vec![None; all.len()];
        (o.all_conj, o.event_key, o.zero_next) = (all, (sv, triggers.to_vec()), None);
    }
    o.last_t0 = t0;
    let q = |s, z, cq: &[u64]| match o.plan.earliest_any_event_u128(t0 + 1, u128::MAX, s, z, cq) {
        CrtQueryResult128::HitAt(t) => Some(t),
        CrtQueryResult128::ProvenNever => Some(u128::MAX),
        _ => None,
    };
    if o.zero_next.is_none_or(|t| t != u128::MAX && t <= t0) {
        o.zero_next = Some(q(sv, c.wz, &[])?);
    }
    for i in 0..o.all_conj.len() {
        if o.conj_next[i].is_none_or(|t| t != u128::MAX && t <= t0) {
            let r = o.all_conj[i];
            let f = (r.count_ones() == 1)
                .then(|| c.exec.as_deref()?.hit1(w0, r.trailing_zeros() as usize))
                .flatten();
            o.conj_next[i] = Some(match f {
                Some(h) => h.map_or(u128::MAX, |s| t0 + s as u128),
                None => q(None, 0, &[r])?,
            });
        }
    }
    let best = o
        .conj_next
        .iter()
        .fold(o.zero_next.unwrap_or(u128::MAX), |b, &x| {
            b.min(x.unwrap_or(u128::MAX))
        });
    Some((t0, best))
}

#[inline]
fn to_u64_state(w: usize, b: &BitBudget, s: &[Nat]) -> Option<SmallVec<[u64; 16]>> {
    (w <= 64 && b.max_value_bits.is_none_or(|m| m >= 64))
        .then(|| s.iter().map(Nat::to_u64).collect::<Option<_>>())
        .flatten()
}

#[inline]
fn mk(
    values: Vec<Nat>,
    steps: Nat,
    first_zero: StopResult,
    terminated: bool,
    triggered: bool,
) -> PredicateEvalResult {
    let eval = EvalResult {
        values,
        steps,
        first_zero,
        terminated,
    };
    PredicateEvalResult { eval, triggered }
}

#[inline]
fn mask_w0(u64_state: &Option<SmallVec<[u64; 16]>>, state: &[Nat]) -> u64 {
    match u64_state {
        Some(u) => u
            .iter()
            .enumerate()
            .fold(0, |m, (i, &v)| m | (u64::from(v != 0) << i)),
        None => (0..state.len().min(64))
            .filter(|&i| !state[i].is_zero())
            .fold(0, |m, i| m | (1 << i)),
    }
}

fn support_matrix_from_d0_ops(ops: &[CompactOp], width: usize) -> (SupportMatrix, bool) {
    if width > 64 {
        let nm = NatMatrix::from_d0_ops(ops, width);
        return (SupportMatrix::from_nat_matrix(&nm), false);
    }
    let mut unit = true;
    let mut rr: [u64; 64] = core::array::from_fn(|i| u64::from(i < width) << i);
    for op in ops {
        let src = core::mem::replace(&mut rr[op.sources[0] as usize], 0);
        if src != 0 {
            for &d in op.target_slice() {
                unit &= (rr[d as usize] & src) == 0;
                rr[d as usize] |= src;
            }
        }
    }
    let mut cols = [0u64; 64];
    for (r, &rm) in rr.iter().enumerate().take(width) {
        let mut w = rm;
        while w != 0 {
            cols[w.trailing_zeros() as usize] |= 1u64 << r;
            w &= w - 1;
        }
    }
    (cols_to_support(&cols, width), unit)
}

fn flush_small_span(
    ops: &[CompactOp],
    run_len: u64,
    cur: &mut EvalCursor<'_>,
) -> Result<(), EvalError> {
    if let Some(u) = cur.u64_state.as_mut() {
        let (len, mut snap) = (u.len(), [0u64; 64]);
        snap[..len].copy_from_slice(u);
        if (0..run_len).all(|_| try_step_ops_u64(ops, u)) {
            return Ok(());
        }
        u.copy_from_slice(&snap[..len]);
        cur.sync_state();
    }
    for _ in 0..run_len {
        step_ops_nat(ops, &mut cur.state);
        check_state_budget(&cur.state, cur.budget)?;
    }
    Ok(())
}
