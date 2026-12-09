use blind_bigint::{Nat, SignedInt};
use blind_codec::{build_alphabet, shape_id, Limits};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::collections::BTreeMap;

use crate::d0::leaf_matrix::{
    abs_nat, feasible_regions, push_cone, synthesize_leaf_matrix, LeafMatrix, LeafNode,
};
use crate::d0::matrix::NatMatrix;
use crate::d0::synth_prune::{
    can_finish_fast, fib_pair, find_slots_u64, max_rem_for_budget, nat_pow2, ordered_shape_indices,
    probe_matches, remaining_ops_lower_bound_d0, vec_op, D0State, L0Meta, PruneSpec,
    TranspositionTable,
};
use crate::d0::synthesis::{
    encode_with_slots, make_l0_op, synthesize_matrix, synthesize_signed_matrix, MatrixSynthesis,
};
use crate::literal::step_ops_nat;
use crate::types::EvalError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalSearchResult {
    pub synthesis: MatrixSynthesis,
    pub proved: bool,
    pub branches: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct SearchConfig {
    pub allow_delta: bool,
    pub allow_guards: bool,
    pub max_ops: Option<usize>,
    pub max_branches: usize,
}

pub(crate) enum MatrixSpec<'a> {
    Natural(&'a NatMatrix),
    Signed { n: usize, data: Vec<SignedInt> },
    Leaf(&'a LeafMatrix),
}

impl<'a> MatrixSpec<'a> {
    pub(crate) fn n(&self) -> usize {
        match self {
            Self::Natural(m) => m.rows,
            Self::Signed { n, .. } => *n,
            Self::Leaf(lm) => lm.width,
        }
    }
    fn face_signed(&self, pos: &[bool]) -> Vec<SignedInt> {
        match self {
            Self::Natural(m) => m.data.iter().map(SignedInt::from_nat).collect(),
            Self::Signed { data, .. } => data.clone(),
            Self::Leaf(lm) => lm
                .eval_mask(pos)
                .data
                .iter()
                .map(SignedInt::from_nat)
                .collect(),
        }
    }
    pub(crate) fn apply(&self, x: &[Nat]) -> Vec<Nat> {
        let pos: Vec<bool> = x.iter().map(|v| !v.is_zero()).collect();
        let (n, mat) = (self.n(), self.face_signed(&pos));
        (0..n)
            .map(|r| {
                (0..n)
                    .fold(SignedInt::ZERO, |a, c| {
                        if x[c].is_zero() || mat[r * n + c].is_zero() {
                            a
                        } else {
                            a.add_ref(&mat[r * n + c].mul_ref(&SignedInt::from_nat(&x[c])))
                        }
                    })
                    .to_nat()
                    .unwrap_or(Nat::ZERO)
            })
            .collect()
    }
}

#[derive(Default)]
struct SpecState {
    basis: Vec<Vec<Nat>>,
    totals: Vec<Nat>,
    largest: Nat,
    probes: Vec<(Vec<Nat>, Vec<Nat>)>,
    min_w: usize,
    min_rows: usize,
    active_out: usize,
    splits: usize,
    mass_cap: u64,
    peak_cap: u64,
    track: bool,
    dirs: Vec<u8>,
    loss: bool,
    min_gains: usize,
    small: bool,
    cond_bits: u8,
    bits: usize,
    stride: usize,
    powers: Vec<Nat>,
    entries: FxHashMap<u8, (Vec<Nat>, Vec<Nat>)>,
    mixed_face: bool,
    ps: PruneSpec,
}

impl SpecState {
    fn build(spec: &MatrixSpec<'_>, delta: bool, allow_guards: bool) -> Self {
        let n = spec.n();
        let (mut sp, mut pos, mut dec) = (Self::default(), vec![false; n], vec![false; n]);
        sp.dirs = vec![0u8; n];
        let (mut all_pos, mut mass, mut peak) = (false, Nat::ONE, Nat::ONE);
        for idx in 0..(n + 5) {
            let inp: Vec<Nat> = (0..n)
                .map(|i| {
                    let v = if idx < n {
                        usize::from(i == idx)
                    } else {
                        [1, 1 + i, n - i, (1 - i % 2) * (i + 2), (i % 2) * (i + 3)][idx - n]
                    };
                    Nat::from_u64(v as u64)
                })
                .collect();
            let out = spec.apply(&inp);
            let (mut all, mut b, mut a) = (true, Nat::ZERO, Nat::ZERO);
            for j in 0..n {
                pos[j] |= !out[j].is_zero();
                all &= !out[j].is_zero();
                dec[j] |= out[j] < inp[j];
                sp.dirs[j] |= u8::from(out[j] < inp[j]) | (2 * u8::from(out[j] > inp[j]));
                b.add_assign_owned(&inp[j]);
                a.add_assign_owned(&out[j]);
                if idx < n && out[j] > peak {
                    peak = out[j].clone();
                }
            }
            all_pos |= all;
            if !b.is_zero() {
                sp.loss |= a < b;
                while sp.min_gains < 64 && a > b.mul_ref(&nat_pow2(sp.min_gains)) {
                    sp.min_gains += 1;
                }
            }
            if idx < n {
                if a > mass {
                    mass = a.clone();
                }
                sp.totals.push(a);
                sp.basis.push(out);
            } else {
                sp.probes.push((inp, out));
            }
        }
        sp.splits = if mass <= Nat::ONE {
            0
        } else {
            mass.sub_u64_checked(1).unwrap().bit_len() as usize
        };
        let (mut lo, mut hi) = (sp.splits, (2 * mass.bit_len() as usize).max(1));
        while lo < hi {
            let k = (lo + hi) / 2;
            let (a, b) = fib_pair(k);
            if a.add_ref(&b) >= mass && b >= peak {
                hi = k;
            } else {
                lo = k + 1;
            }
        }
        sp.largest = sp.totals.iter().max().cloned().unwrap_or(Nat::ZERO);
        sp.small = n <= 16;
        let mut chk = |v: &Nat| {
            sp.bits = sp.bits.max(v.bit_len() as usize);
            sp.small &= v.bit_len() <= 1024;
        };
        match spec {
            MatrixSpec::Natural(m) => m.data.iter().for_each(&mut chk),
            MatrixSpec::Signed { data, .. } => data.iter().for_each(|v| chk(&abs_nat(v))),
            MatrixSpec::Leaf(lm) => lm.nodes.iter().for_each(|nd| match *nd {
                LeafNode::Leaf { ref mat, .. } => mat.data.iter().for_each(&mut chk),
                LeafNode::Branch { var, .. } if lm.width <= 8 && var < 8 => {
                    sp.cond_bits |= 1 << var
                }
                _ => {}
            }),
        }
        sp.min_w = n + usize::from(all_pos);
        sp.ps = PruneSpec::build(spec, delta, allow_guards, &sp.totals, &sp.basis, &sp.probes);
        sp.mixed_face |= sp.ps.has_mixed_row;
        let l0_min = L0Meta::default().rem(&sp.ps, sp.min_gains, sp.loss).2;
        sp.min_rows = 1
            .max(lo)
            .max(l0_min)
            .max(dec.iter().filter(|&&d| d).count().div_ceil(1 + usize::from(delta)));
        sp.active_out = pos.iter().filter(|&&p| p).count();
        sp.mass_cap = mass.to_u64().unwrap_or(65_535).min(65_535);
        sp.peak_cap = peak.to_u64().unwrap_or(65_535).min(65_535);
        sp.track = peak >= Nat::from_u64(3) || sp.splits >= 2;
        sp
    }

    fn verify_masks(
        &mut self,
        ops: &[CompactOp],
        w: usize,
        slots: &[u32],
        spec: &MatrixSpec<'_>,
    ) -> bool {
        let n = spec.n();
        if !self.small || n > 8 || ops.len() >= 1024 {
            return false;
        }
        let mut stride = 8usize;
        while stride < (ops.len() + 1).max(self.bits) {
            stride *= 2;
        }
        if self.stride != stride {
            (self.stride, self.powers) = (stride, (0..n).map(|j| nat_pow2(stride * j)).collect());
            self.entries.clear();
        }
        let all = ((1u16 << n) - 1) as u8;
        let mut req = self.cond_bits;
        if req != all {
            let mut deps = vec![0u8; w];
            for (i, &s) in slots.iter().enumerate() {
                deps[s as usize] = 1 << i;
            }
            for op in ops {
                let f = deps[op.sources[0] as usize];
                if f == 0 {
                    continue;
                }
                for &g in op.guard_slice() {
                    req |= deps[g as usize];
                }
                if req == all {
                    break;
                }
                if op.guard_slice().is_empty() {
                    deps[op.sources[0] as usize] = 0;
                }
                for &d in op.target_slice() {
                    deps[d as usize] |= f;
                }
            }
        }
        let mut on = req;
        loop {
            let mask = (all ^ req) | on;
            if mask != 0 {
                if !self.entries.contains_key(&mask) {
                    let pos: Vec<bool> = (0..n).map(|i| ((mask >> i) & 1) != 0).collect();
                    let mat = spec.face_signed(&pos);
                    let inp: Vec<_> = (0..n)
                        .map(|i| {
                            if pos[i] {
                                self.powers[i].clone()
                            } else {
                                Nat::ZERO
                            }
                        })
                        .collect();
                    let mut out = Vec::with_capacity(n);
                    for r in 0..n {
                        let (mut plus, mut minus, mut packed) = (false, false, Nat::ZERO);
                        for i in 0..n {
                            let a = &mat[r * n + i];
                            if pos[i] && a.is_positive() {
                                plus = true;
                                packed.add_assign_owned(&a.to_nat().unwrap().mul_ref(&inp[i]));
                            } else if pos[i] && a.is_negative() {
                                minus = true;
                            }
                        }
                        if plus && minus {
                            self.mixed_face = true;
                            return false;
                        }
                        out.push(packed);
                    }
                    if self.entries.len() < 256 {
                        self.entries.insert(mask, (inp, out));
                    }
                }
                let (inp, exp) = &self.entries[&mask];
                if !probe_matches(ops, w, slots, inp, exp) {
                    return false;
                }
            }
            if on == 0 {
                return true;
            }
            on = (on - 1) & req;
        }
    }

    fn find_slots(
        &mut self,
        ops: &[CompactOp],
        w: usize,
        spec: &MatrixSpec<'_>,
    ) -> Option<Vec<u32>> {
        let n = spec.n();
        if w < n {
            return None;
        }
        let gv = ops.iter().any(|op| op.is_delta() || op.nguard > 0)
            || matches!(spec, MatrixSpec::Signed { data, .. } if data.iter().any(SignedInt::is_negative))
            || matches!(spec, MatrixSpec::Leaf(lm) if matches!(lm.nodes[lm.root], LeafNode::Branch { .. }));
        let (mut roles_arr, mut roles_vec, mut loss, mut gains, mut nd) = ([0u8; 16], Vec::new(), false, 0usize, true);
        let roles: &mut [u8] = if w <= 16 { &mut roles_arr[..w] } else { roles_vec.resize(w, 0); &mut roles_vec };
        if gv {
            for op in ops {
                nd &= !op.is_delta();
                loss |= op.src_slice().len() > op.target_slice().len();
                gains += usize::from(op.src_slice().len() < op.target_slice().len());
                for &s in op.src_slice() { roles[s as usize] |= 1; }
                for &d in op.target_slice() { roles[d as usize] |= 2; }
            }
            if (self.loss && !loss) || self.min_gains > gains || (self.mixed_face && nd) {
                return None;
            }
        }
        let (ps, dirs) = (core::mem::take(&mut self.ps), core::mem::take(&mut self.dirs));
        let fast = find_slots_u64(ops, w, &ps, &dirs, roles, gv, |sl| {
            if !gv { return true; }
            if nd && self.mixed_face { return false; }
            if nd && self.small && spec.n() <= 8 && ops.len() < 1024 { return self.verify_masks(ops, w, sl, spec); }
            mapping_regions(ops, w, spec, sl)
        });
        (self.ps, self.dirs) = (ps, dirs);
        if let Some(res) = fast { return res; }
        let (mut mass, mut cols) = (vec![Nat::ZERO; w], vec![Vec::new(); w]);
        for i in 0..w {
            let mut x = vec![Nat::ZERO; w];
            x[i] = Nat::ONE;
            step_ops_nat(ops, &mut x);
            mass[i] = x.iter().fold(Nat::ZERO, |a, b| a.add_ref(b));
            cols[i] = x;
        }
        let ch: Vec<Vec<usize>> = (0..n)
            .map(|i| {
                (0..w)
                    .filter(|&s| {
                        mass[s] == self.totals[i]
                            && (!gv || (self.dirs[i] & !roles[s]) == 0)
                            && cols[s][s] == self.basis[i][i]
                    })
                    .collect()
            })
            .collect();
        if ch.iter().any(Vec::is_empty) {
            return None;
        }
        let (mut used, mut slots) = (vec![false; w], Vec::with_capacity(n));
        let flags = u8::from(nd) | (u8::from(gv) << 1);
        let env = (&ch, &cols, ops, w, spec, flags);
        #[allow(clippy::type_complexity)]
        fn walk(
            sp: &mut SpecState,
            i: usize,
            env: &(
                &Vec<Vec<usize>>,
                &Vec<Vec<Nat>>,
                &[CompactOp],
                usize,
                &MatrixSpec<'_>,
                u8,
            ),
            used: &mut [bool],
            slots: &mut Vec<u32>,
        ) -> bool {
            let (ch, cols, ops, w, spec, flags) = *env;
            let (nd, gv) = ((flags & 1) != 0, (flags & 2) != 0);
            if i == ch.len() {
                if !gv {
                    return true;
                }
                if (nd && sp.mixed_face)
                    || sp
                        .probes
                        .iter()
                        .any(|(x, y)| !probe_matches(ops, w, slots, x, y))
                {
                    return false;
                }
                if nd && sp.small && spec.n() <= 8 && ops.len() < 1024 {
                    return sp.verify_masks(ops, w, slots, spec);
                }
                return mapping_regions(ops, w, spec, slots);
            }
            for &s in &ch[i] {
                if used[s]
                    || slots.iter().enumerate().any(|(j, &o)| {
                        cols[o as usize][s] != sp.basis[j][i]
                            || cols[s][o as usize] != sp.basis[i][j]
                    })
                {
                    continue;
                }
                used[s] = true;
                slots.push(s as u32);
                if walk(sp, i + 1, env, used, slots) {
                    return true;
                }
                slots.pop();
                used[s] = false;
            }
            false
        }
        walk(self, 0, &env, &mut used, &mut slots).then_some(slots)
    }
}

fn mapping_regions(ops: &[CompactOp], w: usize, spec: &MatrixSpec<'_>, slots: &[u32]) -> bool {
    let n = spec.n();
    let zero = vec![SignedInt::ZERO; n];
    let unit = |idx: usize| {
        let mut v = zero.clone();
        v[idx] = SignedInt::ONE;
        v
    };
    let (mut initial, mut label) = (vec![zero.clone(); w], vec![-1isize; w]);
    for (i, &s) in slots.iter().enumerate() {
        (initial[s as usize], label[s as usize]) = (unit(i), i as isize);
    }
    let mut pending = vec![(
        BTreeMap::new(),
        (0..n).map(|i| (unit(i), false)).collect::<Vec<_>>(),
    )];
    while let Some((given, cone)) = pending.pop() {
        let mat: Vec<SignedInt> = match spec {
            MatrixSpec::Natural(m) => m.data.iter().map(SignedInt::from_nat).collect(),
            MatrixSpec::Signed { data, .. } => data.clone(),
            MatrixSpec::Leaf(lm) => {
                let mut cur = lm.root;
                while let LeafNode::Branch {
                    var,
                    if_zero,
                    if_pos,
                } = lm.nodes[cur]
                {
                    if let Some(&b) = given.get(&var) {
                        cur = if b { if_pos } else { if_zero };
                        continue;
                    }
                    for pos in [true, false] {
                        if let Some(nc) = push_cone(&cone, unit(var as usize), !pos, pos) {
                            let mut ng = given.clone();
                            ng.insert(var, pos);
                            pending.push((ng, nc));
                        }
                    }
                    cur = usize::MAX;
                    break;
                }
                if cur == usize::MAX {
                    continue;
                }
                let LeafNode::Leaf { mat, .. } = &lm.nodes[cur] else {
                    unreachable!()
                };
                mat.data.iter().map(SignedInt::from_nat).collect()
            }
        };
        let mut paths = vec![(0usize, initial.clone(), cone)];
        while let Some((pc, state, c)) = paths.pop() {
            let Some(op) = ops.get(pc) else {
                for (s, a) in state.iter().enumerate() {
                    let mut g = zero.clone();
                    if label[s] >= 0 {
                        let r = label[s] as usize;
                        g[..n].clone_from_slice(&mat[r * n..(r + 1) * n]);
                    }
                    let d = vec_op(&g, a, true);
                    if !d.iter().all(SignedInt::is_zero) {
                        let mut c2 = c.clone();
                        c2.extend([
                            (a.clone(), true),
                            (d.iter().map(SignedInt::neg_ref).collect(), true),
                        ]);
                        if push_cone(&c, d, false, true).is_some() || feasible_regions(c2) {
                            return false;
                        }
                    }
                }
                continue;
            };
            let mut live = Some(c);
            for &g in op.guard_slice() {
                let cc = live.take().unwrap();
                if let Some(ac) = push_cone(&cc, state[g as usize].clone(), true, false) {
                    paths.push((pc + 1, state.clone(), ac));
                }
                live = push_cone(&cc, state[g as usize].clone(), false, true);
                if live.is_none() {
                    break;
                }
            }
            let Some(lc) = live else { continue };
            let push_step = |amt: &[SignedInt], reg, out: &mut Vec<_>| {
                let mut nx = state.clone();
                for &s in op.src_slice() {
                    nx[s as usize] = vec_op(&state[s as usize], amt, true);
                }
                for &t in op.target_slice() {
                    nx[t as usize] = vec_op(&state[t as usize], amt, false);
                }
                out.push((pc + 1, nx, reg));
            };
            let a = &state[op.sources[0] as usize];
            if !op.is_delta() {
                push_step(a, lc, &mut paths);
            } else {
                let (b, d) = (
                    &state[op.sources[1] as usize],
                    vec_op(a, &state[op.sources[1] as usize], true),
                );
                if let Some(f) = push_cone(&lc, d.clone(), true, false) {
                    push_step(a, f, &mut paths);
                }
                if let Some(sec) = push_cone(&lc, d, false, true) {
                    push_step(b, sec, &mut paths);
                }
            }
        }
    }
    true
}

#[must_use]
pub fn verify_d0_leaf_by_mask_bank(
    ops: &[CompactOp],
    width: usize,
    slots: &[u32],
    lm: &LeafMatrix,
) -> Option<bool> {
    if lm.width > 8 || ops.iter().any(CompactOp::is_delta) || slots.len() != lm.width {
        return None;
    }
    let spec = MatrixSpec::Leaf(lm);
    let mut sp = SpecState::build(&spec, false, true);
    (sp.small && lm.width <= 8 && ops.len() < 1024)
        .then(|| sp.verify_masks(ops, width, slots, &spec))
}

#[derive(Clone, Copy, Default)]
struct BranchState {
    depth: usize,
    empty: u64,
    splits: usize,
    sum: u64,
    max: u64,
    l0: L0Meta,
}

struct SearchCtx<'a> {
    spec: &'a MatrixSpec<'a>,
    sp: SpecState,
    limits: Limits,
    radix: u64,
    shapes: Vec<(usize, u8, u8, u8)>,
    shape_cap: usize,
    cfg: SearchConfig,
    best: MatrixSynthesis,
    ceiling: Nat,
    lower: Nat,
    branches: usize,
    aborted: bool,
    path: Vec<CompactOp>,
    row: [SmallVec<[u32; 2]>; 3],
    counts: [u8; 3],
    orig_w: usize,
    needed: usize,
    st: BranchState,
    d0: D0State,
    tt: TranspositionTable,
    digits: [u64; 2],
    prev_l0: L0Meta,
}

impl<'a> SearchCtx<'a> {
    fn can_finish(&self, val: &Nat, w: &Nat, max_w: usize, min_w: usize, needed: usize) -> bool {
        let (rd, rg, rem_l0) = self.st.l0.rem(&self.sp.ps, self.sp.min_gains, self.sp.loss);
        let rem = needed
            .max(rem_l0)
            .max(self.sp.min_rows.saturating_sub(self.st.depth))
            .max(self.sp.min_w.saturating_sub(max_w).div_ceil(self.shape_cap));
        if self.cfg.max_ops.is_some_and(|m| self.st.depth + rem > m) { return false; }
        let d1 = if rem > 0 && rem == rd { self.digits[0] } else if rem > 0 && rem == rg { self.digits[1] } else { 1 };
        can_finish_fast(val, w, &self.ceiling, self.radix, min_w, rem, d1)
    }

    fn extend(&mut self, prefix: &Nat, weight: &Nat, w: usize) {
        let (rd, rg, _) = self.st.l0.rem(&self.sp.ps, self.sp.min_gains, self.sp.loss);
        let (order, split_at) = ordered_shape_indices(&self.shapes, rd > 0, rg > 0);
        let mut pos_in = 0usize;
        while pos_in < order.len() {
            let idx = order[pos_in];
            if self.aborted || self.branches >= self.cfg.max_branches { self.aborted = true; return; }
            self.branches += 1;
            let (pos, s, c, a) = self.shapes[idx];
            let val = prefix.add_ref(&weight.mul_ref(&Nat::from_u64((pos + 1) as u64)));
            if val >= self.ceiling {
                if pos_in < split_at { pos_in = split_at; continue; }
                return;
            }
            pos_in += 1;
            let nw = weight.mul_ref(&Nat::from_u64(self.radix));
            let prev = (self.counts, self.orig_w, self.needed, self.st, self.prev_l0);
            self.prev_l0 = self.st.l0;
            self.st.l0 = self.st.l0.optimistic(s, a);
            let (split, cap) = (self.sp.track && s == 1 && a == 2, self.sp.mass_cap.max(self.sp.peak_cap));
            self.st.splits += usize::from(split);
            if split { self.st.sum = (prev.3.sum + prev.3.max).min(cap); }
            self.st.max = if a > 0 { prev.3.sum } else { prev.3.max };
            self.needed = 0;
            if self.sp.track {
                let (mut sc, mut mc, mut steps) = (self.st.sum, self.st.max, 0);
                while sc < self.sp.mass_cap || mc < self.sp.peak_cap { (sc, mc, steps) = ((sc + mc).min(cap), sc, steps + 1); }
                self.needed = self.sp.splits.saturating_sub(self.st.splits).max(steps);
            }
            let nw_next = nw.mul_ref(&Nat::from_u64((w + 1) as u64));
            if self.can_finish(&val, &nw_next, w + (s + c + a) as usize, w.max((s + c + a) as usize), self.needed) {
                (self.counts, self.orig_w) = ([s, c, a], w);
                self.role(0, w, &val, &nw, SmallVec::new());
            }
            (self.counts, self.orig_w, self.needed, self.st, self.prev_l0) = prev;
        }
    }

    fn try_commit(&mut self, w: usize) {
        if let Some(slots) = self.sp.find_slots(&self.path, w, self.spec) {
            if let Ok(syn) = encode_with_slots(self.path.clone(), &slots, w, self.cfg.max_ops, &self.limits) {
                if syn.pid < self.best.pid {
                    self.ceiling = self.ceiling.clone().min(syn.pid.clone());
                    self.best = syn;
                }
            }
        }
    }

    fn role(&mut self, k: usize, w: usize, base: &Nat, place: &Nat, rem: SmallVec<[u32; 6]>) {
        if self.aborted || base >= &self.ceiling { return; }
        if k == 3 {
            let (saved_st, mut ne, mut enough, mut dis) = (self.st, self.st.empty, true, false);
            if w <= 60 {
                dis = self.row[0].iter().chain(&self.row[1]).any(|&r| (saved_st.empty & (1 << r)) != 0)
                    || (self.row[0].len() == 2 && self.row[1].is_empty()
                        && saved_st.l0.zpairs.is_disjoint(self.row[0][0] as usize, self.row[0][1] as usize));
                if dis && w == self.orig_w { return; }
                if dis { self.st.l0 = self.prev_l0; } else {
                    if self.row[0].len() == 1 && self.row[1].is_empty() { ne |= 1 << self.row[0][0]; }
                    for &t in &self.row[2] { ne &= !(1 << t); }
                }
                if self.sp.active_out > 0 && ne != 0 {
                    enough = (w - (ne & ((1u64 << w) - 1)).count_ones() as usize) >= self.sp.active_out;
                }
            }
            let d0_undo = self.sp.ps.track_d0.then(|| self.d0.apply(self.orig_w, w, self.row[0][0] as usize, &self.row[2]));
            let cap_rem = if self.sp.ps.track_d0 { max_rem_for_budget(base, place, &self.ceiling, self.radix, w) } else { 0 };
            let rem_need = self.needed.max(remaining_ops_lower_bound_d0(&self.d0, w, &self.sp.ps, cap_rem));
            let ok = self.can_finish(base, place, w, w, rem_need)
                && !(self.sp.ps.track_d0 && !self.d0.overflow && self.tt.check_and_insert(
                    self.d0.fingerprint(w), base, place, self.st.depth, self.cfg.max_ops.is_some()));
            if !ok {
                if let Some(u) = d0_undo { self.d0.undo(&u); }
                self.st = saved_st;
                return;
            }
            let nr = L0Meta::step_reach(saved_st.l0.reach, self.orig_w, w, &self.row[0], &self.row[1], &self.row[2], dis);
            self.path.push(make_l0_op(&self.row[0], &self.row[1], &self.row[2]));
            if rem_need == 0 && self.st.l0.rem(&self.sp.ps, self.sp.min_gains, self.sp.loss).2 == 0
                && enough && base >= &self.lower && base < &self.ceiling
                && w >= self.sp.min_w && self.path.len() >= self.sp.min_rows && L0Meta::reach_ok(nr, w, &self.sp.ps)
            {
                self.try_commit(w);
            }
            if self.cfg.max_ops.is_none_or(|m| self.path.len() < m) && base.add_ref(place) < self.ceiling {
                let nz = saved_st.l0.zpairs.after_op(&self.row[0], &self.row[2], !self.row[1].is_empty(), dis);
                let saved_row = core::mem::take(&mut self.row);
                (self.st.depth, self.st.empty, self.st.l0.zpairs, self.st.l0.reach) = (self.st.depth + 1, ne, nz, nr);
                self.extend(base, place, w);
                self.row = saved_row;
            }
            self.path.pop();
            if let Some(u) = d0_undo { self.d0.undo(&u); }
            self.st = saved_st;
            return;
        }
        if self.branches >= self.cfg.max_branches {
            self.aborted = true;
            return;
        }
        self.branches += 1;
        let avail = self.orig_w - rem.len();
        let id_at = |p: usize| {
            rem.iter()
                .fold(p as u32, |acc, &g| acc + u32::from(g <= acc))
        };
        let go = |ctx: &mut Self, old: SmallVec<[u32; 2]>, fresh: usize, val: &Nat, ns: &Nat| {
            let mut g = old.clone();
            g.extend((0..fresh).map(|j| (w + j) as u32));
            ctx.row[k] = g;
            let mut nr = rem.clone();
            nr.extend(old);
            nr.sort_unstable();
            ctx.role(k + 1, w + fresh, val, ns, nr);
        };
        let cnt = self.counts[k] as usize;
        if cnt == 0 {
            go(self, SmallVec::new(), 0, base, place);
            return;
        }
        let drop_only = k == 0 && self.counts[1] == 0 && self.counts[2] == 0 && self.orig_w <= 60;
        let ns0 = place.mul_ref(&Nat::from_u64((avail + 1) as u64));
        go(self, SmallVec::new(), cnt, base, &ns0);
        for p0 in 0..avail {
            let v0 = base.add_ref(&place.mul_ref(&Nat::from_u64((p0 + 1) as u64)));
            if v0 >= self.ceiling {
                break;
            }
            let id0 = id_at(p0);
            if drop_only && (self.st.empty & (1u64 << id0)) != 0 {
                continue;
            }
            if cnt == 1 {
                go(self, SmallVec::from_slice(&[id0]), 0, &v0, &ns0);
                continue;
            }
            let ns1 = ns0.mul_ref(&Nat::from_u64((avail - p0) as u64));
            go(self, SmallVec::from_slice(&[id0]), 1, &v0, &ns1);
            for p1 in (p0 + 1)..avail {
                let v1 = v0.add_ref(&ns0.mul_ref(&Nat::from_u64((p1 - p0) as u64)));
                if v1 >= self.ceiling {
                    break;
                }
                let id1 = id_at(p1);
                if drop_only
                    && ((self.st.empty & (1u64 << id1)) != 0
                        || self.st.l0.zpairs.is_disjoint(id0 as usize, id1 as usize))
                {
                    continue;
                }
                go(self, SmallVec::from_slice(&[id0, id1]), 0, &v1, &ns1);
            }
        }
    }
}

pub(crate) fn canonical_search_with_incumbent(
    spec: MatrixSpec<'_>,
    incumbent: MatrixSynthesis,
    cfg: SearchConfig,
) -> CanonicalSearchResult {
    let alphabet = build_alphabet(None, cfg.allow_delta, !cfg.allow_delta);
    let limits = if cfg.allow_delta {
        Limits::l0()
    } else {
        Limits::d0()
    };
    let mut shapes = Vec::new();
    for a in 0..=2u8 {
        for c in 0..=(2 * u8::from(cfg.allow_guards)) {
            for s in 1..=(1 + u8::from(cfg.allow_delta)) {
                let sid = shape_id(false, s as usize, c as usize, a as usize).unwrap();
                shapes.push((alphabet.iter().position(|&x| x == sid).unwrap(), s, c, a));
            }
        }
    }
    let min_delta_d = shapes
        .iter()
        .filter(|&&(_, s, _, _)| s == 2)
        .map(|&(p, _, _, _)| (p + 1) as u64)
        .min()
        .unwrap_or(1);
    let min_gain_d = shapes
        .iter()
        .filter(|&&(_, s, _, a)| s == 1 && a == 2)
        .map(|&(p, _, _, _)| (p + 1) as u64)
        .min()
        .unwrap_or(1);
    let mut ctx = SearchCtx {
        spec: &spec,
        sp: SpecState::build(&spec, cfg.allow_delta, cfg.allow_guards),
        limits,
        radix: alphabet.len() as u64,
        shapes,
        shape_cap: 3 + usize::from(cfg.allow_delta) + 2 * usize::from(cfg.allow_guards),
        cfg,
        best: incumbent,
        ceiling: Nat::ZERO,
        lower: Nat::ZERO,
        branches: 0,
        aborted: false,
        path: Vec::new(),
        row: Default::default(),
        counts: [0; 3],
        orig_w: 0,
        needed: 0,
        st: BranchState {
            depth: 1,
            sum: 1,
            max: 1,
            ..Default::default()
        },
        d0: D0State::default(),
        tt: TranspositionTable::default(),
        digits: [min_delta_d, min_gain_d],
        prev_l0: L0Meta::default(),
    };
    let (mut lower, mut ceiling) = (Nat::ONE, Nat::from_u64(4096));
    while lower < ctx.best.pid && !ctx.aborted {
        ctx.lower = lower.clone();
        ctx.ceiling = ctx.best.pid.clone().min(ceiling.clone());
        ctx.tt.clear();
        ctx.extend(&Nat::ZERO, &Nat::ONE, 0);
        lower = ceiling.clone();
        ceiling = ceiling.mul_ref(&Nat::from_u64(32));
    }
    CanonicalSearchResult {
        synthesis: ctx.best,
        proved: !ctx.aborted,
        branches: ctx.branches,
    }
}

pub fn canonical_search_matrix(
    mat: &NatMatrix,
    max_ops: Option<usize>,
    max_branches: usize,
) -> Result<CanonicalSearchResult, EvalError> {
    let cfg = SearchConfig {
        allow_delta: false,
        allow_guards: false,
        max_ops,
        max_branches,
    };
    Ok(canonical_search_with_incumbent(
        MatrixSpec::Natural(mat),
        synthesize_matrix(mat, max_ops)?,
        cfg,
    ))
}

pub fn canonical_search_signed(
    n: usize,
    data: &[i64],
    max_ops: Option<usize>,
    max_branches: usize,
) -> Result<CanonicalSearchResult, EvalError> {
    let spec = MatrixSpec::Signed {
        n,
        data: data.iter().copied().map(SignedInt::from_i64).collect(),
    };
    let cfg = SearchConfig {
        allow_delta: true,
        allow_guards: false,
        max_ops,
        max_branches,
    };
    Ok(canonical_search_with_incumbent(
        spec,
        synthesize_signed_matrix(n, data, max_ops)?,
        cfg,
    ))
}

pub fn canonical_search_leaf(
    lm: &LeafMatrix,
    max_ops: Option<usize>,
    max_branches: usize,
) -> Result<CanonicalSearchResult, EvalError> {
    let ag = matches!(lm.nodes[lm.root], LeafNode::Branch { .. });
    let cfg = SearchConfig {
        allow_delta: false,
        allow_guards: ag,
        max_ops,
        max_branches,
    };
    Ok(canonical_search_with_incumbent(
        MatrixSpec::Leaf(lm),
        synthesize_leaf_matrix(lm, max_ops)?,
        cfg,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::d0::leaf_matrix::parse_leaf_matrix;
    use blind_codec::{decode, encode, Node, Row};

    #[test]
    fn canonical_41_vs_151_and_minimal_proofs() {
        let enc = |s: &[u32], t: &[u32]| {
            let h = Row::new(&[0u32][..], SmallVec::new(), SmallVec::new());
            let body = vec![Node::Ordinary(Row::new(s, SmallVec::new(), t))];
            encode(&[Node::Call { header: h, body }], &Limits::default())
                .unwrap()
                .0
        };
        assert_eq!(
            (enc(&[1, 2], &[]), enc(&[1], &[2])),
            (Nat::from_u64(41), Nat::from_u64(151))
        );
        let r0 = canonical_search_matrix(&NatMatrix::identity(1), None, 50_000).unwrap();
        let r1 = canonical_search_signed(1, &[1], None, 50_000).unwrap();
        let diff = canonical_search_signed(2, &[1, -1, -1, 1], None, 50_000).unwrap();
        let lm =
            parse_leaf_matrix("lm(width=2) { if v0 ? [[1,0],[0,0]] : [[1,0],[0,1]] }").unwrap();
        let rl = canonical_search_leaf(&lm, None, 50_000).unwrap();
        assert!(r0.proved && r0.synthesis.ops.len() == 1 && r0.synthesis.auxiliaries == 1);
        assert!(r1.proved && r1.synthesis.ops.len() == 1 && r1.synthesis.ops[0].is_delta());
        assert!(r1.synthesis.pid < r0.synthesis.pid);
        assert!(diff.proved && diff.synthesis.ops.len() == 1 && diff.synthesis.auxiliaries == 0);
        assert!(rl.proved && rl.synthesis.ops.len() == 1 && rl.synthesis.auxiliaries == 0);
        assert!(decode(&rl.synthesis.pid, &Limits::d0(), None).is_ok());
    }

    #[test]
    fn guard_mask_bank_radix_b_verifier_parity() {
        let s = "lm(width=3) { if v0 ? (if v1 ? [[2,1,0],[0,3,1],[0,0,1]] : [[1,0,0],[0,2,0],[0,0,1]]) : [[1,0,0],[0,1,0],[0,0,0]] }";
        let lm = parse_leaf_matrix(s).unwrap();
        let wrong = parse_leaf_matrix(&s.replacen("[0,3,1]", "[0,4,1]", 1)).unwrap();
        let syn = synthesize_leaf_matrix(&lm, None).unwrap();
        let ir = blind_ir::lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
        let ok = verify_d0_leaf_by_mask_bank(&syn.ops, syn.width, &[0, 1, 2], &lm);
        let ir_ok =
            verify_d0_leaf_by_mask_bank(ir.flat_ops().unwrap(), ir.width, &syn.indexmap, &lm);
        let bad = verify_d0_leaf_by_mask_bank(&syn.ops, syn.width, &[0, 1, 2], &wrong);
        assert_eq!((ok, ir_ok, bad), (Some(true), Some(true), Some(false)));
    }
}
