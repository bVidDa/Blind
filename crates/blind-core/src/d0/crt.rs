use blind_bigint::BitBudget;
use blind_ir::{CompactOp, Hasher128};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::support::{MaskKey, SupportHash, SupportMatrix};
use crate::types::EvalError;

/// Compute `(watch_zero_mask, enable_conjunctions)` detecting mask entries that alter `cur_u64`'s active ops.
fn push_uniq(v: &mut SmallVec<[u64; 16]>, x: u64) {
    if !v.contains(&x) {
        v.push(x);
    }
}

#[must_use]
pub fn compute_face_watches_u64(ops: &[CompactOp], cur_u64: u64) -> (u64, SmallVec<[u64; 16]>) {
    let (mut pos, mut wz, mut fc) = (cur_u64, 0u64, SmallVec::<[u64; 16]>::new());
    let mut cone: [u64; 64] = core::array::from_fn(|i| 1u64 << i);
    for op in ops {
        let gs = op.guard_slice();
        let active = gs.iter().all(|&g| ((pos >> g) & 1) != 0);
        if !gs.is_empty() {
            if active {
                gs.iter().for_each(|&g| wz |= cone[g as usize] & cur_u64);
            } else {
                let mut prod = 1usize;
                let union = gs.iter().fold(0u64, |u, &g| {
                    let c = cone[g as usize];
                    prod = prod.saturating_mul(c.count_ones() as usize);
                    u | c
                });
                if (1..=16).contains(&prod) {
                    let mut conjs: SmallVec<[u64; 16]> = smallvec::smallvec![0u64];
                    for &g in gs {
                        let (mut vc, prev) = (cone[g as usize], core::mem::take(&mut conjs));
                        while vc != 0 {
                            let bit = 1u64 << vc.trailing_zeros();
                            vc &= vc - 1;
                            prev.iter().for_each(|&c| conjs.push(c | bit));
                        }
                    }
                    conjs.into_iter().for_each(|c| push_uniq(&mut fc, c));
                } else if prod > 0 {
                    wz |= union & cur_u64;
                    let mut z = union & !cur_u64;
                    while z != 0 {
                        push_uniq(&mut fc, 1u64 << z.trailing_zeros());
                        z &= z - 1;
                    }
                }
            }
        }
        if active {
            let s = op.sources[0] as usize;
            let (sc, sp) = (core::mem::replace(&mut cone[s], 0), (pos >> s) & 1);
            pos &= !(1u64 << s);
            for &t in op.target_slice() {
                pos |= sp << t;
                cone[t as usize] |= sc;
            }
        }
    }
    (wz, fc)
}

/// Maximum local orbit length (`mu + period`) per connected component before literal fallback.
pub const MAX_COMP_ORBIT: usize = 4096;
/// Maximum candidate residue combinations kept while folding CRT across components.
pub const MAX_CRT_COMBINATIONS: usize = 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrtQueryResult {
    HitAt(u64),
    ProvenNever,
    NoneInWindow,
    TooComplex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrtQueryResult128 {
    HitAt(u128),
    ProvenNever,
    NoneInWindow,
    TooComplex,
}

#[derive(Debug, Clone)]
struct ComponentOrbit {
    cm: u64,
    mu: usize,
    p: usize,
    masks: Vec<u64>,
    por: u64,
    pand: u64,
}

impl ComponentOrbit {
    #[inline]
    fn mask_at(&self, t: u128) -> u64 {
        let mu = self.mu as u128;
        let idx = if t < mu {
            t as usize
        } else if self.p == 1 {
            self.mu
        } else if t <= u64::MAX as u128 {
            self.mu + ((t as u64 - self.mu as u64) % (self.p as u64)) as usize
        } else {
            self.mu + ((t - mu) % (self.p as u128)) as usize
        };
        self.masks[idx]
    }
}

/// Component-factored local orbit summary and exact CRT solver for `width <= 64`.
#[derive(Debug, Clone)]
pub struct ComponentOrbitPlan {
    width: usize,
    valid_mask: u64,
    mu_max: usize,
    components: Vec<ComponentOrbit>,
}

impl ComponentOrbitPlan {
    /// Factor `smat` (`width <= 64`) into connected components and compute local orbits from `start_mask`.
    #[must_use]
    pub fn from_support_u64(smat: &SupportMatrix, width: usize, start_mask: u64) -> Option<Self> {
        if !(2..=64).contains(&width) {
            return None;
        }
        let valid_mask = u64::MAX >> (64 - width);
        let mut adj = [0u64; 64];
        for (c, col_key) in smat.cols_reach.iter().enumerate().take(width) {
            let mut reach = col_key.words[0] & valid_mask;
            adj[c] |= reach;
            while reach != 0 {
                adj[reach.trailing_zeros() as usize] |= 1u64 << c;
                reach &= reach - 1;
            }
        }
        let (mut comp_masks, mut unvisited) = (SmallVec::<[u64; 16]>::new(), valid_mask);
        while unvisited != 0 {
            let (mut comp, mut front) = (0u64, 1u64 << unvisited.trailing_zeros());
            unvisited &= !front;
            while front != 0 {
                comp |= front;
                let mut next = 0u64;
                while front != 0 {
                    next |= adj[front.trailing_zeros() as usize];
                    front &= front - 1;
                }
                front = next & unvisited;
                unvisited &= !front;
            }
            comp_masks.push(comp);
        }
        if comp_masks.len() < 2 {
            return None;
        }
        let (mut components, mut mu_max) = (Vec::with_capacity(comp_masks.len()), 0usize);
        for cm in comp_masks {
            let orbit = build_component_orbit(smat, cm, start_mask & cm)?;
            mu_max = mu_max.max(orbit.mu);
            components.push(orbit);
        }
        Some(Self {
            width,
            valid_mask,
            mu_max,
            components,
        })
    }

    #[must_use]
    pub fn mu_max(&self) -> usize {
        self.mu_max
    }

    #[must_use]
    pub fn component_count(&self) -> usize {
        self.components.len()
    }

    #[inline]
    #[must_use]
    pub fn mask_at(&self, t: u64) -> u64 {
        self.components
            .iter()
            .fold(0u64, |acc, c| acc | c.mask_at(t as u128))
    }

    #[must_use]
    pub fn earliest_any_event(
        &self,
        min_t: u64,
        max_t: u64,
        sb: Option<usize>,
        trig: &[u64],
    ) -> CrtQueryResult {
        match self.earliest_any_event_u128(min_t as u128, max_t as u128, sb, 0, trig) {
            CrtQueryResult128::HitAt(t) => CrtQueryResult::HitAt(t as u64),
            CrtQueryResult128::ProvenNever => CrtQueryResult::ProvenNever,
            CrtQueryResult128::NoneInWindow => CrtQueryResult::NoneInWindow,
            CrtQueryResult128::TooComplex => CrtQueryResult::TooComplex,
        }
    }

    #[must_use]
    pub fn earliest_any_event_u128(
        &self,
        min_t: u128,
        max_t: u128,
        sb: Option<usize>,
        wz: u64,
        trig: &[u64],
    ) -> CrtQueryResult128 {
        use CrtQueryResult128::*;
        if min_t > max_t {
            return NoneInWindow;
        }
        let sb_m = sb.filter(|&s| s < self.width).map_or(0, |s| 1u64 << s);
        let all_zero = (wz & self.valid_mask) | sb_m;
        let (mut best, mut beyond) = (None::<u128>, false);
        let upd = |b: &mut Option<u128>, bey: &mut bool, t: u128| {
            if t <= max_t {
                *b = Some(b.map_or(t, |p| p.min(t)));
            } else {
                *bey = true;
            }
            t == min_t
        };
        for c in self.components.iter().filter(|c| (all_zero & c.cm) != 0) {
            let h = earliest_in_component(c, all_zero & c.cm, false, min_t, best);
            if h.is_some_and(|t| upd(&mut best, &mut beyond, t)) {
                return HitAt(min_t);
            }
        }
        for &req in trig {
            if (req & !self.valid_mask) != 0 {
                continue;
            }
            if req == 0 {
                return HitAt(min_t);
            }
            let con: SmallVec<[usize; 16]> = (0..self.components.len())
                .filter(|&i| (req & self.components[i].cm) != 0)
                .collect();
            let hit = if con.len() == 1 {
                let c = &self.components[con[0]];
                earliest_in_component(c, req & c.cm, true, min_t, best)
            } else if let Ok(h) = self.solve_conjunction_crt(req, &con, min_t, best) {
                h
            } else {
                return TooComplex;
            };
            if hit.is_some_and(|t| upd(&mut best, &mut beyond, t)) {
                return HitAt(min_t);
            }
        }
        let fb = if beyond { NoneInWindow } else { ProvenNever };
        best.map_or(fb, HitAt)
    }

    fn solve_conjunction_crt(
        &self,
        req: u64,
        con: &[usize],
        min_t: u128,
        cutoff: Option<u128>,
    ) -> Result<Option<u128>, ()> {
        let mu_max = con
            .iter()
            .map(|&j| self.components[j].mu)
            .max()
            .unwrap_or(0) as u128;
        for t in min_t..cutoff.map_or(mu_max, |c| mu_max.min(c)) {
            if con.iter().all(|&j| {
                let c = &self.components[j];
                (c.mask_at(t) & (req & c.cm)) == (req & c.cm)
            }) {
                return Ok(Some(t));
            }
        }
        if cutoff.is_some_and(|c| c <= mu_max) {
            return Ok(None);
        }
        let mut comp_res: SmallVec<[(u64, SmallVec<[u64; 8]>); 16]> = SmallVec::new();
        for &j in con {
            let c = &self.components[j];
            let (rj, p) = (req & c.cm, c.p as u64);
            if (c.por & rj) != rj {
                return Ok(None);
            }
            let res: SmallVec<[u64; 8]> = (0..c.p)
                .filter(|&o| (c.masks[c.mu + o] & rj) == rj)
                .map(|o| ((c.mu + o) as u64) % p)
                .collect();
            if res.is_empty() {
                return Ok(None);
            }
            comp_res.push((p, res));
        }
        comp_res.sort_unstable_by_key(|(p, r)| (r.len(), *p));
        let mut acc = vec![(0u128, 1u128)];
        for (p2, res2) in &comp_res {
            let mut next = Vec::new();
            for &(r1, m1) in &acc {
                for &r2 in res2 {
                    if let Some(pair) = crt_pair(r1, m1, r2, *p2)? {
                        if next.len() >= MAX_CRT_COMBINATIONS {
                            return Err(());
                        }
                        next.push(pair);
                    }
                }
            }
            if next.is_empty() {
                return Ok(None);
            }
            acc = next;
        }
        let start_p = min_t.max(mu_max);
        acc.into_iter().try_fold(None::<u128>, |best, (r, lcm)| {
            let t = if start_p <= r {
                r
            } else {
                let kl = (start_p - r).div_ceil(lcm).checked_mul(lcm);
                kl.and_then(|k| r.checked_add(k)).ok_or(())?
            };
            Ok(Some(best.map_or(t, |p| p.min(t))))
        })
    }
}

fn build_component_orbit(sm: &SupportMatrix, cm: u64, st: u64) -> Option<ComponentOrbit> {
    let (masks, mu) = if st == 0 {
        (vec![0], 0)
    } else {
        let (mut m, mut seen, mut cur) = (Vec::with_capacity(64), FxHashMap::default(), st);
        let mu = loop {
            if let Some(&prev_t) = seen.get(&cur) {
                break prev_t;
            }
            if m.len() >= MAX_COMP_ORBIT {
                return None;
            }
            seen.insert(cur, m.len());
            m.push(cur);
            cur = sm.step_u64(cur);
        };
        (m, mu)
    };
    let (por, pand) = masks[mu..]
        .iter()
        .fold((0u64, cm), |(o, a), &m| (o | m, a & m));
    Some(ComponentOrbit {
        cm,
        mu,
        p: masks.len() - mu,
        masks,
        por,
        pand,
    })
}

fn earliest_in_component(
    comp: &ComponentOrbit,
    mask: u64,
    want_ones: bool,
    min_t: u128,
    cutoff: Option<u128>,
) -> Option<u128> {
    let hit = |m: u64| ((m & mask) == mask) == want_ones;
    let mu = comp.mu as u128;
    for t in min_t..cutoff.map_or(mu, |c| mu.min(c)) {
        if hit(comp.masks[t as usize]) {
            return Some(t);
        }
    }
    let pm = if want_ones { comp.por } else { comp.pand };
    let start_p = min_t.max(mu);
    if ((pm & mask) == mask) != want_ones || cutoff.is_some_and(|c| start_p >= c) {
        return None;
    }
    let p = comp.p as u128;
    (0..p)
        .map(|o| start_p + o)
        .take_while(|&t| cutoff.is_none_or(|c| t < c))
        .find(|&t| hit(comp.masks[comp.mu + ((t - mu) % p) as usize]))
}

/// Exact CRT combination of `t ≡ r1 (mod m1)` and `t ≡ r2 (mod m2)`, where `m2 <= MAX_COMP_ORBIT`.
fn crt_pair(r1: u128, m1: u128, r2: u64, m2: u64) -> Result<Option<(u128, u128)>, ()> {
    let (m2_128, m2_i) = (m2 as u128, m2 as i64);
    let (g, x, _) = extended_gcd((m1 % m2_128) as i64, m2_i);
    let diff = (r2 as i64) - (r1 % m2_128) as i64;
    if diff % g != 0 {
        return Ok(None);
    }
    let m2_g = m2_i / g;
    let k = ((diff / g).rem_euclid(m2_g) * x.rem_euclid(m2_g)).rem_euclid(m2_g) as u128;
    let lcm = m1.checked_mul(m2_g as u128).ok_or(())?;
    Ok(Some((r1 + k * m1, lcm)))
}

#[inline]
fn extended_gcd(a: i64, b: i64) -> (i64, i64, i64) {
    let (mut old_r, mut r, mut old_s, mut s, mut old_t, mut t) = (a, b, 1i64, 0i64, 0i64, 1i64);
    while r != 0 {
        let q = old_r / r;
        (old_r, r) = (r, old_r - q * r);
        (old_s, s) = (s, old_s - q * s);
        (old_t, t) = (t, old_t - q * t);
    }
    (old_r, old_s, old_t)
}

#[derive(Clone, Debug)]
pub(crate) struct RelayNode {
    pub len: u128,
    cols: [u64; 64],
    sc: Option<[u64; 64]>,
    am: u64,
    w: Vec<(u64, SmallVec<[u64; 16]>)>,
    ch: Vec<(usize, u128)>,
}

#[inline]
pub(crate) fn mat_step_u64(cols: &[u64; 64], mut x: u64) -> u64 {
    let mut out = 0u64;
    while x != 0 {
        out |= cols[x.trailing_zeros() as usize];
        x &= x - 1;
    }
    out
}

fn mat_mul_u64(b: &[u64; 64], a: &[u64; 64], w: usize) -> [u64; 64] {
    let mut out = [0u64; 64];
    (0..w).for_each(|c| out[c] = mat_step_u64(b, a[c]));
    out
}

fn mat_pow_u64(base: &[u64; 64], mut exp: u128, w: usize) -> [u64; 64] {
    let (mut acc, mut b) = (core::array::from_fn(|i| 1u64 << i), *base);
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = mat_mul_u64(&b, &acc, w);
        }
        exp >>= 1;
        if exp > 0 {
            b = mat_mul_u64(&b, &b, w);
        }
    }
    acc
}

pub(crate) fn cols_to_support(cols: &[u64; 64], width: usize) -> SupportMatrix {
    let mut h = Hasher128::new();
    h.write_u64(width as u64);
    let mut cols_reach = Vec::with_capacity(width);
    for (c, &col) in cols[..width].iter().enumerate() {
        let mut x = col;
        while x != 0 {
            h.write_u64((x.trailing_zeros() as usize * width + c) as u64);
            x &= x - 1;
        }
        cols_reach.push(MaskKey::from_u64(col));
    }
    SupportMatrix {
        width,
        cols_reach,
        hash: SupportHash(h.finish().0),
    }
}

#[derive(Clone, Debug)]
pub(crate) struct FacePowerPlan {
    edges: [u8; 64],
    cycle_of: [(u8, u16); 64],
    cycles: Vec<Vec<u8>>,
    ncm: u64,
}

impl FacePowerPlan {
    pub fn from_support_u64(smat: &SupportMatrix) -> Option<Self> {
        let w = smat.width;
        if w > 64 {
            return None;
        }
        let mut plan = Self {
            edges: [u8::MAX; 64],
            cycle_of: [(u8::MAX, 0); 64],
            cycles: Vec::new(),
            ncm: 0,
        };
        for (i, c) in smat.cols_reach.iter().enumerate() {
            let cw = c.words[0];
            if cw.count_ones() > 1 {
                return None;
            }
            if cw != 0 {
                plan.edges[i] = cw.trailing_zeros() as u8;
            }
        }
        let mut st = [0u8; 64];
        for s in 0..w {
            let (mut path, mut cur) = (SmallVec::<[u8; 64]>::new(), s);
            while st[cur] == 0 {
                st[cur] = 1;
                path.push(cur as u8);
                if plan.edges[cur] == u8::MAX {
                    break;
                }
                cur = plan.edges[cur] as usize;
            }
            if st[cur] == 1 && plan.edges[cur] != u8::MAX {
                let cs = path.iter().position(|&v| v as usize == cur).unwrap();
                let (cyc, cid) = (path[cs..].to_vec(), plan.cycles.len() as u8);
                cyc.iter()
                    .enumerate()
                    .for_each(|(p, &n)| plan.cycle_of[n as usize] = (cid, p as u16));
                plan.cycles.push(cyc);
            }
            path.into_iter().for_each(|v| st[v as usize] = 2);
        }
        plan.ncm = (0..w).fold(0u64, |m, i| {
            m | (u64::from(plan.cycle_of[i].0 == u8::MAX) << i)
        });
        Some(plan)
    }

    #[inline]
    pub fn hit1(&self, mut cur_w0: u64, target: usize) -> Option<Option<u64>> {
        if (cur_w0 & self.ncm) != 0 {
            return None;
        }
        let (tcid, tpos) = self.cycle_of[target];
        if tcid == u8::MAX {
            return Some(None);
        }
        let (l, mut best) = (self.cycles[tcid as usize].len() as u32, u32::MAX);
        while cur_w0 != 0 {
            let j = cur_w0.trailing_zeros() as usize;
            cur_w0 &= cur_w0 - 1;
            let (cid, jpos) = self.cycle_of[j];
            if cid == tcid {
                let d = tpos as u32 + l - 1 - jpos as u32;
                best = best.min(if d >= l { d - l + 1 } else { d + 1 });
            }
        }
        Some((best != u32::MAX).then_some(best as u64))
    }

    #[inline]
    pub fn try_apply_u64(
        &self,
        x: &mut [u64],
        mut act: u64,
        jump: u64,
        b: &BitBudget,
    ) -> Option<Result<u64, EvalError>> {
        if act.count_ones() > 16 || b.max_value_bits.is_some_and(|m| m < 64) {
            return None;
        }
        let (mut mv, mut nm, mut m) = ([(0u8, 0u64); 16], 0usize, act);
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            m &= m - 1;
            if x[j] >= (1u64 << 59) {
                return None;
            }
            let (mut cur, mut rem) = (j, jump);
            while rem > 0 && self.cycle_of[cur].0 == u8::MAX && self.edges[cur] != u8::MAX {
                cur = self.edges[cur] as usize;
                rem -= 1;
            }
            if rem == 0 || self.cycle_of[cur].0 != u8::MAX {
                let d = if rem == 0 {
                    cur as u8
                } else {
                    let (cid, pos) = self.cycle_of[cur];
                    let cyc = &self.cycles[cid as usize];
                    let (l, r) = (cyc.len(), rem as usize);
                    let idx = if l == 1 {
                        0
                    } else {
                        pos as usize + if r < l { r } else { r % l }
                    };
                    cyc[if idx >= l { idx - l } else { idx }]
                };
                mv[nm] = (d, x[j]);
                nm += 1;
            }
        }
        while act != 0 {
            x[act.trailing_zeros() as usize] = 0;
            act &= act - 1;
        }
        let mut nw0 = 0u64;
        for &(d, v) in &mv[..nm] {
            x[d as usize] += v;
            nw0 |= 1u64 << d;
        }
        Some(Ok(nw0))
    }
}

struct RelayQueryCtx<'a> {
    nodes: &'a [RelayNode],
    plan: &'a ComponentOrbitPlan,
    w: usize,
    m: [u64; 3],
    trig: &'a [u64],
    max_r: u128,
    best: Option<u128>,
    bey: bool,
}

impl RelayQueryCtx<'_> {
    fn query(&mut self, prefix: &[u64; 64], wz: u64, fc: &[u64]) -> Option<()> {
        if wz == 0 && fc.is_empty() {
            return Some(());
        }
        let mut rm = [0u64; 64];
        for (c, &col) in prefix[..self.w].iter().enumerate() {
            let mut x = col;
            while x != 0 {
                rm[x.trailing_zeros() as usize] |= 1u64 << c;
                x &= x - 1;
            }
        }
        let map_m = |mut m: u64| -> Option<(bool, u64)> {
            let mut out = 0u64;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                if (rm[b] & self.m[0]) == 0 {
                    let v = rm[b] & self.m[1];
                    if v == 0 {
                        return Some((true, 0));
                    }
                    if v.count_ones() != 1 {
                        return None;
                    }
                    out |= v;
                }
            }
            Some((false, out))
        };
        let (imm, wz_q) = map_m(wz)?;
        if imm {
            return None;
        }
        let mut fc_q: SmallVec<[u64; 16]> = SmallVec::new();
        for &req in fc {
            let (dead, ro) = map_m(req)?;
            if !dead {
                if ro == 0 {
                    return None;
                }
                push_uniq(&mut fc_q, ro);
            }
        }
        if wz_q == 0 && fc_q.is_empty() {
            return Some(());
        }
        use CrtQueryResult128::*;
        let p = self.plan;
        match p.earliest_any_event_u128(0, self.max_r, None, wz_q, &fc_q) {
            HitAt(0) | TooComplex => return None,
            HitAt(r) => self.best = Some(self.best.map_or(r, |p| p.min(r))),
            NoneInWindow => self.bey = true,
            ProvenNever => {}
        }
        Some(())
    }

    fn scan(&mut self, node_id: usize, prefix: &mut [u64; 64], var: &mut u64) -> Option<()> {
        for &(ch_id, ch_cnt) in &self.nodes[node_id].ch {
            let ch = &self.nodes[ch_id];
            if (*var & ch.am) == 0 {
                let const_or = mat_step_u64(prefix, self.m[0]) | ch.am;
                for (wz, fc) in &ch.w {
                    let mut fc_v: SmallVec<[u64; 16]> = SmallVec::new();
                    for &req in fc.iter().chain(self.trig) {
                        let (rv, rc) = (req & *var, req & !*var);
                        if rv != 0 && (const_or & rc) == rc {
                            push_uniq(&mut fc_v, rv);
                        }
                    }
                    self.query(prefix, (wz | self.m[2]) & *var, &fc_v)?;
                }
            } else if ch.ch.is_empty() {
                let ((wz, fc), a) = (&ch.w[0], ch.sc.as_ref().unwrap());
                let (mut reach, mut nx) = (0u64, *var);
                while nx != reach {
                    reach = nx;
                    nx = reach | mat_step_u64(a, reach);
                }
                let wb = *wz | self.m[2] | fc.iter().chain(self.trig).fold(0, |x, &r| x | r);
                if (reach & wb) != 0 {
                    if ch.len > 64 {
                        return None;
                    }
                    let mut fc_all = fc.clone();
                    self.trig.iter().for_each(|&r| push_uniq(&mut fc_all, r));
                    let mut sp = *prefix;
                    for s in 0..ch.len {
                        self.query(&sp, *wz | self.m[2], &fc_all)?;
                        if s + 1 < ch.len {
                            sp = mat_mul_u64(a, &sp, self.w);
                        }
                    }
                }
            } else if ch_cnt == 1 {
                self.scan(ch_id, prefix, var)?;
                continue;
            } else {
                return None;
            }
            let ch_pow = mat_pow_u64(&ch.cols, ch_cnt, self.w);
            *prefix = mat_mul_u64(&ch_pow, prefix, self.w);
            *var = mat_step_u64(&ch_pow, *var);
        }
        Some(())
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn solve_relay_cycles(
    nodes: &[RelayNode],
    node_id: usize,
    w: usize,
    w0: u64,
    prev_w0: u64,
    max_r: u128,
    sv: Option<usize>,
    trig: &[u64],
) -> Option<(u128, bool, SupportMatrix)> {
    use CrtQueryResult128::*;
    let smat = cols_to_support(&nodes[node_id].cols, w);
    let plan = ComponentOrbitPlan::from_support_u64(&smat, w, w0)?;
    let cm = plan
        .components
        .iter()
        .filter(|c| c.mu == 0 && c.p == 1)
        .fold(0u64, |a, c| a | c.cm);
    if (w0 & cm) != (prev_w0 & cm) {
        return None;
    }
    let m = [w0 & cm, plan.valid_mask & !cm, sv.map_or(0, |b| 1u64 << b)];
    let mut ctx = RelayQueryCtx {
        nodes,
        plan: &plan,
        w,
        m,
        trig,
        max_r,
        best: None,
        bey: false,
    };
    let (mut prefix, mut var) = (core::array::from_fn(|i| 1u64 << i), m[1]);
    ctx.scan(node_id, &mut prefix, &mut var)?;
    let (k, is_never) = match plan.earliest_any_event_u128(1, max_r, sv, 0, trig) {
        HitAt(r) => (ctx.best.map_or(r, |b| b.min(r)), false),
        NoneInWindow => (ctx.best.unwrap_or(max_r), false),
        ProvenNever => (ctx.best.unwrap_or(max_r), ctx.best.is_none() && !ctx.bey),
        TooComplex => return None,
    };
    Some((k, is_never, smat))
}

#[derive(Default)]
pub(crate) struct RelayStack {
    pub nodes: Vec<RelayNode>,
    prim_map: FxHashMap<(SupportHash, u128, u64, u64), usize>,
    comp_map: FxHashMap<Vec<(usize, u128)>, usize>,
    pub stack: Vec<(u64, u128, u64, u64, usize, u128)>,
}

fn fc_hash(fc: &[u64]) -> u64 {
    fc.iter()
        .fold(0u64, |h, &r| h.wrapping_mul(0x9e3779b97f4a7c15) ^ r)
}

impl RelayStack {
    pub fn push_raw(&mut self, sh: [u8; 16], len: u128, fk: u64, w0: u64, wz: u64, fc: &[u64]) {
        if self.stack.len() > 256 {
            self.stack.drain(..128);
        }
        let sh0 = u64::from_le_bytes(sh[..8].try_into().unwrap());
        let tag = sh0 ^ wz.wrapping_mul(0x517cc1b727220a95) ^ fc_hash(fc);
        self.stack.push((tag, len, fk, w0, usize::MAX, 1));
    }

    pub fn intern_prim(
        &mut self,
        smat: &SupportMatrix,
        am: u64,
        len: u128,
        wz: u64,
        fc: SmallVec<[u64; 16]>,
    ) -> usize {
        let key = (smat.hash, len, wz, fc_hash(&fc));
        if let Some(&id) = self
            .prim_map
            .get(&key)
            .filter(|&&i| self.nodes[i].w[0].1 == fc)
        {
            return id;
        }
        let mut sc = [0u64; 64];
        for (c, col) in smat.cols_reach.iter().enumerate() {
            sc[c] = col.words[0];
        }
        let id = self.nodes.len();
        self.nodes.push(RelayNode {
            len,
            cols: mat_pow_u64(&sc, len, smat.width),
            sc: Some(sc),
            am,
            w: vec![(wz, fc)],
            ch: Vec::new(),
        });
        self.prim_map.insert(key, id);
        id
    }

    pub fn intern_comp(&mut self, start: usize, end: usize, w: usize) -> Option<usize> {
        let key: Vec<(usize, u128)> = self.stack[start..end].iter().map(|e| (e.4, e.5)).collect();
        if let Some(&id) = self.comp_map.get(&key) {
            return Some(id);
        }
        let mut len = 0u128;
        for &(cid, cnt) in &key {
            len = len.checked_add(self.nodes[cid].len.checked_mul(cnt)?)?;
        }
        let f = &self.nodes[key[0].0];
        let (mut cols, mut am, mut ws) = (mat_pow_u64(&f.cols, key[0].1, w), f.am, f.w.clone());
        for &(cid, cnt) in &key[1..] {
            let cn = &self.nodes[cid];
            cols = mat_mul_u64(&mat_pow_u64(&cn.cols, cnt, w), &cols, w);
            am |= cn.am;
            cn.w.iter().for_each(|it| {
                if !ws.contains(it) {
                    ws.push(it.clone());
                }
            });
        }
        if !cols[..w].iter().all(|c| c.count_ones() <= 1) {
            return None;
        }
        let id = self.nodes.len();
        self.nodes.push(RelayNode {
            len,
            cols,
            sc: None,
            am,
            w: ws,
            ch: key.clone(),
        });
        self.comp_map.insert(key, id);
        Some(id)
    }
}

#[cfg(test)]
mod tests {
    use {
        super::*,
        crate::d0::{guard_flow::GuardFlowPlan, support::MaskKey},
        crate::types::StopResult,
        blind_bigint::Nat,
        std::sync::Arc,
    };

    fn cyc_plan(cycles: &[usize], extra: usize) -> Option<ComponentOrbitPlan> {
        let total = cycles.iter().sum::<usize>() + extra;
        let (mut cols, mut start, mut off) = ([0u64; 64], 0u64, 0usize);
        for &l in cycles {
            start |= 1u64 << off;
            (0..l).for_each(|i| cols[off + i] = 1u64 << (off + (i + 1) % l));
            off += l;
        }
        if extra > 0 {
            start |= 1u64 << off;
            (0..extra - 1).for_each(|i| cols[off + i] = 1u64 << (off + i + 1));
        }
        ComponentOrbitPlan::from_support_u64(&cols_to_support(&cols, total), total, start)
    }

    fn cyc_ops(ops: &mut Vec<CompactOp>, st: u32, len: u32, g: Option<u32>) {
        let gs: &[u32] = g.as_slice();
        for i in (0..len).rev() {
            ops.push(CompactOp::from_slices(&[st + i], gs, &[st + (i + 1) % len]));
        }
    }

    #[test]
    fn crt_unit_queries() {
        use CrtQueryResult::*;
        let a = |p: &ComponentOrbitPlan, hi, sb, m: u64, exp| {
            assert_eq!(p.earliest_any_event(1, hi, sb, &[m]), exp);
        };
        let p4 = cyc_plan(&[11, 13, 17, 23], 0).unwrap();
        let r4 = (1 << 10) | (1 << 23) | (1 << 40) | (1 << 63);
        a(&p4, 100_000, None, r4, HitAt(55_912));
        a(&p4, 50_000, None, r4, NoneInWindow);
        let pnc = cyc_plan(&[14, 18, 24], 0).unwrap();
        let rnc = (1 << 13) | (1 << 31) | (1 << 55);
        assert_eq!((pnc.component_count(), pnc.mu_max()), (3, 0));
        a(&pnc, 10_000, None, rnc, HitAt(503));
        a(&pnc, 10_000, None, (1 << 13) | (1 << 30), ProvenNever);
        let (pp, req) = (cyc_plan(&[3, 5], 4).unwrap(), (1u64 << 2) | (1u64 << 7));
        assert_eq!((pp.component_count(), pp.mu_max()), (3, 4));
        a(&pp, 100, None, req, HitAt(14));
        a(&pp, 100, Some(8), req, HitAt(1));
        a(&pp, 100, None, (1 << 1) | (1 << 4) | (1 << 9), HitAt(1));
        assert!(cyc_plan(&[5], 0).is_none() && cyc_plan(&[5, 7], 0).is_some());
    }

    #[test]
    fn guard_flow_crt_6_cycles_non_coprime_never_dedup_and_relay_parity() {
        let (b, op, n) = (BitBudget::default(), CompactOp::from_slices, Nat::from_u64);
        let gf = GuardFlowPlan::new;
        let chk = |ops: Vec<CompactOp>, w, init: &[Nat], lim, sb, m: u64| {
            let rc = gf(ops.clone(), w).evaluate_until_conjunctions(init, &n(lim), sb, &b, &[m]);
            let rl = gf(ops, w).evaluate_until_predicate(init, &n(lim), sb, &b, |k| {
                (0..w).all(|i| ((m >> i) & 1) == 0 || k.test(i))
            });
            assert_eq!(rc.unwrap(), rl.unwrap());
        };
        let (mut ops, mut init, mut trig) = (Vec::new(), vec![Nat::ZERO; 64], 0u64);
        for (st, l) in [(0u32, 4u32), (4, 6), (10, 8), (18, 12), (30, 14), (44, 20)] {
            cyc_ops(&mut ops, st, l, None);
            init[st as usize] = Nat::ONE;
            trig |= 1u64 << (st + l - 1);
        }
        let r6 = gf(ops, 64).evaluate_until_conjunctions(&init, &n(1_000_000), None, &b, &[trig]);
        assert!(r6.is_ok_and(|ok| ok.triggered && ok.eval.steps == n(285_285)));
        let mut nc_ops = vec![op(&[34], &[14, 32], &[])];
        cyc_ops(&mut nc_ops, 0, 15, None);
        cyc_ops(&mut nc_ops, 15, 19, None);
        let mut nc_init = vec![Nat::ZERO; 35];
        (nc_init[0], nc_init[15], nc_init[34]) = (Nat::ONE, Nat::ONE, n(99));
        let ev = gf(nc_ops, 35)
            .evaluate(&nc_init, &n(1_000_000), Some(34), &b)
            .unwrap();
        assert!(!ev.terminated && ev.first_zero == StopResult::Never && ev.values[34] == n(99));
        let mut p_ops = vec![op(&[7], &[2], &[8]), op(&[8], &[1, 6], &[])];
        cyc_ops(&mut p_ops, 0, 3, None);
        cyc_ops(&mut p_ops, 3, 4, None);
        let mut pi = vec![Nat::ZERO; 9];
        (pi[0], pi[3], pi[7], pi[8]) = (Nat::ONE, Nat::ONE, n(7), n(3));
        chk(p_ops.clone(), 9, &pi, 20, Some(8), (1 << 1) | (1 << 6));
        chk(p_ops, 9, &pi, 20, Some(8), (1 << 2) | (1 << 4));
        let mut d_ops = vec![op(&[3], &[1, 2], &[4])];
        cyc_ops(&mut d_ops, 0, 3, None);
        let mut gf_d = gf(d_ops, 5);
        let (k0, k1) = (MaskKey::from_u64(0), MaskKey::from_u64(2));
        gf_d.compile_face_support(&k0);
        gf_d.compile_face_support(&k1);
        let (m0, m1) = (gf_d.ensure_face_matrix(&k0), gf_d.ensure_face_matrix(&k1));
        assert!(Arc::ptr_eq(&m0, &m1) && gf_d.face_count() == 2 && gf_d.active_matrix_count() == 1);
        let (mut rops, mut rinit, mut c) = (Vec::new(), vec![Nat::ZERO; 36], 0u32);
        for (l, g) in [(4, 99), (5, 99), (4, 28), (6, 28), (3, 29), (5, 29)] {
            rinit[(c + 1) as usize] = Nat::ONE;
            cyc_ops(&mut rops, c, l, (g < 99).then_some(g));
            c += l;
        }
        for (s, x, y, t) in [(27, 1, 5, 28), (28, 10, 14, 29), (29, 20, 23, 30)] {
            rops.push(op(&[s], &[x, y], &[t]));
        }
        let (r1, r2) = (op(&[29], &[], &[27]), op(&[28], &[], &[27]));
        rops.extend([r1, r2]);
        rinit[27] = Nat::ONE;
        chk(rops, 36, &rinit, 20_000, None, 1 << 30);
    }
}
