//! Canonical single-`CALL` delta-free (`L1H1-D0`) planner, lazy body-orbit cache,
//! outer executor, and static regime classifier.

pub(crate) mod body_orbit;
pub(crate) mod outer_exec;
#[cfg(test)]
mod tests;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::{GuardFlowPlan, NatMatrix};

use body_orbit::{compile_body_orbit, BodyOrbitSummary};

pub use outer_exec::{try_eval_l1h1_d0, try_first_zero_l1h1_d0};

const MAX_CACHED_ORBITS: usize = 64;

pub(crate) fn compile_budget() -> BitBudget {
    BitBudget {
        max_value_bits: Some(4096),
        max_matrix_cells: 64 * 64,
        max_matrix_bits: 1 << 20,
    }
}

pub(crate) fn build_prefix_products(
    bw: usize,
    steps: &[Arc<NatMatrix>],
    budget: &BitBudget,
) -> Option<Vec<NatMatrix>> {
    let mut out = Vec::with_capacity(steps.len() + 1);
    out.push(NatMatrix::identity(bw));
    for sm in steps {
        out.push(sm.mul_mat(out.last().unwrap(), budget).ok()?);
    }
    Some(out)
}

#[inline]
pub(crate) const fn low_bits_mask(width: usize) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
pub(crate) fn state_mask(state: &[Nat]) -> u64 {
    state
        .iter()
        .enumerate()
        .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i))
}

#[inline]
pub(crate) fn lcm_u32_capped(mut a: u32, mut b: u32, cap: u32) -> Option<u32> {
    let (a0, b0) = (a, b);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    let res = (a0 / a).checked_mul(b0)?;
    (res <= cap).then_some(res)
}

/// Exact finite-phase signature `(min(x_i, C), x_i mod M)` for the R1 linear automaton.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct PhaseSig {
    pub(crate) cap: SmallVec<[u32; 16]>,
    pub(crate) rem: SmallVec<[u32; 16]>,
}

impl PhaseSig {
    pub(crate) fn from_state(state: &[Nat], cap_lim: u32, modulus: u32) -> Self {
        let mut cap = SmallVec::with_capacity(state.len());
        let mut rem = SmallVec::with_capacity(if modulus > 1 { state.len() } else { 0 });
        for v in state {
            cap.push(
                v.to_u64()
                    .map_or(cap_lim, |u| u.min(u64::from(cap_lim)) as u32),
            );
            if modulus > 1 {
                rem.push(v.div_rem_u64(u64::from(modulus)).1 as u32);
            }
        }
        Self { cap, rem }
    }

    #[inline]
    pub(crate) fn support_mask(&self) -> u64 {
        self.cap
            .iter()
            .enumerate()
            .fold(0u64, |m, (i, &c)| m | (u64::from(c > 0) << i))
    }

    pub(crate) fn step_mat(&self, mat: &NatMatrix, cap_lim: u32, modulus: u32) -> Self {
        let (w, cap_u64, mod_u64) = (mat.rows, u64::from(cap_lim), u64::from(modulus));
        let mut cap = SmallVec::with_capacity(w);
        let mut rem = SmallVec::with_capacity(if modulus > 1 { w } else { 0 });
        for r in 0..w {
            let (mut cs, mut rs, off) = (0u64, 0u64, r * w);
            for c in 0..w {
                let entry = &mat.data[off + c];
                if entry.is_zero() {
                    continue;
                }
                let sc = u64::from(self.cap[c]);
                if sc > 0 && cs < cap_u64 {
                    let e_cap = entry.to_u64().map_or(cap_u64, |u| u.min(cap_u64));
                    cs = cs.saturating_add(e_cap.saturating_mul(sc)).min(cap_u64);
                }
                if modulus > 1 {
                    let sr = u64::from(self.rem[c]);
                    if sr > 0 {
                        rs = (rs + (entry.div_rem_u64(mod_u64).1 * sr) % mod_u64) % mod_u64;
                    }
                }
            }
            cap.push(cs as u32);
            if modulus > 1 {
                rem.push(rs as u32);
            }
        }
        Self { cap, rem }
    }
}

pub(crate) fn compile_ops_face(ops: &[CompactOp], width: usize, in_mask: u64) -> (NatMatrix, u64) {
    if ops.is_empty() {
        return (NatMatrix::identity(width), in_mask);
    }
    let mut pos = in_mask;
    let mut active = Vec::with_capacity(ops.len());
    for op in ops {
        if op.guard_slice().iter().all(|&g| ((pos >> g) & 1) != 0) {
            let s = op.sources[0] as usize;
            let sp = (pos >> s) & 1;
            pos &= !(1u64 << s);
            for &t in op.target_slice() {
                pos |= sp << t;
            }
            active.push(CompactOp::from_slices(
                op.src_slice(),
                &[],
                op.target_slice(),
            ));
        }
    }
    (NatMatrix::from_d0_ops(&active, width), pos)
}

#[inline]
pub(crate) fn step_ops_mask_only(ops: &[CompactOp], mut pos: u64) -> u64 {
    for op in ops {
        if op.guard_slice().iter().all(|&g| ((pos >> g) & 1) != 0) {
            let s = op.sources[0] as usize;
            let sp = (pos >> s) & 1;
            pos &= !(1u64 << s);
            for &t in op.target_slice() {
                pos |= sp << t;
            }
        }
    }
    pos
}

pub(crate) fn cyclic_scc_lcm(mat: &NatMatrix, cap: usize) -> Option<usize> {
    struct Tarjan<'a> {
        mat: &'a NatMatrix,
        idx: Vec<u32>,
        low: Vec<u32>,
        on: Vec<bool>,
        stk: Vec<usize>,
        cur: u32,
        lcm: usize,
        cap: usize,
    }
    fn dfs(u: usize, t: &mut Tarjan<'_>) -> bool {
        let n = t.mat.rows;
        (t.idx[u], t.low[u], t.on[u]) = (t.cur, t.cur, true);
        t.cur += 1;
        t.stk.push(u);
        for r in 0..n {
            if !t.mat.get(r, u).is_zero() {
                if t.idx[r] == u32::MAX {
                    if !dfs(r, t) {
                        return false;
                    }
                    t.low[u] = t.low[u].min(t.low[r]);
                } else if t.on[r] {
                    t.low[u] = t.low[u].min(t.idx[r]);
                }
            }
        }
        if t.low[u] == t.idx[u] {
            let mut len = 0usize;
            while let Some(w) = t.stk.pop() {
                t.on[w] = false;
                len += 1;
                if w == u {
                    break;
                }
            }
            if len > 1 || !t.mat.get(u, u).is_zero() {
                let Some(nxt) = lcm_u32_capped(t.lcm as u32, len as u32, t.cap as u32) else {
                    return false;
                };
                t.lcm = nxt as usize;
            }
        }
        true
    }
    let n = mat.rows;
    let mut t = Tarjan {
        mat,
        idx: vec![u32::MAX; n],
        low: vec![0; n],
        on: vec![false; n],
        stk: Vec::with_capacity(n),
        cur: 0,
        lcm: 1,
        cap,
    };
    for u in 0..n {
        if t.idx[u] == u32::MAX && !dfs(u, &mut t) {
            return None;
        }
    }
    Some(t.lcm)
}

#[derive(Debug)]
struct OrbitCache {
    gf: GuardFlowPlan,
    entries: FxHashMap<u64, Arc<BodyOrbitSummary>>,
}

/// Compiled structural plan and lazy per-entry-mask orbit cache for an `L1H1-D0` `RegionIr`.
#[derive(Debug)]
pub struct L1H1D0Plan {
    pub(crate) width: usize,
    pub(crate) pre_ops: Vec<CompactOp>,
    pub(crate) post_ops: Vec<CompactOp>,
    pub(crate) timer: usize,
    pub(crate) guard: Option<usize>,
    pub(crate) guard_local: Option<usize>,
    pub(crate) counter: Option<usize>,
    pub(crate) body_width: usize,
    pub(crate) local_to_parent: Vec<u32>,
    pub(crate) body_relevant_mask: u64,
    pub(crate) timer_decoupled: bool,
    orbits: Mutex<OrbitCache>,
    cached_orbit_bytes: AtomicUsize,
}

fn ops_touch_var(ops: &[CompactOp], v: u32) -> bool {
    ops.iter().any(|op| {
        op.src_slice().contains(&v)
            || op.guard_slice().contains(&v)
            || op.target_slice().contains(&v)
    })
}

impl L1H1D0Plan {
    /// Canonical matcher for `L1H1-D0`: `region.depth == 1 && !region.has_deltas && width <= 64`,
    /// exactly 1 `CallNode`, `!child.has_calls && !child.has_deltas`, and injective
    /// `local_to_parent` disjoint from `{timer, counter}`.
    #[must_use]
    pub fn compile(region: &RegionIr) -> Option<Self> {
        if region.depth != 1 || region.has_deltas || region.width == 0 || region.width > 64 {
            return None;
        }
        let w = region.width;
        let (mut pre_ops, mut post_ops) = (Vec::new(), Vec::new());
        type RawCall<'a> = (u32, Option<u32>, Option<u32>, &'a RegionIr, &'a [u32]);
        let mut call_info: Option<RawCall<'_>> = None;

        for item in &region.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    if ops.iter().any(CompactOp::is_delta) {
                        return None;
                    }
                    if call_info.is_none() {
                        pre_ops.extend_from_slice(ops);
                    } else {
                        post_ops.extend_from_slice(ops);
                    }
                }
                RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent,
                } => {
                    if call_info.is_some() {
                        return None;
                    }
                    call_info = Some((*timer, *guard, *counter, child, local_to_parent));
                }
            }
        }

        let (timer_u32, guard_u32, counter_u32, child, l2p) = call_info?;
        if child.has_calls || child.has_deltas || child.width == 0 || child.width > 64 {
            return None;
        }
        let body_ops = child.flat_ops()?;
        if body_ops.is_empty()
            || body_ops.iter().any(CompactOp::is_delta)
            || l2p.len() != child.width
        {
            return None;
        }

        let timer = timer_u32 as usize;
        if timer >= w
            || counter_u32.is_some_and(|c| (c as usize) >= w || c == timer_u32)
            || guard_u32
                .is_some_and(|g| (g as usize) >= w || g == timer_u32 || counter_u32 == Some(g))
        {
            return None;
        }
        let mut seen_parent = 0u64;
        for &pv in l2p {
            let pu = pv as usize;
            if pu >= w || pv == timer_u32 || counter_u32 == Some(pv) {
                return None;
            }
            let bit = 1u64 << pu;
            if (seen_parent & bit) != 0 {
                return None;
            }
            seen_parent |= bit;
        }

        let guard_local = guard_u32.and_then(|g| l2p.iter().position(|&pv| pv == g));
        let gf = GuardFlowPlan::new(body_ops.to_vec(), child.width);
        let body_relevant_mask = gf.relevant_mask.words[0];
        let timer_decoupled =
            !ops_touch_var(&pre_ops, timer_u32) && !ops_touch_var(&post_ops, timer_u32);

        Some(Self {
            width: w,
            pre_ops,
            post_ops,
            timer,
            guard: guard_u32.map(|g| g as usize),
            guard_local,
            counter: counter_u32.map(|c| c as usize),
            body_width: child.width,
            local_to_parent: l2p.to_vec(),
            body_relevant_mask,
            timer_decoupled,
            orbits: Mutex::new(OrbitCache {
                gf,
                entries: FxHashMap::default(),
            }),
            cached_orbit_bytes: AtomicUsize::new(0),
        })
    }

    #[inline]
    pub(crate) fn extract_local_mask(&self, parent_mask: u64) -> u64 {
        self.local_to_parent
            .iter()
            .enumerate()
            .fold(0u64, |bm, (li, &pv)| bm | (((parent_mask >> pv) & 1) << li))
    }

    pub(crate) fn embed_call_matrix(
        &self,
        body_mat: &NatMatrix,
        timer_diag: Nat,
        counter_from_timer: Nat,
    ) -> NatMatrix {
        let w = self.width;
        let mut data = vec![Nat::ZERO; w * w];
        for i in 0..w {
            data[i * w + i] = Nat::ONE;
        }
        data[self.timer * w + self.timer] = timer_diag;
        if let Some(c) = self.counter {
            data[c * w + self.timer] = counter_from_timer;
        }
        for (li, &pi) in self.local_to_parent.iter().enumerate() {
            let p = pi as usize;
            data[p * w + p] = Nat::ZERO;
            for (lj, &pj) in self.local_to_parent.iter().enumerate() {
                data[p * w + (pj as usize)] = body_mat.get(li, lj).clone();
            }
        }
        NatMatrix::from_dense(w, w, data)
    }

    pub(crate) fn get_or_compile_orbit(&self, entry_mask: u64) -> Arc<BodyOrbitSummary> {
        let m = entry_mask & low_bits_mask(self.body_width);
        let mut cache = self.orbits.lock().expect("l1h1_d0 orbit cache lock");
        if let Some(hit) = cache.entries.get(&m) {
            return Arc::clone(hit);
        }
        let summary = Arc::new(compile_body_orbit(self, &mut cache.gf, m));
        if cache.entries.len() < MAX_CACHED_ORBITS {
            let b = summary.approx_bytes();
            cache.entries.insert(m, Arc::clone(&summary));
            self.cached_orbit_bytes.fetch_add(b, Ordering::Relaxed);
        }
        summary
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + (self.pre_ops.capacity() + self.post_ops.capacity())
                * core::mem::size_of::<CompactOp>()
            + self.local_to_parent.capacity() * 4
            + self.cached_orbit_bytes.load(Ordering::Relaxed)
    }
}

/// Direct static `L1H1-D0` regime classifier on an already-extracted local call body
/// without constructing `RegionIr` or `pre_ops`/`post_ops`.
#[must_use]
pub fn classify_l1h1_d0_body_regime_direct(
    body_ops: &[CompactOp],
    body_width: usize,
    guard_local: Option<usize>,
) -> Option<&'static str> {
    if body_width == 0
        || body_width > 64
        || body_ops.is_empty()
        || body_ops.iter().any(CompactOp::is_delta)
        || guard_local.is_some_and(|gl| gl >= body_width)
    {
        return None;
    }
    let gf = GuardFlowPlan::new(body_ops.to_vec(), body_width);
    let body_relevant_mask = gf.relevant_mask.words[0];
    let plan = L1H1D0Plan {
        width: body_width,
        pre_ops: Vec::new(),
        post_ops: Vec::new(),
        timer: 0,
        guard: None,
        guard_local,
        counter: None,
        body_width,
        local_to_parent: Vec::new(),
        body_relevant_mask,
        timer_decoupled: true,
        orbits: Mutex::new(OrbitCache {
            gf,
            entries: FxHashMap::default(),
        }),
        cached_orbit_bytes: AtomicUsize::new(0),
    };
    let mut cache = plan.orbits.lock().expect("l1h1_d0 orbit cache lock");
    Some(compile_body_orbit(&plan, &mut cache.gf, low_bits_mask(body_width)).regime_label())
}

/// Static `L1H1-D0` regime classifier for `census` and `inspect`.
#[must_use]
pub fn classify_l1h1_d0_regime(region: &RegionIr) -> Option<&'static str> {
    let plan = L1H1D0Plan::compile(region)?;
    Some(
        plan.get_or_compile_orbit(low_bits_mask(plan.body_width))
            .regime_label(),
    )
}
