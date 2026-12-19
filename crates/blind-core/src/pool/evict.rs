use blind_bigint::Nat;
use blind_codec::Limits;
use blind_ir::{CompactOp, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::FxHashMap;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::Arc;

use crate::d0::power::PowerTouch;
use crate::d0::{
    GuardFlowPlan, LeafMatrix, LeafMatrixHash, MatrixHash, NatMatrix, SupportGraph, SupportHash,
};
use crate::hierarchy::stop::DateSlice;
use crate::hierarchy::summary::quotient::{HierQuotientCache, QuotientKey};
use crate::hierarchy::summary::ChildSummary;
use crate::types::PoolStats;
use smallvec::SmallVec;

/// Periodic / pre-periodic zero-mask orbit of a child variable.
#[derive(Clone, Debug)]
pub struct ChildOrbit {
    pub prefix: usize,
    pub zeros: Vec<bool>,
}

impl ChildOrbit {
    #[must_use]
    pub fn period(&self) -> usize {
        self.zeros.len() - self.prefix
    }

    #[must_use]
    pub fn empty(&self, tick: &Nat) -> bool {
        let p = self.period();
        let idx = if let Some(tu) = tick.to_u64().map(|t| t as usize) {
            if tu < self.prefix {
                tu
            } else {
                self.prefix + ((tu - self.prefix) % p)
            }
        } else {
            self.prefix
                + tick
                    .sub_u64_checked(self.prefix as u64)
                    .unwrap()
                    .div_rem_u64(p as u64)
                    .1 as usize
        };
        self.zeros[idx]
    }

    /// Earliest `index in begin..=end` where `empty(base + index * increment)` holds.
    #[must_use]
    pub fn stride_nat(&self, base: &Nat, inc: &Nat, begin: &Nat, end: &Nat) -> Option<Nat> {
        if begin > end {
            return None;
        }
        if inc.is_zero() {
            return self.empty(base).then(|| begin.clone());
        }
        let period = self.period() as u64;
        let inc_mod = inc.div_rem_u64(period).1;
        let div = gcd_u64(period, inc_mod);
        let modu = period / div;
        let inv = if modu > 1 {
            mod_inv_u64(inc_mod / div, modu)?
        } else {
            0
        };
        let pref = Nat::from_u64(self.prefix as u64);
        let cyc_begin = if base >= &pref {
            begin.clone()
        } else {
            let (q, r) = pref.sub_checked(base).unwrap().div_rem(inc);
            let k = if r.is_zero() { q } else { q.add_u64(1) };
            if begin >= &k {
                begin.clone()
            } else {
                k
            }
        };
        let mut best: Option<Nat> = None;
        for (at, &is_zero) in self.zeros.iter().enumerate() {
            if !is_zero {
                continue;
            }
            let cand = if at < self.prefix {
                let at_n = Nat::from_u64(at as u64);
                (base <= &at_n)
                    .then(|| {
                        let (idx, rem) = at_n.sub_checked(base).unwrap().div_rem(inc);
                        (rem.is_zero() && &idx >= begin && &idx <= end).then_some(idx)
                    })
                    .flatten()
            } else {
                let res_mod = ((at as u64 % period) + period - base.div_rem_u64(period).1) % period;
                if res_mod.is_multiple_of(div) {
                    let cb = cyc_begin.div_rem_u64(modu).1;
                    let d = (((res_mod / div) % modu) * inv % modu + modu - cb) % modu;
                    let idx = cyc_begin.add_u64(d);
                    (&idx <= end).then_some(idx)
                } else {
                    None
                }
            };
            if let Some(idx) = cand {
                best = Some(best.map_or(idx.clone(), |b| b.min_ref(&idx).clone()));
            }
        }
        best
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    let (mut t, mut nt, mut r, mut nr) = (0i128, 1i128, m as i128, (a % m) as i128);
    while nr != 0 {
        let q = r / nr;
        (t, nt, r, nr) = (nt, t - q * nt, nr, r - q * nr);
    }
    (r <= 1).then(|| {
        if t < 0 {
            (t + m as i128) as u64
        } else {
            t as u64
        }
    })
}

pub type LowerVariant = (u64, Option<(Arc<RegionIr>, Vec<u32>, bool)>);
pub type ProjCycleTrace = (u64, SmallVec<[Nat; 4]>, Option<ProjCycleCompiled>);

/// Per-region cached lowering plans (`bounded_mask -> Option<(RegionIr, var_map, has_calls)>`).
#[derive(Clone, Debug, Default)]
pub struct CachedLowerPlan {
    pub variants: SmallVec<[LowerVariant; 2]>,
}

/// Static coordinate-projection shape of a region for `try_proj_cycle`.
#[derive(Clone, Debug)]
pub struct ProjCycleShape {
    pub live_mask: u64,
    pub exact_mask: u64,
    pub coords: Vec<usize>,
}

/// Compiled `(prefix, cycle)` operator sequence for a projected cycle trace.
#[derive(Clone, Debug)]
pub struct ProjCycleCompiled {
    pub prefix: Vec<Vec<CompactOp>>,
    pub cycle: Vec<Vec<CompactOp>>,
    pub cycle_ir: Arc<RegionIr>,
    pub period: usize,
}

/// Per-region cached projected-cycle descriptors.
#[derive(Clone, Debug, Default)]
pub struct CachedProjCycle {
    pub shape: Option<Option<ProjCycleShape>>,
    pub traces: SmallVec<[ProjCycleTrace; 4]>,
}

/// Per-`IrHash` cached persisted hierarchy acceleration state stored inside `Pool::hier_cache`.
#[derive(Clone, Debug, Default)]
pub struct HierEntry {
    pub stop: Option<Box<crate::hierarchy::stop::StopCacheEntry>>,
    pub payment: Option<Box<PaymentCacheEntry>>,
    pub child_orbits: Vec<CachedChildOrbit>,
    pub(crate) aux: Option<Box<super::hier_aux::HierAux>>,
}

impl HierEntry {
    #[inline]
    pub fn stop_mut(&mut self) -> &mut crate::hierarchy::stop::StopCacheEntry {
        self.stop.get_or_insert_with(Default::default)
    }

    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + self.stop.as_deref().map_or(0, |s| s.approx_bytes())
            + self.payment.as_deref().map_or(0, |p| p.approx_bytes())
            + self.aux.as_deref().map_or(0, |a| a.approx_bytes())
            + self
                .child_orbits
                .iter()
                .map(CachedChildOrbit::approx_bytes)
                .sum::<usize>()
    }
}

#[derive(Clone, Debug)]
pub struct CachedChildOrbit {
    pub mask: u64,
    pub stop_var: usize,
    pub orbit: ChildOrbit,
}
impl CachedChildOrbit {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>() + self.orbit.zeros.capacity()
    }
}

#[derive(Clone, Debug)]
pub struct PaymentCacheEntry {
    pub shape: PaymentShape,
    pub calendars: Vec<CachedCalendar>,
}
impl PaymentCacheEntry {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + self.shape.approx_bytes()
            + self
                .calendars
                .iter()
                .map(CachedCalendar::approx_bytes)
                .sum::<usize>()
    }
}

#[derive(Clone, Debug)]
pub struct CachedCalendar {
    pub mask: u64,
    pub exact_control: SmallVec<[Nat; 4]>,
    pub masks: Vec<u64>,
    pub phases: Vec<Vec<Option<ChildPayment>>>,
    pub repeat: usize,
    pub compiled: Option<CompiledCalendar>,
}

impl CachedCalendar {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let mut total = core::mem::size_of::<Self>()
            + self
                .exact_control
                .iter()
                .map(Nat::heap_bytes)
                .sum::<usize>()
            + self.masks.capacity() * 8
            + self.phases.capacity() * core::mem::size_of::<Vec<Option<ChildPayment>>>();
        for p in self.phases.iter().flatten().flatten() {
            total += p.masks.capacity() * 8 + p.paid.heap_bytes() + p.residual.heap_bytes();
        }
        if let Some(ref c) = self.compiled {
            total += c.prefix_mat.approx_bytes()
                + c.cycle_mat.approx_bytes()
                + c.phase_mats
                    .iter()
                    .map(NatMatrix::approx_bytes)
                    .sum::<usize>();
        }
        total
    }
}

#[derive(Clone, Debug)]
pub struct CompiledCalendar {
    pub phase_mats: Vec<NatMatrix>,
    pub prefix_mat: NatMatrix,
    pub cycle_mat: NatMatrix,
}

#[derive(Clone, Debug)]
pub struct ChildPayment {
    pub masks: Vec<u64>,
    pub repeat: usize,
    pub paid: Nat,
    pub residual: Nat,
}

#[derive(Clone, Debug)]
pub struct PayOp {
    pub src: u8,
    pub need_mask: u64,
    pub target_mask: u64,
    pub targets: SmallVec<[u8; 2]>,
    pub src_slot: Option<u8>,
    pub target_slots: SmallVec<[u8; 2]>,
}

#[derive(Clone, Debug)]
pub enum PayItem {
    Flat(Vec<PayOp>),
    Call {
        timer: u8,
        timer_slot: u8,
        guard_bit: u64,
        counter: Option<u8>,
        counter_slot: Option<u8>,
        body: Vec<PayOp>,
    },
}

#[derive(Clone, Debug)]
pub struct PaymentShape {
    pub width: usize,
    pub control: Vec<usize>,
    pub items: Vec<PayItem>,
}

impl PaymentShape {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + self.control.capacity() * 8
            + self.items.capacity() * core::mem::size_of::<PayItem>()
    }
}

pub(crate) use super::budget::{decomp_approx_bytes, leaf_matrix_approx_bytes};
use super::budget::{guard_flow_tracked_bytes, hier_tracked_bytes, summary_tracked_bytes};
use super::Pool;

#[derive(Clone, Debug)]
pub(super) enum CachedDecomp {
    Singleton,
    Multi(Arc<RegionDecomposition>),
}

pub(crate) const ENTRY_FLAG_EPHEMERAL: u64 = 1u64 << 63;
pub(crate) const ENTRY_TS_MASK: u64 = !ENTRY_FLAG_EPHEMERAL;

#[derive(Clone, Debug)]
pub(crate) struct CacheEntry<T> {
    pub(crate) value: T,
    pub(crate) bytes: usize,
    /// Bit 63 packs `ENTRY_FLAG_EPHEMERAL`; bits 0..63 store the LRU timestamp.
    pub(crate) last_used: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GuardKey {
    Leaf(LeafMatrixHash),
    Ir(IrHash),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum EvictKey {
    Matrix(MatrixHash),
    Support(SupportHash),
    LeafMatrix(IrHash),
    GuardFlow(GuardKey),
    Summary(IrHash),
    Decomp(IrHash),
    Ir(IrHash),
    Hier(IrHash),
    PowerPlan(MatrixHash),
    PowerProduct(u64),
    Quotient(QuotientKey),
    PureD0Tree([u8; 16]),
    GuardedD0([u8; 16]),
    LowerPlan(IrHash),
    ProjCycle(IrHash),
    L0Plan(IrHash),
    PhaseAtlas(IrHash, u32),
}

pub(crate) struct PoolQCtx<'a> {
    pub(crate) qcache: &'a mut HierQuotientCache,
    pub(crate) leaf_matrices: &'a mut FxHashMap<IrHash, CacheEntry<LeafMatrix>>,
    pub(crate) stats: &'a mut PoolStats,
    pub(crate) clock: &'a mut u64,
    pub(crate) tracked_bytes: &'a mut usize,
    pub(crate) touches: Vec<(u64, EvictKey)>,
}

const RECENT_TOUCH_CAP: usize = 16;

/// Indexed LRU min-heap (`BinaryHeap<Reverse<(timestamp, EvictKey)>>`) with inline touch coalescing
/// and lazy staleness checks. Coalesces hot-key touches in-place while preserving exact LRU order.
#[derive(Debug, Default)]
pub(super) struct EvictHeap {
    pub(super) heap: BinaryHeap<Reverse<(u64, EvictKey)>>,
    recent: SmallVec<[(u64, EvictKey); RECENT_TOUCH_CAP]>,
    pub(super) evictions_since_shrink: u64,
    pub(super) qcache: HierQuotientCache,
    pub(super) l0_plans: super::l0_cache::L0PlanCache,
}

impl EvictHeap {
    #[inline]
    pub(super) fn push(&mut self, ts: u64, key: EvictKey) {
        for entry in &mut self.recent {
            if entry.1 == key {
                entry.0 = ts;
                return;
            }
        }
        if self.recent.len() < RECENT_TOUCH_CAP {
            self.recent.push((ts, key));
            return;
        }
        let mut min_idx = 0usize;
        let mut min_ts = self.recent[0].0;
        for (i, &(t, _)) in self.recent.iter().enumerate().skip(1) {
            if t < min_ts {
                min_ts = t;
                min_idx = i;
            }
        }
        let oldest = core::mem::replace(&mut self.recent[min_idx], (ts, key));
        self.heap.push(Reverse(oldest));
    }
    #[inline]
    pub(super) fn pop(&mut self) -> Option<(u64, EvictKey)> {
        if !self.recent.is_empty() {
            for entry in self.recent.drain(..) {
                self.heap.push(Reverse(entry));
            }
        }
        self.heap.pop().map(|Reverse(x)| x)
    }
    #[inline]
    pub(super) fn len(&self) -> usize {
        self.heap.len() + self.recent.len()
    }
    pub(super) fn rebuild(&mut self, items: Vec<Reverse<(u64, EvictKey)>>) {
        self.recent.clear();
        self.heap = BinaryHeap::from(items);
    }
}

macro_rules! load_cold {
    ($self:ident, $map:ident, $k:expr, $v:expr, $b:expr, $ev:expr) => {
        if let Some(ts) = insert_cold(
            &mut $self.$map,
            $k,
            $v,
            $b,
            &mut $self.clock,
            &mut $self.tracked_bytes,
        ) {
            $self.record_touch(ts, $ev);
            $self.stats.disk_loads += 1;
        }
    };
}

impl Pool {
    #[inline]
    pub(super) fn live_cache_entries(&self) -> usize {
        self.ir_cache.len()
            + self.decomp_cache.len()
            + self.hier_cache.len()
            + self.matrix_cache.len()
            + self.support_cache.len()
            + self.leaf_matrices.len()
            + self.guard_flows.len()
            + self.child_summaries.len()
            + self.power_cache.plans.len()
            + self.power_cache.products.len()
            + self.evict_heap.qcache.len()
            + self.evict_heap.l0_plans.len()
            + self.phase_atlases.entries.len()
    }

    #[inline]
    pub(super) fn record_touch(&mut self, ts: u64, key: EvictKey) {
        self.evict_heap.push(ts, key);
        if self.evict_heap.len() > self.live_cache_entries() * 2 + 64 {
            self.rebuild_evict_heap();
        }
    }

    pub fn insert_loaded_ir(&mut self, ir: Arc<RegionIr>) {
        let h = ir.ir_hash;
        if self.ir_cache.contains_key(&h) {
            return;
        }
        let b = ir.approx_bytes();
        self.canonical_sub_irs.remove(&h);
        let dispatch_mask = self
            .hier_cache
            .get(&h)
            .map_or(0, |e| e.value.dispatch_mask());
        let entry = super::budget::IrEntry {
            ir,
            min_pid: None,
            d0_pair: self.d0_sub_links.remove(&h).map(Box::new),
            flags: super::budget::IR_FLAG_CANONICAL,
            dispatch_mask,
        };
        load_cold!(self, ir_cache, h, entry, b, EvictKey::Ir(h));
    }
    pub fn insert_loaded_d0_link(&mut self, h: IrHash, mh: MatrixHash, sh: SupportHash) {
        let inserted = match self.ir_cache.get_mut(&h) {
            Some(e) => e.value.d0_pair.replace(Box::new((mh, sh))).is_none(),
            None => self.d0_sub_links.insert(h, (mh, sh)).is_none(),
        };
        if inserted {
            self.stats.disk_loads += 1;
        }
    }
    #[inline]
    pub(super) fn set_d0_link(&mut self, h: IrHash, pair: (MatrixHash, SupportHash)) {
        if let Some(e) = self.ir_cache.get_mut(&h) {
            e.value.d0_pair = Some(Box::new(pair));
        } else {
            self.d0_sub_links.insert(h, pair);
        }
    }
    /// Insert a persisted `(pid, limits) -> ir_hash` mapping loaded from disk without dirtying.
    pub fn insert_loaded_pid_index(&mut self, pid: Nat, limits: Limits, ir_hash: IrHash) {
        self.try_insert_loaded_pid_index(pid, limits, ir_hash);
    }
    /// Return false if the extra alias would exceed the available cache budget.
    pub fn try_insert_loaded_pid_index(
        &mut self,
        pid: Nat,
        limits: Limits,
        ir_hash: IrHash,
    ) -> bool {
        let fits = self.fits_loaded_pid(&pid);
        let alias = super::pid_index::Alias::from_owned(pid, limits);
        if !fits && !self.pid_index.forward.contains_key(&alias) {
            return false;
        }
        if self.pid_index.insert(alias, ir_hash, false) {
            self.stats.disk_loads += 1;
        }
        true
    }
    pub fn insert_loaded_matrix(&mut self, mat: NatMatrix) {
        let (h, b) = (mat.hash, mat.approx_bytes());
        load_cold!(self, matrix_cache, h, Arc::new(mat), b, EvictKey::Matrix(h));
    }
    pub fn insert_loaded_support(&mut self, graph: SupportGraph) {
        let (h, b) = (graph.matrix.hash, graph.approx_bytes());
        load_cold!(self, support_cache, h, graph, b, EvictKey::Support(h));
    }
    pub fn insert_loaded_summary(&mut self, ir_hash: IrHash, summary: ChildSummary) {
        let b = summary_tracked_bytes(&summary);
        load_cold!(
            self,
            child_summaries,
            ir_hash,
            summary,
            b,
            EvictKey::Summary(ir_hash)
        );
    }
    /// Insert a persisted reverse `(kind, hash) -> min_pid` mapping loaded from disk without dirtying.
    pub fn insert_loaded_reverse_pid(&mut self, kind: u8, hash: [u8; 16], min_pid: Nat) {
        let ch = match kind {
            1 => update_min_pid(&mut self.reverse_matrix_pids, MatrixHash(hash), &min_pid),
            2 => update_min_pid(&mut self.reverse_leaf_pids, LeafMatrixHash(hash), &min_pid),
            _ => false,
        };
        if ch {
            self.stats.disk_loads += 1;
        }
    }

    pub(super) fn record_power_touches(&mut self, touches: &[PowerTouch]) {
        for &t in touches {
            match t {
                PowerTouch::Plan(mh, ts) => self.record_touch(ts, EvictKey::PowerPlan(mh)),
                PowerTouch::Product(id, ts) => self.record_touch(ts, EvictKey::PowerProduct(id)),
            }
        }
    }

    pub(super) fn rebuild_evict_heap(&mut self) {
        let mut items = Vec::with_capacity(self.live_cache_entries());
        macro_rules! push_all {
            ($map:expr, $ctor:path) => {
                for (&k, e) in &$map {
                    items.push(Reverse((e.timestamp(), $ctor(k))));
                }
            };
        }
        push_all!(self.guard_flows, EvictKey::GuardFlow);
        push_all!(self.leaf_matrices, EvictKey::LeafMatrix);
        push_all!(self.support_cache, EvictKey::Support);
        push_all!(self.matrix_cache, EvictKey::Matrix);
        push_all!(self.child_summaries, EvictKey::Summary);
        push_all!(self.decomp_cache, EvictKey::Decomp);
        push_all!(self.ir_cache, EvictKey::Ir);
        push_all!(self.hier_cache, EvictKey::Hier);
        for (&h, e) in &self.power_cache.plans {
            items.push(Reverse((e.last_used, EvictKey::PowerPlan(h))));
        }
        push_all!(self.evict_heap.qcache.summaries, EvictKey::Quotient);
        push_all!(self.evict_heap.qcache.pure_d0_trees, EvictKey::PureD0Tree);
        push_all!(self.evict_heap.qcache.guarded_d0, EvictKey::GuardedD0);
        push_all!(self.evict_heap.qcache.lower_plans, EvictKey::LowerPlan);
        push_all!(self.evict_heap.qcache.proj_cycles, EvictKey::ProjCycle);
        push_all!(self.evict_heap.l0_plans.entries, EvictKey::L0Plan);
        for (&(h, sv), e) in &self.phase_atlases.entries {
            items.push(Reverse((e.timestamp(), EvictKey::PhaseAtlas(h, sv))));
        }
        for (&id, key) in &self.power_cache.product_ids {
            if let Some(pe) = self.power_cache.products.get(key) {
                items.push(Reverse((pe.last_used, EvictKey::PowerProduct(id))));
            }
        }
        self.evict_heap.rebuild(items);
    }
}

pub(crate) fn insert_cold<K: Eq + core::hash::Hash, V>(
    map: &mut FxHashMap<K, CacheEntry<V>>,
    key: K,
    value: V,
    bytes: usize,
    clock: &mut u64,
    tracked_bytes: &mut usize,
) -> Option<u64> {
    if map.contains_key(&key) {
        return None;
    }
    *clock = clock.wrapping_add(1) & ENTRY_TS_MASK;
    let ts = *clock;
    *tracked_bytes += bytes;
    map.insert(
        key,
        CacheEntry {
            value,
            bytes,
            last_used: ts,
        },
    );
    Some(ts)
}

pub(super) fn update_min_pid<K: Eq + core::hash::Hash>(
    map: &mut FxHashMap<K, Nat>,
    key: K,
    pid: &Nat,
) -> bool {
    match map.get_mut(&key) {
        Some(existing) if pid < existing => {
            *existing = pid.clone();
            true
        }
        Some(_) => false,
        None => {
            map.insert(key, pid.clone());
            true
        }
    }
}

pub(crate) fn get_or_insert_guard<'a, K: Eq + core::hash::Hash>(
    map: &'a mut FxHashMap<K, CacheEntry<GuardFlowPlan>>,
    key: K,
    (ops, width, now): (&[blind_ir::CompactOp], usize, u64),
    (tracked_bytes, stats): (&mut usize, &mut PoolStats),
) -> &'a mut CacheEntry<GuardFlowPlan> {
    if map.contains_key(&key) {
        stats.guard_face_hits += 1;
        return map.get_mut(&key).unwrap();
    }
    stats.guard_face_misses += 1;
    let gf = GuardFlowPlan::new(ops.to_vec(), width);
    let bytes = guard_flow_tracked_bytes(&gf);
    *tracked_bytes += bytes;
    map.entry(key).or_insert(CacheEntry {
        value: gf,
        bytes,
        last_used: now,
    })
}

impl Pool {
    fn touch_hier_entry_inner<R>(
        &mut self,
        h: IrHash,
        f: impl FnOnce(&mut HierEntry) -> (bool, R),
    ) -> R {
        let now = self.tick();
        let e = self.hier_cache.entry(h).or_insert_with(|| {
            let v = HierEntry::default();
            let b = hier_tracked_bytes(&v);
            self.tracked_bytes += b;
            CacheEntry {
                value: v,
                bytes: b,
                last_used: now,
            }
        });
        e.set_timestamp(now);
        let (old_b, (mutated, out)) = (e.bytes, f(&mut e.value));
        let mark_dirty = mutated && e.value.has_persisted_data();
        e.bytes = hier_tracked_bytes(&e.value);
        self.tracked_bytes = self.tracked_bytes.saturating_sub(old_b) + e.bytes;
        if mark_dirty && self.is_canonical_ir(&h) {
            self.dirty_hier.insert(h);
        }
        self.record_touch(now, EvictKey::Hier(h));
        self.enforce_budget();
        out
    }

    pub(super) fn touch_hier_entry_aux<R>(
        &mut self,
        h: IrHash,
        f: impl FnOnce(&mut HierEntry) -> R,
    ) -> R {
        self.touch_hier_entry_inner(h, |he| (false, f(he)))
    }

    pub(super) fn touch_hier_entry_persisted<R>(
        &mut self,
        h: IrHash,
        f: impl FnOnce(&mut HierEntry) -> (bool, R),
    ) -> R {
        self.touch_hier_entry_inner(h, f)
    }

    fn peek_hier<R>(
        &mut self,
        h: IrHash,
        f: impl FnOnce(&mut HierEntry) -> Option<R>,
    ) -> Option<R> {
        let now = self.tick();
        let out = self.hier_cache.get_mut(&h).and_then(|e| {
            let r = f(&mut e.value)?;
            e.set_timestamp(now);
            Some(r)
        });
        if out.is_some() {
            self.record_touch(now, EvictKey::Hier(h));
        }
        out
    }

    pub(crate) fn get_or_build_dag_bound<F: FnOnce() -> Option<(u64, bool)>>(
        &mut self,
        h: IrHash,
        build: F,
    ) -> Option<(u64, bool)> {
        if let Some(c) = self.peek_hier(h, |he| he.stop.as_deref()?.dag_bound) {
            return c;
        }
        let v = build();
        self.touch_hier_entry_persisted(h, |he| {
            let stop = he.stop_mut();
            let ch = stop.dag_bound != Some(v);
            stop.dag_bound = Some(v);
            (ch, v)
        })
    }
    pub(crate) fn lookup_hier_support_edge(&mut self, h: IrHash, mask: u64) -> Option<(u64, i32)> {
        self.peek_hier(h, |he| {
            he.stop.as_deref()?.support_edges.get(&mask).copied()
        })
    }
    pub(crate) fn insert_hier_support_edge(
        &mut self,
        h: IrHash,
        mask: u64,
        next: u64,
        cost: i32,
        cap: usize,
    ) {
        self.touch_hier_entry_persisted(h, |he| {
            let stop = he.stop_mut();
            let ch = if stop.support_edges.len() < cap || stop.support_edges.contains_key(&mask) {
                stop.support_edges.insert(mask, (next, cost)) != Some((next, cost))
            } else {
                false
            };
            (ch, ())
        });
    }
    pub(crate) fn get_or_build_date_slice<F: FnOnce() -> Option<DateSlice>>(
        &mut self,
        region: &RegionIr,
        sv: usize,
        cap: usize,
        build: F,
    ) -> Option<DateSlice> {
        let h = region.ir_hash;
        if let Some(c) = self.peek_hier(h, |he| he.stop.as_deref()?.date_slices.get(&sv).cloned()) {
            return c;
        }
        let val = build();
        self.touch_hier_entry_persisted(h, |he| {
            let stop = he.stop_mut();
            let ch = if stop.date_slices.len() < cap {
                stop.date_slices.insert(sv, val.clone()).is_none()
            } else {
                false
            };
            (ch, val)
        })
    }
    pub(crate) fn get_or_build_payment_shape<F: FnOnce() -> Option<PaymentShape>>(
        &mut self,
        h: IrHash,
        build: F,
    ) -> Option<PaymentShape> {
        if (self.hier_dispatch_mask(h) & super::hier_aux::DISPATCH_NO_PAYMENT) != 0 {
            return None;
        }
        if let Some(s) = self.peek_hier(h, |he| he.payment.as_ref().map(|p| p.shape.clone())) {
            return Some(s);
        }
        let Some(shape) = build() else {
            self.set_hier_dispatch_flag(h, super::hier_aux::DISPATCH_NO_PAYMENT);
            return None;
        };
        self.touch_hier_entry_persisted(h, |he| {
            let ch = he.payment.is_none();
            if ch {
                he.payment = Some(Box::new(PaymentCacheEntry {
                    shape: shape.clone(),
                    calendars: Vec::new(),
                }));
            }
            (ch, ())
        });
        Some(shape)
    }
    pub(crate) fn lookup_payment_calendar(
        &mut self,
        h: IrHash,
        mask: u64,
        ec: &SmallVec<[Nat; 4]>,
    ) -> Option<CachedCalendar> {
        self.peek_hier(h, |he| {
            let pay = he.payment.as_mut()?;
            let idx = pay
                .calendars
                .iter()
                .position(|c| c.mask == mask && &c.exact_control == ec)?;
            if idx != 0 {
                pay.calendars.swap(0, idx);
            }
            Some(pay.calendars[0].clone())
        })
    }
    pub(crate) fn insert_payment_calendar(&mut self, h: IrHash, cal: CachedCalendar, cap: usize) {
        self.touch_hier_entry_persisted(h, |he| {
            let mut ch = false;
            if let Some(ref mut pay) = he.payment {
                if !pay
                    .calendars
                    .iter()
                    .any(|c| c.mask == cal.mask && c.exact_control == cal.exact_control)
                {
                    if pay.calendars.len() >= cap {
                        pay.calendars.pop();
                    }
                    pay.calendars.insert(0, cal);
                    ch = true;
                }
            }
            (ch, ())
        });
    }
    pub(crate) fn store_compiled_calendar(
        &mut self,
        h: IrHash,
        mask: u64,
        ec: &SmallVec<[Nat; 4]>,
        comp: CompiledCalendar,
    ) {
        self.touch_hier_entry_persisted(h, |he| {
            let mut ch = false;
            if let Some(c) = he.payment.as_mut().and_then(|p| {
                p.calendars
                    .iter_mut()
                    .find(|c| c.mask == mask && &c.exact_control == ec)
            }) {
                if c.compiled.is_none() {
                    c.compiled = Some(comp);
                    ch = true;
                }
            }
            (ch, ())
        });
    }
    pub(crate) fn get_or_build_child_orbit<F: FnOnce() -> Option<ChildOrbit>>(
        &mut self,
        h: IrHash,
        mask: u64,
        sv: usize,
        cap: usize,
        build: F,
    ) -> Option<ChildOrbit> {
        if let Some(o) = self.peek_hier(h, |he| {
            he.child_orbits
                .iter()
                .find(|o| o.mask == mask && o.stop_var == sv)
                .map(|o| o.orbit.clone())
        }) {
            return Some(o);
        }
        let orbit = build()?;
        self.touch_hier_entry_persisted(h, |he| {
            if he.child_orbits.len() >= cap {
                he.child_orbits.remove(0);
            }
            he.child_orbits.push(CachedChildOrbit {
                mask,
                stop_var: sv,
                orbit: orbit.clone(),
            });
            (true, Some(orbit))
        })
    }
    pub(crate) fn with_qctx<R>(&mut self, f: impl FnOnce(&mut PoolQCtx<'_>) -> R) -> R {
        let mut ctx = PoolQCtx {
            qcache: &mut self.evict_heap.qcache,
            leaf_matrices: &mut self.leaf_matrices,
            stats: &mut self.stats,
            clock: &mut self.clock,
            tracked_bytes: &mut self.tracked_bytes,
            touches: Vec::new(),
        };
        let out = f(&mut ctx);
        for (ts, k) in ctx.touches {
            self.record_touch(ts, k);
        }
        self.enforce_budget();
        out
    }
    pub(crate) fn qcache_counts_tuple(&self) -> (usize, usize, usize, usize, usize) {
        let q = &self.evict_heap.qcache;
        (
            q.summaries.len(),
            q.pure_d0_trees.len(),
            q.guarded_d0.len(),
            q.lower_plans.len(),
            q.proj_cycles.len(),
        )
    }
}

#[test]
fn loaded_summary_has_the_same_charge_as_a_new_one() {
    let op = CompactOp::from_slices(&[0, 1], &[], &[2]);
    let ir = blind_ir::region_from_flat_ops(vec![op], 3);
    let mut hot = Pool::default();
    let summary = hot.get_or_build_child_summary(&ir);
    let mut cold = Pool::default();
    cold.insert_loaded_summary(ir.ir_hash, summary);
    assert_eq!(cold.stats().tracked_bytes, hot.stats().tracked_bytes);
    assert!(!cold.has_dirty());
}

#[test]
fn stale_lru_touches_preserve_persistence_flags() {
    let op = CompactOp::from_slices(&[0, 1], &[], &[2]);
    let ir = blind_ir::region_from_flat_ops(vec![op], 3);
    for persist in [false, true] {
        let mut pool = Pool::default();
        pool.register_canonical_tree(&ir);
        pool.warm_child_summary(&ir);
        let (mh, sh, _) = pool.intern_matrix_and_support_opt(NatMatrix::identity(2), persist);
        let (cold, _, _) = pool.intern_matrix_and_support(NatMatrix::identity(3));
        // Move initial touches out of the coalescing buffer before refreshing the hot keys.
        pool.rebuild_evict_heap();
        pool.warm_child_summary(&ir);
        pool.intern_matrix_and_support_opt(NatMatrix::identity(2), persist);
        pool.config.max_ram_bytes = pool.tracked_bytes - 1;
        pool.enforce_budget();

        assert!(pool.get_matrix(&cold).is_none());
        assert!(pool.get_matrix(&mh).is_some());
        assert!(pool.get_support(&sh).is_some());
        assert!(pool.dirty_summaries.contains(&ir.ir_hash));
        assert_eq!(pool.dirty_matrices.contains(&mh), persist);
        assert_eq!(pool.dirty_supports.contains(&sh), persist);
        assert_eq!(pool.matrix_cache[&mh].is_ephemeral(), !persist);
        assert_eq!(pool.support_cache[&sh].is_ephemeral(), !persist);
    }
}
