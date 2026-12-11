use blind_bigint::Nat;
use blind_codec::Limits;
use blind_ir::{CompactOp, ComponentPart, IrHash, RegionDecomposition, RegionIr};
use rustc_hash::FxHashMap;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::Arc;

use crate::d0::power::PowerTouch;
use crate::d0::{
    GuardFlowPlan, LeafMatrix, LeafMatrixHash, LeafNode, MatrixHash, NatMatrix, SupportGraph,
    SupportHash,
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
    pub stop: crate::hierarchy::stop::StopCacheEntry,
    pub payment: Option<PaymentCacheEntry>,
    pub child_orbits: Vec<CachedChildOrbit>,
}

impl HierEntry {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + self.stop.approx_bytes()
            + self
                .payment
                .as_ref()
                .map_or(0, PaymentCacheEntry::approx_bytes)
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

use super::Pool;

#[derive(Clone, Debug)]
pub(super) enum CachedDecomp {
    Singleton,
    Multi(Arc<RegionDecomposition>),
}

#[derive(Clone, Debug)]
pub(crate) struct CacheEntry<T> {
    pub(crate) value: T,
    pub(crate) bytes: usize,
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
    heap: BinaryHeap<Reverse<(u64, EvictKey)>>,
    recent: SmallVec<[(u64, EvictKey); RECENT_TOUCH_CAP]>,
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
    }

    #[inline]
    pub(super) fn record_touch(&mut self, ts: u64, key: EvictKey) {
        self.evict_heap.push(ts, key);
        if self.evict_heap.len() > self.live_cache_entries() * 2 + 64 {
            self.rebuild_evict_heap();
        }
    }

    pub fn insert_loaded_ir(&mut self, ir: Arc<RegionIr>) {
        let (h, b) = (ir.ir_hash, ir.approx_bytes());
        load_cold!(self, ir_cache, h, ir, b, EvictKey::Ir(h));
    }
    pub fn insert_loaded_d0_link(
        &mut self,
        ir_hash: IrHash,
        mat_hash: MatrixHash,
        sup_hash: SupportHash,
    ) {
        if self
            .d0_ir_to_pair
            .insert(ir_hash, (mat_hash, sup_hash))
            .is_none()
        {
            self.stats.disk_loads += 1;
        }
    }
    /// Insert a persisted `(pid, limits) -> ir_hash` mapping loaded from disk without dirtying.
    pub fn insert_loaded_pid_index(&mut self, pid: Nat, limits: Limits, ir_hash: IrHash) {
        if self.pid_index.insert((pid, limits), ir_hash).is_none() {
            self.stats.disk_loads += 1;
        }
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
        let b = summary.approx_bytes();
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
                    items.push(Reverse((e.last_used, $ctor(k))));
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
        push_all!(self.power_cache.plans, EvictKey::PowerPlan);
        push_all!(self.evict_heap.qcache.summaries, EvictKey::Quotient);
        push_all!(self.evict_heap.qcache.pure_d0_trees, EvictKey::PureD0Tree);
        push_all!(self.evict_heap.qcache.guarded_d0, EvictKey::GuardedD0);
        push_all!(self.evict_heap.qcache.lower_plans, EvictKey::LowerPlan);
        push_all!(self.evict_heap.qcache.proj_cycles, EvictKey::ProjCycle);
        push_all!(self.evict_heap.l0_plans.entries, EvictKey::L0Plan);
        for (&id, key) in &self.power_cache.product_ids {
            if let Some(pe) = self.power_cache.products.get(key) {
                items.push(Reverse((pe.last_used, EvictKey::PowerProduct(id))));
            }
        }
        self.evict_heap.rebuild(items);
    }

    /// Evict cold LRU entries until `tracked_bytes <= config.max_ram_bytes`.
    #[inline]
    pub fn enforce_budget(&mut self) {
        if self.tracked_bytes > self.config.max_ram_bytes {
            self.enforce_budget_slow();
        }
    }

    fn enforce_budget_slow(&mut self) {
        let mut rebuilt = false;
        while self.tracked_bytes > self.config.max_ram_bytes {
            let Some((ts, victim)) = self.evict_heap.pop() else {
                if !rebuilt {
                    rebuilt = true;
                    self.rebuild_evict_heap();
                    continue;
                }
                break;
            };
            macro_rules! evict_m {
                ($map:expr, $k:expr) => {{
                    if $map.get(&$k).is_none_or(|e| e.last_used != ts) {
                        continue;
                    }
                    $map.remove(&$k).map_or(0, |e| e.bytes)
                }};
            }
            let removed_bytes = match victim {
                EvictKey::Matrix(h) => {
                    // A stale heap entry must not change the live entry's persistence flags.
                    let bytes = evict_m!(self.matrix_cache, h);
                    self.dirty_matrices.remove(&h);
                    self.ephemeral_matrices.remove(&h);
                    bytes
                }
                EvictKey::Support(h) => {
                    let bytes = evict_m!(self.support_cache, h);
                    self.dirty_supports.remove(&h);
                    self.ephemeral_supports.remove(&h);
                    bytes
                }
                EvictKey::LeafMatrix(h) => evict_m!(self.leaf_matrices, h),
                EvictKey::GuardFlow(h) => evict_m!(self.guard_flows, h),
                EvictKey::Summary(h) => {
                    let bytes = evict_m!(self.child_summaries, h);
                    self.dirty_summaries.remove(&h);
                    bytes
                }
                EvictKey::Decomp(h) => evict_m!(self.decomp_cache, h),
                EvictKey::Ir(h) => {
                    if self.ir_cache.get(&h).is_none_or(|e| e.last_used != ts) {
                        continue;
                    }
                    self.pid_index.retain(|_, v| *v != h);
                    self.dirty_pid_index
                        .retain(|k| self.pid_index.contains_key(k));
                    self.dirty_irs.remove(&h);
                    self.ir_cache.remove(&h).map_or(0, |e| e.bytes)
                }
                EvictKey::Hier(h) => evict_m!(self.hier_cache, h),
                EvictKey::PowerPlan(h) => {
                    if self
                        .power_cache
                        .plans
                        .get(&h)
                        .is_none_or(|e| e.last_used != ts)
                    {
                        continue;
                    }
                    self.power_cache.remove_plan(&h)
                }
                EvictKey::PowerProduct(id) => {
                    if !self
                        .power_cache
                        .product_ids
                        .get(&id)
                        .and_then(|k| self.power_cache.products.get(k))
                        .is_some_and(|e| e.last_used == ts)
                    {
                        continue;
                    }
                    self.power_cache.remove_product_by_id(id)
                }
                EvictKey::Quotient(qk) => {
                    let b = evict_m!(self.evict_heap.qcache.summaries, qk);
                    self.evict_heap
                        .qcache
                        .ir_to_quotient
                        .retain(|_, v| *v != qk);
                    b
                }
                EvictKey::PureD0Tree(k) => evict_m!(self.evict_heap.qcache.pure_d0_trees, k),
                EvictKey::GuardedD0(k) => evict_m!(self.evict_heap.qcache.guarded_d0, k),
                EvictKey::LowerPlan(h) => evict_m!(self.evict_heap.qcache.lower_plans, h),
                EvictKey::ProjCycle(h) => evict_m!(self.evict_heap.qcache.proj_cycles, h),
                EvictKey::L0Plan(h) => evict_m!(self.evict_heap.l0_plans.entries, h),
            };
            self.tracked_bytes = self.tracked_bytes.saturating_sub(removed_bytes);
            self.stats.evictions += 1;
        }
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
    *clock = clock.wrapping_add(1);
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
    let bytes = gf.approx_bytes();
    *tracked_bytes += bytes;
    map.entry(key).or_insert(CacheEntry {
        value: gf,
        bytes,
        last_used: now,
    })
}

pub(super) fn leaf_matrix_approx_bytes(lm: &LeafMatrix) -> usize {
    let nb: usize = lm
        .nodes
        .iter()
        .map(|n| match n {
            LeafNode::Leaf { mat, .. } => mat.approx_bytes(),
            _ => 0,
        })
        .sum();
    core::mem::size_of::<LeafMatrix>() + lm.nodes.capacity() * core::mem::size_of::<LeafNode>() + nb
}

pub(super) fn decomp_approx_bytes(d: &RegionDecomposition) -> usize {
    let pb: usize = d
        .parts
        .iter()
        .map(|p| {
            (p.local_to_parent.capacity() + p.additive_local_sinks.capacity()) * 4
                + p.region.approx_bytes()
        })
        .sum();
    core::mem::size_of::<RegionDecomposition>()
        + d.parts.capacity() * core::mem::size_of::<ComponentPart>()
        + (d.untouched_vars.capacity() + d.write_only_sinks.capacity()) * 4
        + pb
}

impl Pool {
    fn touch_hier_entry<R>(&mut self, h: IrHash, f: impl FnOnce(&mut HierEntry) -> R) -> R {
        let now = self.tick();
        let e = self.hier_cache.entry(h).or_insert_with(|| {
            let v = HierEntry::default();
            let b = v.approx_bytes();
            self.tracked_bytes += b;
            CacheEntry {
                value: v,
                bytes: b,
                last_used: now,
            }
        });
        e.last_used = now;
        let (old_b, out) = (e.bytes, f(&mut e.value));
        e.bytes = e.value.approx_bytes();
        self.tracked_bytes = self.tracked_bytes.saturating_sub(old_b) + e.bytes;
        self.record_touch(now, EvictKey::Hier(h));
        self.enforce_budget();
        out
    }

    fn peek_hier<R>(
        &mut self,
        h: IrHash,
        f: impl FnOnce(&mut HierEntry) -> Option<R>,
    ) -> Option<R> {
        let now = self.tick();
        let out = self.hier_cache.get_mut(&h).and_then(|e| {
            let r = f(&mut e.value)?;
            e.last_used = now;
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
        if let Some(c) = self.peek_hier(h, |he| he.stop.dag_bound) {
            return c;
        }
        let v = build();
        self.touch_hier_entry(h, |he| {
            he.stop.dag_bound = Some(v);
            v
        })
    }
    pub(crate) fn lookup_hier_support_edge(&mut self, h: IrHash, mask: u64) -> Option<(u64, i32)> {
        self.peek_hier(h, |he| he.stop.support_edges.get(&mask).copied())
    }
    pub(crate) fn insert_hier_support_edge(
        &mut self,
        h: IrHash,
        mask: u64,
        next: u64,
        cost: i32,
        cap: usize,
    ) {
        self.touch_hier_entry(h, |he| {
            if he.stop.support_edges.len() < cap {
                he.stop.support_edges.insert(mask, (next, cost));
            }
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
        if let Some(c) = self.peek_hier(h, |he| he.stop.date_slices.get(&sv).cloned()) {
            return c;
        }
        let val = build();
        self.touch_hier_entry(h, |he| {
            if he.stop.date_slices.len() < cap {
                he.stop.date_slices.insert(sv, val.clone());
            }
            val
        })
    }
    pub(crate) fn get_or_build_payment_shape<F: FnOnce() -> Option<PaymentShape>>(
        &mut self,
        h: IrHash,
        build: F,
    ) -> Option<PaymentShape> {
        if let Some(s) = self.peek_hier(h, |he| he.payment.as_ref().map(|p| p.shape.clone())) {
            return Some(s);
        }
        let shape = build()?;
        self.touch_hier_entry(h, |he| {
            if he.payment.is_none() {
                he.payment = Some(PaymentCacheEntry {
                    shape: shape.clone(),
                    calendars: Vec::new(),
                });
            }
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
        self.touch_hier_entry(h, |he| {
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
                }
            }
        });
    }
    pub(crate) fn store_compiled_calendar(
        &mut self,
        h: IrHash,
        mask: u64,
        ec: &SmallVec<[Nat; 4]>,
        comp: CompiledCalendar,
    ) {
        self.touch_hier_entry(h, |he| {
            if let Some(c) = he.payment.as_mut().and_then(|p| {
                p.calendars
                    .iter_mut()
                    .find(|c| c.mask == mask && &c.exact_control == ec)
            }) {
                if c.compiled.is_none() {
                    c.compiled = Some(comp);
                }
            }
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
        self.touch_hier_entry(h, |he| {
            if he.child_orbits.len() >= cap {
                he.child_orbits.remove(0);
            }
            he.child_orbits.push(CachedChildOrbit {
                mask,
                stop_var: sv,
                orbit: orbit.clone(),
            });
            Some(orbit)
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
        assert_eq!(pool.ephemeral_matrices.contains(&mh), !persist);
        assert_eq!(pool.ephemeral_supports.contains(&sh), !persist);
    }
}
