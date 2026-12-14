#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use super::*;

const TT_CAP: usize = 262_144;
const LSHIFT_TOTAL_BUDGET: usize = 120_000;
const AOP_TOTAL_BUDGET: usize = 160_000;
const MIN_CHILD_BUDGET: usize = 6_000;

/// Precomputed CSD metadata for one required positive odd target.
#[derive(Debug, Clone)]
pub(super) struct TargetMeta {
    pub csd: u32,
    /// Odd divisors `w > 1` with `target = w * (2^s +/- 1)`: `(w, csd(w), min_shift)`.
    pub divisors: Vec<(i64, u32, u32)>,
}

/// Shared read-only search context.
#[derive(Clone, Copy)]
pub(super) struct SearchCtx<'a> {
    pub cfg: SearchCfg,
    pub metas: &'a [TargetMeta],
    pub meta_map: &'a FxHashMap<i64, usize>,
}

/// Mutable per-branch IDA* / A-op state (transposition table + node budget).
struct BranchState<'a, K> {
    ctx: SearchCtx<'a>,
    tt: FxHashMap<K, u8>,
    nodes_left: usize,
}

impl<'a, K: Eq + std::hash::Hash> BranchState<'a, K> {
    #[inline]
    fn new(ctx: SearchCtx<'a>, nodes_left: usize) -> Self {
        Self {
            ctx,
            tt: FxHashMap::default(),
            nodes_left,
        }
    }

    #[inline]
    fn record_tt(&mut self, key: K, rb_u8: u8) {
        if self.tt.len() < TT_CAP {
            self.tt
                .entry(key)
                .and_modify(|v| *v = (*v).max(rb_u8))
                .or_insert(rb_u8);
        }
    }
}

/// Exact collision-free canonical key for small odd bases (used in optimality proofs).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct ExactBasisKey {
    vals: [i64; 12],
    len: u8,
}

impl ExactBasisKey {
    #[inline]
    fn from_slice(basis: &[i64]) -> Option<Self> {
        if basis.len() > 12 {
            return None;
        }
        let mut vals = [0i64; 12];
        vals[..basis.len()].copy_from_slice(basis);
        vals[..basis.len()].sort_unstable();
        Some(Self {
            vals,
            len: basis.len() as u8,
        })
    }
}

/// Canonical 64-bit hash of the sorted odd basis (zero heap allocation for `len <= 16`).
#[inline]
fn hash_basis_u64(basis: &[i64]) -> u64 {
    let (mut stack, mut heap) = ([0i64; 16], Vec::new());
    let sorted: &[i64] = if basis.len() <= 16 {
        stack[..basis.len()].copy_from_slice(basis);
        stack[..basis.len()].sort_unstable();
        &stack[..basis.len()]
    } else {
        heap.extend_from_slice(basis);
        heap.sort_unstable();
        &heap
    };
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
    for &v in sorted {
        let mut x = (v as u64).wrapping_add(0x9e37_79b9_7f4a_7c15);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        h = (h.rotate_left(13) ^ (x ^ (x >> 31))).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    h ^ ((sorted.len() as u64) << 48)
}

/// Precomputes CSD weights and `(2^s +/- 1)` divisors for all required odd targets.
pub(super) fn build_target_metas(req_odds: &[i64]) -> (Vec<TargetMeta>, FxHashMap<i64, usize>) {
    let mut metas = Vec::with_capacity(req_odds.len());
    let mut map = FxHashMap::default();
    for (idx, &t) in req_odds.iter().enumerate() {
        let ti = t as i128;
        let mut div_map: FxHashMap<i64, u32> = FxHashMap::default();
        for s in 1..=MAX_SAFE_SHIFT {
            let p = 1i128 << s;
            if p - 1 > ti {
                break;
            }
            for (denom, ok) in [(p + 1, true), (p - 1, s >= 2)] {
                if ok && ti % denom == 0 {
                    let w = (ti / denom) as i64;
                    if w > 1 && (w & 1) == 1 {
                        div_map
                            .entry(w)
                            .and_modify(|ms| *ms = (*ms).min(s))
                            .or_insert(s);
                    }
                }
            }
        }
        let mut divisors: Vec<_> = div_map
            .into_iter()
            .map(|(w, ms)| (w, csd_weight(w as u64), ms))
            .collect();
        divisors.sort_unstable_by_key(|&(w, _, _)| w);
        metas.push(TargetMeta {
            csd: csd_weight(t as u64),
            divisors,
        });
        map.insert(t, idx);
    }
    (metas, map)
}

/// Strictly admissible CSD impossibility check for a single remaining target at `rem_budget >= 1`.
#[inline]
pub(super) fn single_target_csd_impossible(
    max_b: u32,
    meta: &TargetMeta,
    rem_budget: usize,
) -> bool {
    if rem_budget == 0 {
        return true;
    }
    let m = max_b as u64;
    if rem_budget == 1 {
        return (meta.csd as u64) > m.saturating_mul(2);
    }
    let max_single = m.saturating_mul(1u64 << (rem_budget - 1).min(30));
    if (meta.csd as u64) > max_single.saturating_mul(2) {
        return true;
    }
    let max_two = 3u64
        .saturating_mul(m)
        .saturating_mul(1u64 << (rem_budget - 2).min(30));
    if (meta.csd as u64) > max_two {
        return !meta
            .divisors
            .iter()
            .any(|&(_, wc, _)| (wc as u64) <= max_single);
    }
    false
}

/// Strictly admissible lower bound on ops needed from initial basis `{1}` for `req_odds`.
pub(super) fn admissible_root_lb(req_odds: &[i64], metas: &[TargetMeta]) -> usize {
    let mut lb = req_odds.len();
    for m in metas {
        lb = lb.max(csd_ops_lb(1, m.csd));
    }
    if metas.len() == 1 {
        while lb < 64 && single_target_csd_impossible(1, &metas[0], lb) {
            lb += 1;
        }
    }
    lb
}

#[inline]
fn basis_max_csd(basis: &[i64]) -> u32 {
    basis
        .iter()
        .map(|&v| csd_weight(v as u64))
        .max()
        .unwrap_or(1)
}

#[inline]
fn rem_csd_impossible(max_b: u32, cur_rem: &[i64], ctx: SearchCtx<'_>, rem_budget: usize) -> bool {
    if cur_rem.len() == 1 {
        return single_target_csd_impossible(
            max_b,
            &ctx.metas[ctx.meta_map[&cur_rem[0]]],
            rem_budget,
        );
    }
    let max_rem = cur_rem
        .iter()
        .map(|t| ctx.metas[ctx.meta_map[t]].csd)
        .max()
        .unwrap_or(1);
    csd_ops_lb(max_b, max_rem) > rem_budget
}

/// Collects CSD-filtered backward-1 candidates (`csd(w) <= 2*M`, `2*M + csd(a) >= csd(t)`).
fn collect_bwd_set(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    rem: &[i64],
    max_b_csd: u32,
    ctx: SearchCtx<'_>,
    allow_rshift: bool,
) -> FxHashSet<i64> {
    let mut out = FxHashSet::default();
    let max_w_csd = max_b_csd.saturating_mul(2);
    for &target in rem {
        let meta = &ctx.metas[ctx.meta_map[&target]];
        if allow_rshift {
            for &(w, wc, _) in &meta.divisors {
                if wc <= max_w_csd && w <= ctx.cfg.val_cap && !basis_set.contains(&w) {
                    out.insert(w);
                }
            }
        }
        backward_1_candidates(
            basis,
            basis_set,
            target,
            ctx.cfg,
            allow_rshift,
            Some((max_w_csd, meta.csd)),
            &mut out,
        );
    }
    out
}

/// Deterministic parallel/sequential driver returning the lowest-index `Some(T)` and completeness.
fn par_find_first<T, F>(n: usize, parallel: bool, stop_on_any: bool, f: F) -> (Option<T>, bool)
where
    T: Send,
    F: Fn(usize) -> (Option<T>, bool) + Sync,
{
    #[cfg(not(target_arch = "wasm32"))]
    if parallel && n > 1 {
        let nw = std::thread::available_parallelism()
            .map(|p| p.get())
            .unwrap_or(1)
            .min(n)
            .max(1);
        if nw > 1 {
            let (cursor, best_idx, stop) = (
                AtomicUsize::new(0),
                AtomicUsize::new(usize::MAX),
                AtomicBool::new(false),
            );
            let mut slots: Vec<Option<(Option<T>, bool)>> = (0..n).map(|_| None).collect();
            let f_ref = &f;
            std::thread::scope(|s| {
                let handles: Vec<_> = (0..nw)
                    .map(|_| {
                        s.spawn(|| {
                            let mut local = Vec::new();
                            loop {
                                if stop_on_any && stop.load(Ordering::Relaxed) {
                                    break;
                                }
                                let idx = cursor.fetch_add(1, Ordering::Relaxed);
                                if idx >= n || idx >= best_idx.load(Ordering::Relaxed) {
                                    break;
                                }
                                let res = f_ref(idx);
                                if res.0.is_some() {
                                    best_idx.fetch_min(idx, Ordering::Relaxed);
                                    if stop_on_any {
                                        stop.store(true, Ordering::Relaxed);
                                    }
                                }
                                local.push((idx, res));
                            }
                            local
                        })
                    })
                    .collect();
                for h in handles {
                    for (idx, res) in h.join().expect("mcm search worker panicked") {
                        slots[idx] = Some(res);
                    }
                }
            });
            let mut all_complete = true;
            for (sol, complete) in slots.into_iter().flatten() {
                if sol.is_some() {
                    return (sol, true);
                }
                all_complete &= complete;
            }
            return (None, all_complete);
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = (parallel, stop_on_any);

    let mut all_complete = true;
    for idx in 0..n {
        let (sol, complete) = f(idx);
        if sol.is_some() {
            return (sol, true);
        }
        all_complete &= complete;
    }
    (None, all_complete)
}

/// Exact IDFS for strictly-left-shift circuits of length `<= budget` with CSD pruning & TT.
fn idfs_lshift_inner(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    rem: &[i64],
    ops: &[RawOp],
    budget: usize,
    st: &mut BranchState<'_, u64>,
) -> Option<Vec<RawOp>> {
    if st.nodes_left == 0 {
        return None;
    }
    st.nodes_left -= 1;

    let (mut cb, mut cs, mut cr, mut co) = (
        basis.to_vec(),
        basis_set.clone(),
        rem.to_vec(),
        ops.to_vec(),
    );
    let (ops_before, max_shift) = (co.len(), st.ctx.cfg.max_shift);
    absorb_lshift_targets(&mut cb, &mut cs, &mut cr, &mut co, max_shift);
    let used = co.len() - ops_before;
    if used > budget {
        return None;
    }
    let rem_budget = budget - used;
    if cr.is_empty() {
        return Some(co);
    }
    let max_b = basis_max_csd(&cb);
    if rem_budget <= cr.len() || rem_csd_impossible(max_b, &cr, st.ctx, rem_budget) {
        return None;
    }

    let (key, rb_u8) = (hash_basis_u64(&cb), rem_budget.min(u8::MAX as usize) as u8);
    if st.tt.get(&key).is_some_and(|&failed| failed >= rb_u8) {
        return None;
    }

    let bwd = collect_bwd_set(&cb, &cs, &cr, max_b, st.ctx, false);
    if rem_budget == cr.len() + 1 {
        let mut cands: Vec<i64> = bwd.into_iter().collect();
        cands.sort_unstable();
        for w in cands {
            if let Some(op_w) = find_lshift_op_for_target(&cb, w, max_shift) {
                let (mut nb, mut ns, mut nr, mut no) =
                    (cb.clone(), cs.clone(), cr.clone(), co.clone());
                nb.push(w);
                ns.insert(w);
                no.push(op_w);
                absorb_lshift_targets(&mut nb, &mut ns, &mut nr, &mut no, max_shift);
                if nr.is_empty() && no.len() <= co.len() + rem_budget {
                    return Some(no);
                }
            }
        }
        st.record_tt(key, rb_u8);
        return None;
    }

    let mut succs = gen_lshift_succs(&cb, &cs, st.ctx.cfg);
    succs.sort_unstable_by_key(|&(v, _)| {
        (
            !bwd.contains(&v),
            std::cmp::Reverse(csd_weight(v as u64)),
            v,
        )
    });

    let mut exhausted = false;
    for (w, op_w) in succs {
        if rem_csd_impossible(max_b.max(csd_weight(w as u64)), &cr, st.ctx, rem_budget - 1) {
            continue;
        }
        if st.nodes_left == 0 {
            exhausted = true;
            break;
        }
        cb.push(w);
        cs.insert(w);
        co.push(op_w);
        if let Some(sol) = idfs_lshift_inner(&cb, &cs, &cr, &co, rem_budget - 1, st) {
            return Some(sol);
        }
        co.pop();
        cs.remove(&w);
        cb.pop();
    }
    if !exhausted && st.nodes_left > 0 {
        st.record_tt(key, rb_u8);
    }
    None
}

/// Deterministic root-parallel (or sequential) exact strictly-left-shift IDA* search.
pub(super) fn search_exact_lshift(
    req_odds: &[i64],
    budget: usize,
    ctx: SearchCtx<'_>,
    parallel: bool,
) -> (Option<Vec<RawOp>>, bool) {
    let (mut cb, mut cs) = (vec![1i64], FxHashSet::default());
    cs.insert(1i64);
    let (mut cr, mut co) = (req_odds.to_vec(), Vec::new());
    absorb_lshift_targets(&mut cb, &mut cs, &mut cr, &mut co, ctx.cfg.max_shift);
    if co.len() > budget {
        return (None, true);
    }
    let rem_budget = budget - co.len();
    if cr.is_empty() {
        return (Some(co), true);
    }
    let max_b = basis_max_csd(&cb);
    if rem_budget <= cr.len() || rem_csd_impossible(max_b, &cr, ctx, rem_budget) {
        return (None, true);
    }
    if rem_budget == cr.len() + 1 {
        let mut st = BranchState::new(ctx, LSHIFT_TOTAL_BUDGET);
        let sol = idfs_lshift_inner(&cb, &cs, &cr, &co, rem_budget, &mut st);
        return (sol, st.nodes_left > 0);
    }

    let bwd = collect_bwd_set(&cb, &cs, &cr, max_b, ctx, false);
    let mut succs: Vec<_> = gen_lshift_succs(&cb, &cs, ctx.cfg)
        .into_iter()
        .filter(|&(w, _)| {
            !rem_csd_impossible(max_b.max(csd_weight(w as u64)), &cr, ctx, rem_budget - 1)
        })
        .collect();
    succs.sort_unstable_by_key(|&(v, _)| {
        (
            !bwd.contains(&v),
            std::cmp::Reverse(csd_weight(v as u64)),
            v,
        )
    });
    if succs.is_empty() {
        return (None, true);
    }
    let child_budget = (LSHIFT_TOTAL_BUDGET / succs.len()).max(MIN_CHILD_BUDGET);
    par_find_first(succs.len(), parallel, false, |idx| {
        let (w, op_w) = succs[idx];
        let (mut nb, mut ns, mut no) = (cb.clone(), cs.clone(), co.clone());
        nb.push(w);
        ns.insert(w);
        no.push(op_w);
        let mut st = BranchState::new(ctx, child_budget);
        let sol = idfs_lshift_inner(&nb, &ns, &cr, &no, rem_budget - 1, &mut st);
        (sol, st.nodes_left > 0)
    })
}

/// Exact impossibility check in the A-op relaxation (with free right-shift), using exact TT & CSD.
fn exists_a_op_inner(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    rem: &[i64],
    budget: usize,
    st: &mut BranchState<'_, ExactBasisKey>,
) -> Result<bool, ()> {
    if st.nodes_left == 0 {
        return Err(());
    }
    st.nodes_left -= 1;

    let (mut cb, mut cs, mut cr) = (basis.to_vec(), basis_set.clone(), rem.to_vec());
    let (len_before, max_shift) = (cb.len(), st.ctx.cfg.max_shift);
    absorb_a_op_targets(&mut cb, &mut cs, &mut cr, max_shift);
    let used = cb.len() - len_before;
    if used > budget {
        return Ok(false);
    }
    let rem_budget = budget - used;
    if cr.is_empty() {
        return Ok(true);
    }
    let max_b = basis_max_csd(&cb);
    if rem_budget <= cr.len() || rem_csd_impossible(max_b, &cr, st.ctx, rem_budget) {
        return Ok(false);
    }

    let (exact_key, rb_u8) = (
        ExactBasisKey::from_slice(&cb),
        rem_budget.min(u8::MAX as usize) as u8,
    );
    if exact_key.is_some_and(|k| st.tt.get(&k).is_some_and(|&f| f >= rb_u8)) {
        return Ok(false);
    }

    if rem_budget == cr.len() + 1 {
        for w in collect_bwd_set(&cb, &cs, &cr, max_b, st.ctx, true) {
            if can_make_a_op(&cb, w, max_shift) {
                let (mut nb, mut ns, mut nr) = (cb.clone(), cs.clone(), cr.clone());
                nb.push(w);
                ns.insert(w);
                absorb_a_op_targets(&mut nb, &mut ns, &mut nr, max_shift);
                if nr.is_empty() {
                    return Ok(true);
                }
            }
        }
        if let Some(k) = exact_key {
            st.record_tt(k, rb_u8);
        }
        return Ok(false);
    }

    for w in gen_a_op_succs(&cb, &cs, st.ctx.cfg) {
        if rem_csd_impossible(max_b.max(csd_weight(w as u64)), &cr, st.ctx, rem_budget - 1) {
            continue;
        }
        cb.push(w);
        cs.insert(w);
        let res = exists_a_op_inner(&cb, &cs, &cr, rem_budget - 1, st)?;
        cs.remove(&w);
        cb.pop();
        if res {
            return Ok(true);
        }
    }
    if let Some(k) = exact_key {
        st.record_tt(k, rb_u8);
    }
    Ok(false)
}

/// Returns `true` ONLY when mathematically proved that NO A-op circuit of length `<= budget`
/// can produce all `req_odds` (deterministic for `parallel = true` and `false`).
pub(super) fn prove_no_a_op_within(
    req_odds: &[i64],
    budget: usize,
    ctx: SearchCtx<'_>,
    parallel: bool,
) -> bool {
    let (mut cb, mut cs, mut cr) = (vec![1i64], FxHashSet::default(), req_odds.to_vec());
    cs.insert(1i64);
    absorb_a_op_targets(&mut cb, &mut cs, &mut cr, ctx.cfg.max_shift);
    let used = cb.len() - 1;
    if used > budget {
        return true;
    }
    let rem_budget = budget - used;
    if cr.is_empty() {
        return false;
    }
    let max_b = basis_max_csd(&cb);
    if rem_budget <= cr.len() || rem_csd_impossible(max_b, &cr, ctx, rem_budget) {
        return true;
    }
    if rem_budget == cr.len() + 1 {
        let mut st = BranchState::new(ctx, AOP_TOTAL_BUDGET);
        return matches!(
            exists_a_op_inner(&cb, &cs, &cr, rem_budget, &mut st),
            Ok(false)
        );
    }

    let succs: Vec<i64> = gen_a_op_succs(&cb, &cs, ctx.cfg)
        .into_iter()
        .filter(|&w| !rem_csd_impossible(max_b.max(csd_weight(w as u64)), &cr, ctx, rem_budget - 1))
        .collect();
    if succs.is_empty() {
        return true;
    }
    let child_budget = (AOP_TOTAL_BUDGET / succs.len()).max(MIN_CHILD_BUDGET);
    let (counterexample, _) = par_find_first(succs.len(), parallel, true, |idx| {
        let (mut nb, mut ns) = (cb.clone(), cs.clone());
        nb.push(succs[idx]);
        ns.insert(succs[idx]);
        let mut st = BranchState::new(ctx, child_budget);
        let not_proved = !matches!(
            exists_a_op_inner(&nb, &ns, &cr, rem_budget - 1, &mut st),
            Ok(false)
        );
        (not_proved.then_some(()), true)
    });
    counterexample.is_none()
}
