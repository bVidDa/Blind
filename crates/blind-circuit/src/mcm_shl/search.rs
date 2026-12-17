#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use super::*;

const TT_CAP: usize = 524_288;
const LSHIFT_TOTAL_BUDGET: usize = 400_000;
const AOP_TOTAL_BUDGET: usize = 2_400_000;
const MIN_CHILD_BUDGET: usize = 48_000;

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
    pub max_nodes: Option<usize>,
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

/// Exact collision-free canonical key for odd bases of any length (used in optimality proofs).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ExactBasisKey {
    Small([i64; 24], u8),
    Wide(Vec<i64>),
}

impl ExactBasisKey {
    #[inline]
    fn from_slice(basis: &[i64]) -> Self {
        if basis.len() <= 24 {
            let mut vals = [0i64; 24];
            vals[..basis.len()].copy_from_slice(basis);
            vals[..basis.len()].sort_unstable();
            Self::Small(vals, basis.len() as u8)
        } else {
            let mut vals = basis.to_vec();
            vals.sort_unstable();
            Self::Wide(vals)
        }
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
    let (mut metas, mut map) = (Vec::with_capacity(req_odds.len()), FxHashMap::default());
    for (idx, &t) in req_odds.iter().enumerate() {
        let (ti, mut div_map) = (t as i128, FxHashMap::<i64, u32>::default());
        for s in 1..=MAX_SAFE_SHIFT {
            let p = 1i128 << s;
            if p - 1 > ti {
                break;
            }
            for (d, ok) in [(p + 1, true), (p - 1, s >= 2)] {
                if ok && ti % d == 0 {
                    let w = (ti / d) as i64;
                    if w > 1 && (w & 1) == 1 {
                        div_map
                            .entry(w)
                            .and_modify(|m| *m = (*m).min(s))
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
    (meta.csd as u64) > max_two
        && !meta
            .divisors
            .iter()
            .any(|&(_, wc, _)| (wc as u64) <= max_single)
}

pub(super) fn admissible_root_lb(req_odds: &[i64], metas: &[TargetMeta]) -> usize {
    let mut lb = metas
        .iter()
        .fold(req_odds.len(), |acc, m| acc.max(csd_ops_lb(1, m.csd)));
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
    let (mut out, max_w_csd) = (FxHashSet::default(), max_b_csd.saturating_mul(2));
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
fn par_find_first<T: Send, F: Fn(usize) -> (Option<T>, bool) + Sync>(
    n: usize,
    parallel: bool,
    stop_on_any: bool,
    f: F,
) -> (Option<T>, bool) {
    #[cfg(not(target_arch = "wasm32"))]
    if parallel && n > 1 {
        let nw = std::thread::available_parallelism()
            .map_or(1, |p| p.get())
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
                let hs: Vec<_> = (0..nw)
                    .map(|_| {
                        s.spawn(|| {
                            let mut local = Vec::new();
                            while !(stop_on_any && stop.load(Ordering::Relaxed)) {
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
                for h in hs {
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
        if !bwd.is_empty() {
            let mut hits: Vec<_> = gen_lshift_succs(&cb, &cs, st.ctx.cfg)
                .into_iter()
                .filter(|(w, _)| bwd.contains(w))
                .collect();
            hits.sort_unstable_by_key(|&(w, _)| w);
            for (w, op_w) in hits {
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
    let (mut cb, mut cs, mut cr, mut co) = (
        vec![1i64],
        FxHashSet::default(),
        req_odds.to_vec(),
        Vec::new(),
    );
    cs.insert(1i64);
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
        let total = ctx.max_nodes.unwrap_or(LSHIFT_TOTAL_BUDGET);
        if total == 0 {
            return (None, false);
        }
        let mut st = BranchState::new(ctx, total);
        return (
            idfs_lshift_inner(&cb, &cs, &cr, &co, rem_budget, &mut st),
            st.nodes_left > 0,
        );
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
    let (child_budget, n_search, truncated) = match ctx.max_nodes {
        _ if succs.is_empty() => return (None, true),
        Some(0) => return (None, false),
        Some(limit) if limit < succs.len() => (1usize, limit, true),
        Some(limit) => (limit / succs.len(), succs.len(), false),
        None => (
            (LSHIFT_TOTAL_BUDGET / succs.len()).max(MIN_CHILD_BUDGET),
            succs.len(),
            false,
        ),
    };
    let (sol, all_complete) = par_find_first(n_search, parallel, false, |idx| {
        let (w, op_w) = succs[idx];
        let (mut nb, mut ns, mut no) = (cb.clone(), cs.clone(), co.clone());
        nb.push(w);
        ns.insert(w);
        no.push(op_w);
        let mut st = BranchState::new(ctx, child_budget);
        (
            idfs_lshift_inner(&nb, &ns, &cr, &no, rem_budget - 1, &mut st),
            st.nodes_left > 0,
        )
    });
    (sol, all_complete && !truncated)
}

fn visit_a_op_succs<F: FnMut(i64) -> bool>(
    cb: &[i64],
    cfg: SearchCfg,
    min_pair_csd: u32,
    mut visit: F,
) -> bool {
    let (s_max, cap) = (cfg.max_shift.min(MAX_SAFE_SHIFT), cfg.val_cap as u128);
    let cb_csd: Vec<u32> = if min_pair_csd > 0 {
        cb.iter().map(|&v| csd_weight(v as u64)).collect()
    } else {
        Vec::new()
    };
    let mut emit = |v: u128| v > 1 && v <= cap && visit(v as i64);
    for (i, &a_val) in cb.iter().enumerate() {
        let (a, a_csd) = (a_val as u128, if min_pair_csd > 0 { cb_csd[i] } else { 0 });
        for (j, &b_val) in cb.iter().enumerate().skip(i) {
            if min_pair_csd > 0 && a_csd.saturating_add(cb_csd[j]) < min_pair_csd {
                continue;
            }
            let b = b_val as u128;
            let diff = a.abs_diff(b);
            if emit(odd_part_u128(a + b)) || (diff > 0 && emit(odd_part_u128(diff))) {
                return true;
            }
            for (x, y) in if a_val == b_val {
                [(a, b), (0, 0)]
            } else {
                [(a, b), (b, a)]
            } {
                if x == 0 {
                    continue;
                }
                for s in 1..=s_max {
                    let Some(x_sh) = x.checked_shl(s) else { break };
                    let d = x_sh.abs_diff(y);
                    if emit(x_sh + y) || (d > 0 && emit(d)) {
                        return true;
                    }
                    if x_sh > cap + y {
                        break;
                    }
                }
            }
        }
    }
    false
}

/// Strictly admissible streaming Gustafsson A-distance 1 MITM leaf check (`rem_budget == cr.len() + 1`).
fn a_op_leaf_mitm(
    cb: &[i64],
    cs: &FxHashSet<i64>,
    cr: &[i64],
    max_b: u32,
    ctx: SearchCtx<'_>,
) -> bool {
    let max_shift = ctx.cfg.max_shift;
    let mut min_pair_csd = 0u32;
    if cr.len() == 1 {
        let meta = &ctx.metas[ctx.meta_map[&cr[0]]];
        let max_w_csd = max_b.saturating_mul(2);
        if meta.csd > max_b.saturating_mul(3) {
            return meta.divisors.iter().any(|&(w, wc, ms)| {
                wc <= max_w_csd
                    && ms <= max_shift
                    && w <= ctx.cfg.val_cap
                    && can_make_a_op(cb, w, max_shift)
            });
        }
        let has_div = meta
            .divisors
            .iter()
            .any(|&(_, wc, ms)| wc <= max_w_csd && ms <= max_shift);
        min_pair_csd = if has_div {
            meta.csd.div_ceil(2).min(meta.csd.saturating_sub(max_b))
        } else {
            meta.csd.saturating_sub(max_b)
        };
    }
    let bwd = collect_bwd_set(cb, cs, cr, max_b, ctx, true);
    if bwd.is_empty() {
        return false;
    }
    let mut tested_multi: FxHashSet<i64> = FxHashSet::default();
    visit_a_op_succs(cb, ctx.cfg, min_pair_csd, |wi| {
        if !bwd.contains(&wi) {
            return false;
        }
        if cr.len() == 1 {
            can_make_a_op_with_new(cb, wi, cr[0], max_shift)
        } else if tested_multi.insert(wi) {
            let (mut nb, mut ns, mut nr) = (cb.to_vec(), cs.clone(), cr.to_vec());
            nb.push(wi);
            ns.insert(wi);
            absorb_a_op_targets(&mut nb, &mut ns, &mut nr, max_shift);
            nr.is_empty()
        } else {
            false
        }
    })
}

fn gen_a_op_succs_min_csd(
    cb: &[i64],
    cs: &FxHashSet<i64>,
    cfg: SearchCfg,
    min_csd: u32,
) -> Vec<(i64, u32)> {
    let (mut seen, mut out) = (FxHashSet::default(), Vec::new());
    visit_a_op_succs(cb, cfg, if min_csd <= 1 { 0 } else { min_csd }, |vi| {
        if !cs.contains(&vi) && seen.insert(vi) {
            let wc = csd_weight(vi as u64);
            if wc >= min_csd {
                out.push((vi, wc));
            }
        }
        false
    });
    out.sort_unstable_by_key(|&(w, _)| w);
    out
}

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
    if st.tt.get(&exact_key).is_some_and(|&f| f >= rb_u8) {
        return Ok(false);
    }
    if rem_budget == cr.len() + 1 {
        if a_op_leaf_mitm(&cb, &cs, &cr, max_b, st.ctx) {
            return Ok(true);
        }
        st.record_tt(exact_key, rb_u8);
        return Ok(false);
    }
    if cr.len() == 1 && rem_budget == 3 {
        let t = cr[0];
        let meta = &st.ctx.metas[st.ctx.meta_map[&t]];
        let mut min_next_csd = 1u32;
        if single_target_csd_impossible(max_b, meta, 2) {
            let (mut c, lim) = (max_b + 1, max_b.saturating_mul(2));
            while c <= lim && single_target_csd_impossible(c, meta, 2) {
                c += 1;
            }
            if c > lim {
                st.record_tt(exact_key, rb_u8);
                return Ok(false);
            }
            min_next_csd = c;
        }
        for (w, wc) in gen_a_op_succs_min_csd(&cb, &cs, st.ctx.cfg, min_next_csd) {
            if st.nodes_left == 0 {
                return Err(());
            }
            st.nodes_left -= 1;
            if can_make_a_op_with_new(&cb, w, t, max_shift) {
                return Ok(true);
            }
            cb.push(w);
            cs.insert(w);
            let ck = ExactBasisKey::from_slice(&cb);
            if !st.tt.get(&ck).is_some_and(|&f| f >= 2) {
                if a_op_leaf_mitm(&cb, &cs, &cr, max_b.max(wc), st.ctx) {
                    return Ok(true);
                }
                st.record_tt(ck, 2);
            }
            cs.remove(&w);
            cb.pop();
        }
        st.record_tt(exact_key, rb_u8);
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
    st.record_tt(exact_key, rb_u8);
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
        let total = ctx.max_nodes.unwrap_or(AOP_TOTAL_BUDGET);
        return total > 0
            && matches!(
                exists_a_op_inner(&cb, &cs, &cr, rem_budget, &mut BranchState::new(ctx, total)),
                Ok(false)
            );
    }
    let succs: Vec<i64> = gen_a_op_succs(&cb, &cs, ctx.cfg)
        .into_iter()
        .filter(|&w| !rem_csd_impossible(max_b.max(csd_weight(w as u64)), &cr, ctx, rem_budget - 1))
        .collect();
    let child_budget = match ctx.max_nodes {
        _ if succs.is_empty() => return true,
        Some(limit) if limit < succs.len() => return false,
        Some(limit) => limit / succs.len(),
        None => (AOP_TOTAL_BUDGET / succs.len()).max(MIN_CHILD_BUDGET),
    };
    let root_succs = &succs;
    let (cex, _) = par_find_first(succs.len(), parallel, true, |idx| {
        let (mut nb, mut ns) = (cb.clone(), cs.clone());
        nb.push(root_succs[idx]);
        ns.insert(root_succs[idx]);
        let mut st = BranchState::new(ctx, child_budget);
        if rem_budget >= 3 && idx > 0 {
            let rb_sym = (rem_budget - 2).min(u8::MAX as usize) as u8;
            let mut sym_b = nb.clone();
            sym_b.push(0);
            let last = sym_b.len() - 1;
            for &prev_w in &root_succs[..idx] {
                sym_b[last] = prev_w;
                st.record_tt(ExactBasisKey::from_slice(&sym_b), rb_sym);
            }
        }
        let not_proved = !matches!(
            exists_a_op_inner(&nb, &ns, &cr, rem_budget - 1, &mut st),
            Ok(false)
        );
        (not_proved.then_some(()), true)
    });
    cex.is_none()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify_mcm_circuit;

    const FIR_12B: [i64; 10] = [381, 629, 955, 1347, 1781, 2233, 2679, 3095, 3459, 3751];
    const FIR_10T_CERT: [i64; 10] = [3, 5, 7, 9, 15, 19, 27, 45, 75, 113];

    #[test]
    fn scm_699829_proved_optimal_and_deterministic() {
        let t0 = std::time::Instant::now();
        let par = synthesize_mcm_shl_with_options(&[699_829], 24, None, None, true);
        let ms = t0.elapsed().as_millis();
        verify_mcm_circuit(&par).unwrap();
        assert_eq!(
            synthesize_mcm_shl_with_options(&[699_829], 24, None, Some(4_000), true),
            synthesize_mcm_shl_with_options(&[699_829], 24, None, Some(4_000), false)
        );
        println!(
            "[mcm] SCM 699829: ops={}, proved_optimal={}, par={ms}ms",
            par.op_count, par.proved_optimal
        );
        assert!(par.op_count == 6 && par.proved_optimal);
        for tiny in [0, 1, 5, 25] {
            let lim = synthesize_mcm_shl_with_options(&[699_829], 24, None, Some(tiny), true);
            verify_mcm_circuit(&lim).unwrap();
            assert!(!lim.proved_optimal);
        }
    }

    #[test]
    fn fir12b_and_adversarial_admissibility() {
        let t0 = std::time::Instant::now();
        let par = synthesize_mcm_shl_with_options(&FIR_12B, 12, None, None, true);
        let ms = t0.elapsed().as_millis();
        verify_mcm_circuit(&par).unwrap();
        assert_eq!(
            synthesize_mcm_shl_with_options(&FIR_12B, 12, None, Some(4_000), true),
            synthesize_mcm_shl_with_options(&FIR_12B, 12, None, Some(4_000), false)
        );
        println!(
            "[mcm] FIR-12b: ops={}, proved_optimal={}, time={ms}ms",
            par.op_count, par.proved_optimal
        );
        assert!(par.op_count <= 15);
        let (metas, meta_map) = build_target_metas(&FIR_12B);
        let a_ctx = SearchCtx {
            cfg: SearchCfg {
                max_shift: 14,
                val_cap: i64::MAX / 4,
            },
            metas: &metas,
            meta_map: &meta_map,
            max_nodes: None,
        };
        assert!(prove_no_a_op_within(&FIR_12B, 13, a_ctx, true));
        let lim = synthesize_mcm_shl_with_options(&FIR_12B, 12, None, Some(5), true);
        verify_mcm_circuit(&lim).unwrap();
        assert!(!lim.proved_optimal);
        let cert = synthesize_mcm_shl_with_options(&FIR_10T_CERT, 12, None, None, true);
        verify_mcm_circuit(&cert).unwrap();
        assert!(cert.proved_optimal && cert.op_count == 10);
    }
}
