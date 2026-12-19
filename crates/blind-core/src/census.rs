#[path = "census_classify.rs"]
mod census_classify;
pub use census_classify::classify_region_engine;

use crate::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::lower_tree;
use census_classify::{
    classify_region_engine_with_l0_slot, guard_flow_quotient_hash, hash_to_hex,
    hierarchy_label_rank, hierarchy_sub_slot, l1h1_d0_regime_slot, pure_d0_quotient_hash,
    HIER_SUB_SLOTS, HIER_SUB_VARIANTS, L0_FRONTIER_LABELS, L1H1_D0_REGIME_LABELS,
    L1H1_D0_REGIME_SLOTS, QUOTIENT_TOP_K,
};

pub(crate) const FAST_HIER_SUB_SLOTS: usize = HIER_SUB_SLOTS;
pub(crate) const FAST_L1H1_D0_REGIME_SLOTS: usize = L1H1_D0_REGIME_SLOTS;
pub(crate) const FAST_L1H1_D0_REGIME_LABELS: [&str; L1H1_D0_REGIME_SLOTS] = L1H1_D0_REGIME_LABELS;

#[inline]
pub(crate) fn fast_classify_region_with_l0_slot(
    ir: &blind_ir::RegionIr,
) -> (EngineClass, Option<usize>) {
    classify_region_engine_with_l0_slot(ir)
}

#[inline]
pub(crate) fn fast_hierarchy_sub_slot(ir: &blind_ir::RegionIr, cls: HierarchyClass) -> usize {
    hierarchy_sub_slot(ir, cls)
}

#[inline]
pub(crate) fn fast_l1h1_d0_regime_slot(ir: &blind_ir::RegionIr) -> Option<usize> {
    l1h1_d0_regime_slot(ir)
}
use core::fmt;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

/// Orthogonal classification of a `RegionIr` by which execution engine handles it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EngineClass {
    TrivialNoOp,
    PureD0Unguarded,
    GuardFlowD0,
    NonrenewableL0,
    FiniteSupplyL0,
    ResourceLoopDeltaClosed,
    ResourceLoopAutonomousD0,
    ResourceLoopMixed,
    SynchronizedPairL0,
    PostPass1PrefixL0,
    GradedKerFaceL0,
    OuterD0QuotientL0,
    ConeClosedL0,
    ParametricClosedL0,
    GeneralL0,
    Hierarchical(usize),
}

impl EngineClass {
    #[must_use]
    pub fn label(&self) -> String {
        format!("{self:?}")
    }
}

impl fmt::Display for EngineClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.label())
    }
}

/// Per-class aggregate metrics from a PID coverage census.
#[derive(Debug, Clone, PartialEq)]
pub struct CensusClassStats {
    pub class: EngineClass,
    pub label: String,
    pub count: u64,
    pub percentage: f64,
    pub samples: Vec<String>,
}

/// Sub-engine aggregate metrics for `Hierarchical(_)` PIDs in a census.
#[derive(Debug, Clone, PartialEq)]
pub struct HierarchyBreakdownStats {
    pub class: HierarchyClass,
    pub label: String,
    pub count: u64,
    pub percentage: f64,
    pub total_percentage: f64,
    pub samples: Vec<String>,
}

/// A single equivalence class in the structural quotient summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientClass {
    pub hash_hex: String,
    pub count: u64,
    pub min_pid: String,
}

/// Equivalence-class compression metrics for `PureD0Unguarded` and `GuardFlowD0`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct QuotientSummary {
    pub d0_total: u64,
    pub d0_unique_matrices: u64,
    pub d0_top_classes: Vec<QuotientClass>,
    pub guard_flow_total: u64,
    pub guard_flow_unique_classes: u64,
    pub guard_flow_top_classes: Vec<QuotientClass>,
}

/// Sub-class aggregate metrics for Wave 18 L0 coverage & remaining `GeneralL0` frontier.
#[derive(Debug, Clone, PartialEq)]
pub struct L0FrontierStats {
    pub label: String,
    pub count: u64,
    pub percentage: f64,
    pub total_percentage: f64,
    pub samples: Vec<String>,
}

/// Per-regime breakdown metrics for canonical `L1H1-D0` PIDs in a census.
#[derive(Debug, Clone, PartialEq)]
pub struct L1H1D0RegimeStats {
    pub regime: String,
    pub count: u64,
    pub percentage: f64,
    pub total_percentage: f64,
    pub samples: Vec<String>,
}

/// Summary report returned by `run_census`.
#[derive(Debug, Clone, PartialEq)]
pub struct CensusReport {
    pub start: Nat,
    pub count: u64,
    pub total_decoded: u64,
    pub decode_errors: u64,
    pub elapsed_ms: f64,
    pub pids_per_sec: f64,
    pub classes: Vec<CensusClassStats>,
    pub hierarchy_breakdown: Vec<HierarchyBreakdownStats>,
    pub l0_frontier: Vec<L0FrontierStats>,
    pub l1h1_d0_breakdown: Vec<L1H1D0RegimeStats>,
    pub quotient: Option<QuotientSummary>,
}

#[derive(Default)]
pub(crate) struct WorkerPartial {
    pub(crate) counts: BTreeMap<EngineClass, (u64, Vec<String>)>,
    pub(crate) hier_counts: [u64; HIER_SUB_SLOTS],
    pub(crate) hier_samples: [Vec<String>; HIER_SUB_SLOTS],
    pub(crate) l0_counts: [u64; 7],
    pub(crate) l0_samples: [Vec<String>; 7],
    pub(crate) l1h1_d0_counts: [u64; L1H1_D0_REGIME_SLOTS],
    pub(crate) l1h1_d0_samples: [Vec<String>; L1H1_D0_REGIME_SLOTS],
    pub(crate) total_decoded: u64,
    pub(crate) decode_errors: u64,
    d0_total: u64,
    d0_classes: FxHashMap<[u8; 16], (u64, Nat)>,
    gf_total: u64,
    gf_classes: FxHashMap<[u8; 16], (u64, Nat)>,
}

impl WorkerPartial {
    fn record_cls(&mut self, cls: EngineClass, cap: usize, label: impl FnOnce() -> String) {
        self.total_decoded += 1;
        let e = self.counts.entry(cls).or_insert_with(|| (0, Vec::new()));
        e.0 += 1;
        if e.1.len() < cap {
            e.1.push(label());
        }
    }

    fn record_l0_slot(&mut self, slot: usize, cap: usize, label: impl FnOnce() -> String) {
        self.l0_counts[slot] += 1;
        if self.l0_samples[slot].len() < cap {
            self.l0_samples[slot].push(label());
        }
    }
}

fn run_census_chunk(
    chunk_start: Nat,
    chunk_count: u64,
    limits: &Limits,
    sample_cap: usize,
    with_quotient: bool,
) -> WorkerPartial {
    let mut wp = WorkerPartial::default();
    if !with_quotient {
        if let Some(mode) = crate::census_fast_tree::FastTreeLimits::from_limits(limits) {
            if let Some(start_u64) = chunk_start.to_u64() {
                if chunk_count == 0 || start_u64.checked_add(chunk_count - 1).is_some() {
                    return crate::census_fast_tree::run_fast_tree_census_chunk_u64(
                        mode,
                        start_u64,
                        chunk_count,
                        sample_cap,
                    );
                }
            }
        }
    }
    let fast_l0 = limits.max_depth == Some(0) && !with_quotient;
    if fast_l0 {
        if let Some(start_u64) = chunk_start.to_u64() {
            if chunk_count == 0 || start_u64.checked_add(chunk_count - 1).is_some() {
                for offset in 0..chunk_count {
                    let p = start_u64 + offset;
                    if let Some(cls) = crate::l0::fast_census::try_classify_l0_u64_fast(
                        p,
                        limits.max_deltas,
                        limits.max_variables,
                    ) {
                        wp.record_cls(cls, sample_cap, || p.to_string());
                        continue;
                    }
                    let nat_p = Nat::from_u64(p);
                    match decode(&nat_p, limits, None).and_then(|nodes| lower_tree(&nodes)) {
                        Ok(ir) => {
                            let (cls, l0_slot) = classify_region_engine_with_l0_slot(&ir);
                            wp.record_cls(cls, sample_cap, || p.to_string());
                            if let Some(slot) = l0_slot {
                                wp.record_l0_slot(slot, sample_cap, || p.to_string());
                            }
                        }
                        Err(_) => wp.decode_errors += 1,
                    }
                }
                return wp;
            }
        }
    }
    let mut pid = chunk_start;
    for _ in 0..chunk_count {
        match decode(&pid, limits, None).and_then(|nodes| lower_tree(&nodes)) {
            Ok(ir) => {
                let (cls, l0_slot) = classify_region_engine_with_l0_slot(&ir);
                wp.record_cls(cls, sample_cap, || pid.to_decimal_string());
                if let Some(slot) = l0_slot {
                    wp.record_l0_slot(slot, sample_cap, || pid.to_decimal_string());
                }
                if matches!(cls, EngineClass::Hierarchical(_)) {
                    let slot = hierarchy_sub_slot(&ir, classify_hierarchy_kind(&ir));
                    wp.hier_counts[slot] += 1;
                    if wp.hier_samples[slot].len() < sample_cap {
                        wp.hier_samples[slot].push(pid.to_decimal_string());
                    }
                    if let Some(rslot) = l1h1_d0_regime_slot(&ir) {
                        wp.l1h1_d0_counts[rslot] += 1;
                        if wp.l1h1_d0_samples[rslot].len() < sample_cap {
                            wp.l1h1_d0_samples[rslot].push(pid.to_decimal_string());
                        }
                    }
                }
                if with_quotient {
                    match cls {
                        EngineClass::PureD0Unguarded => {
                            wp.d0_total += 1;
                            wp.d0_classes
                                .entry(pure_d0_quotient_hash(&ir))
                                .and_modify(|e| e.0 += 1)
                                .or_insert_with(|| (1, pid.clone()));
                        }
                        EngineClass::GuardFlowD0 => {
                            wp.gf_total += 1;
                            wp.gf_classes
                                .entry(guard_flow_quotient_hash(&ir))
                                .and_modify(|e| e.0 += 1)
                                .or_insert_with(|| (1, pid.clone()));
                        }
                        _ => {}
                    }
                }
            }
            Err(_) => wp.decode_errors += 1,
        }
        pid = pid.add_u64(1);
    }
    wp
}

fn merge_quotient_map(
    dst: &mut FxHashMap<[u8; 16], (u64, Nat)>,
    src: FxHashMap<[u8; 16], (u64, Nat)>,
) {
    for (h, (cnt, min_pid)) in src {
        dst.entry(h)
            .and_modify(|e| {
                e.0 += cnt;
                if min_pid < e.1 {
                    e.1 = min_pid.clone();
                }
            })
            .or_insert((cnt, min_pid));
    }
}

fn merge_samples(dst: &mut Vec<String>, src: impl IntoIterator<Item = String>, cap: usize) {
    if dst.len() < cap {
        let need = cap - dst.len();
        dst.extend(src.into_iter().take(need));
    }
}

fn build_top_classes(map: FxHashMap<[u8; 16], (u64, Nat)>) -> (u64, Vec<QuotientClass>) {
    let unique = map.len() as u64;
    let mut entries: Vec<([u8; 16], u64, Nat)> =
        map.into_iter().map(|(h, (c, p))| (h, c, p)).collect();
    entries.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.2.cmp(&b.2)));
    entries.truncate(QUOTIENT_TOP_K);
    let top = entries
        .into_iter()
        .map(|(h, count, min_pid)| QuotientClass {
            hash_hex: hash_to_hex(&h),
            count,
            min_pid: min_pid.to_decimal_string(),
        })
        .collect();
    (unique, top)
}

/// Decode and classify `count` consecutive PIDs starting from `start` under `limits`.
#[must_use]
pub fn run_census(start: &Nat, count: u64, limits: &Limits, sample_cap: usize) -> CensusReport {
    run_census_with_options(start, count, limits, sample_cap, None, false)
}

/// Decode and classify `count` consecutive PIDs with optional multi-threading and structural quotienting.
#[must_use]
pub fn run_census_with_options(
    start: &Nat,
    count: u64,
    limits: &Limits,
    sample_cap: usize,
    threads: Option<usize>,
    with_quotient: bool,
) -> CensusReport {
    let t0 = Instant::now();
    let num_threads = if count == 0 {
        1
    } else {
        let requested = threads.unwrap_or_else(|| {
            if count >= 20_000 {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
            } else {
                1
            }
        });
        requested.max(1).min(count as usize)
    };

    let mut partials: Vec<(usize, WorkerPartial)> = if num_threads == 1 {
        vec![(
            0,
            run_census_chunk(start.clone(), count, limits, sample_cap, with_quotient),
        )]
    } else {
        let num_chunks = (num_threads * 8).min(count as usize).max(1);
        let base = count / (num_chunks as u64);
        let rem = count % (num_chunks as u64);
        let next_chunk = AtomicUsize::new(0);
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(num_threads);
            for _ in 0..num_threads {
                let next_ref = &next_chunk;
                handles.push(s.spawn(move || {
                    let mut out = Vec::new();
                    loop {
                        let c = next_ref.fetch_add(1, Ordering::Relaxed);
                        if c >= num_chunks {
                            break;
                        }
                        let idx = c as u64;
                        let sub_len = base + u64::from(idx < rem);
                        let off = idx * base + idx.min(rem);
                        out.push((
                            c,
                            run_census_chunk(
                                start.add_u64(off),
                                sub_len,
                                limits,
                                sample_cap,
                                with_quotient,
                            ),
                        ));
                    }
                    out
                }));
            }
            handles
                .into_iter()
                .flat_map(|h| h.join().expect("census worker thread panicked"))
                .collect()
        })
    };
    partials.sort_by_key(|(c, _)| *c);

    let mut tot = WorkerPartial::default();
    for (_, p) in partials {
        tot.total_decoded += p.total_decoded;
        tot.decode_errors += p.decode_errors;
        for (cls, (cnt, samples)) in p.counts {
            let entry = tot.counts.entry(cls).or_insert_with(|| (0, Vec::new()));
            entry.0 += cnt;
            merge_samples(&mut entry.1, samples, sample_cap);
        }
        for slot in 0..HIER_SUB_SLOTS {
            tot.hier_counts[slot] += p.hier_counts[slot];
            merge_samples(
                &mut tot.hier_samples[slot],
                p.hier_samples[slot].iter().cloned(),
                sample_cap,
            );
        }
        for slot in 0..7 {
            tot.l0_counts[slot] += p.l0_counts[slot];
            merge_samples(
                &mut tot.l0_samples[slot],
                p.l0_samples[slot].iter().cloned(),
                sample_cap,
            );
        }
        for slot in 0..L1H1_D0_REGIME_SLOTS {
            tot.l1h1_d0_counts[slot] += p.l1h1_d0_counts[slot];
            merge_samples(
                &mut tot.l1h1_d0_samples[slot],
                p.l1h1_d0_samples[slot].iter().cloned(),
                sample_cap,
            );
        }
        if with_quotient {
            tot.d0_total += p.d0_total;
            merge_quotient_map(&mut tot.d0_classes, p.d0_classes);
            tot.gf_total += p.gf_total;
            merge_quotient_map(&mut tot.gf_classes, p.gf_classes);
        }
    }
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let pids_per_sec = if elapsed_ms > 0.0 {
        (tot.total_decoded as f64) / (elapsed_ms / 1000.0)
    } else {
        0.0
    };

    let denom = tot.total_decoded.max(1) as f64;
    let mut classes: Vec<CensusClassStats> = tot
        .counts
        .into_iter()
        .map(|(class, (cnt, samples))| CensusClassStats {
            class,
            label: class.label(),
            count: cnt,
            percentage: if tot.total_decoded == 0 {
                0.0
            } else {
                (cnt as f64) * 100.0 / denom
            },
            samples,
        })
        .collect();
    classes.sort_by(|a, b| b.count.cmp(&a.count).then_with(|| a.class.cmp(&b.class)));

    let hier_total: u64 = tot.hier_counts.iter().sum();
    let hierarchy_breakdown = if hier_total == 0 {
        Vec::new()
    } else {
        let mut list: Vec<HierarchyBreakdownStats> = HIER_SUB_VARIANTS
            .into_iter()
            .enumerate()
            .filter(|(idx, _)| tot.hier_counts[*idx] > 0)
            .map(|(idx, (class, label))| {
                let cnt = tot.hier_counts[idx];
                HierarchyBreakdownStats {
                    class,
                    label: label.to_string(),
                    count: cnt,
                    percentage: (cnt as f64) * 100.0 / (hier_total as f64),
                    total_percentage: (cnt as f64) * 100.0 / denom,
                    samples: std::mem::take(&mut tot.hier_samples[idx]),
                }
            })
            .collect();
        list.sort_by(|a, b| {
            b.count
                .cmp(&a.count)
                .then_with(|| hierarchy_label_rank(&a.label).cmp(&hierarchy_label_rank(&b.label)))
        });
        list
    };

    let l0_total: u64 = tot.l0_counts.iter().sum();
    let l0_frontier = if l0_total == 0 {
        Vec::new()
    } else {
        let mut list: Vec<L0FrontierStats> = L0_FRONTIER_LABELS
            .into_iter()
            .enumerate()
            .filter(|(idx, _)| tot.l0_counts[*idx] > 0)
            .map(|(idx, label)| {
                let cnt = tot.l0_counts[idx];
                L0FrontierStats {
                    label: label.to_string(),
                    count: cnt,
                    percentage: (cnt as f64) * 100.0 / (l0_total as f64),
                    total_percentage: (cnt as f64) * 100.0 / denom,
                    samples: std::mem::take(&mut tot.l0_samples[idx]),
                }
            })
            .collect();
        list.sort_by(|a, b| b.count.cmp(&a.count).then_with(|| a.label.cmp(&b.label)));
        list
    };

    let l1h1_d0_total: u64 = tot.l1h1_d0_counts.iter().sum();
    let l1h1_d0_breakdown = if l1h1_d0_total == 0 {
        Vec::new()
    } else {
        let mut list: Vec<L1H1D0RegimeStats> = L1H1_D0_REGIME_LABELS
            .into_iter()
            .enumerate()
            .filter(|(idx, _)| tot.l1h1_d0_counts[*idx] > 0)
            .map(|(idx, regime)| {
                let cnt = tot.l1h1_d0_counts[idx];
                L1H1D0RegimeStats {
                    regime: regime.to_string(),
                    count: cnt,
                    percentage: (cnt as f64) * 100.0 / (l1h1_d0_total as f64),
                    total_percentage: (cnt as f64) * 100.0 / denom,
                    samples: std::mem::take(&mut tot.l1h1_d0_samples[idx]),
                }
            })
            .collect();
        list.sort_by(|a, b| b.count.cmp(&a.count).then_with(|| a.regime.cmp(&b.regime)));
        list
    };

    let quotient = with_quotient.then(|| {
        let (d0_unique_matrices, d0_top_classes) = build_top_classes(tot.d0_classes);
        let (guard_flow_unique_classes, guard_flow_top_classes) = build_top_classes(tot.gf_classes);
        QuotientSummary {
            d0_total: tot.d0_total,
            d0_unique_matrices,
            d0_top_classes,
            guard_flow_total: tot.gf_total,
            guard_flow_unique_classes,
            guard_flow_top_classes,
        }
    });

    CensusReport {
        start: start.clone(),
        count,
        total_decoded: tot.total_decoded,
        decode_errors: tot.decode_errors,
        elapsed_ms,
        pids_per_sec,
        classes,
        hierarchy_breakdown,
        l0_frontier,
        l1h1_d0_breakdown,
        quotient,
    }
}

#[cfg(test)]
mod tests {
    use super::census_classify::is_bounded_macro_l0;
    use super::*;
    use blind_ir::{region_from_flat_ops, CompactOp};

    #[test]
    fn classify_covers_core_engine_classes() {
        let noop = region_from_flat_ops(Vec::new(), 0);
        assert_eq!(classify_region_engine(&noop), EngineClass::TrivialNoOp);

        let ir_d0 = lower_tree(&decode(&Nat::from_u64(7), &Limits::d0(), None).unwrap()).unwrap();
        assert_eq!(classify_region_engine(&ir_d0), EngineClass::PureD0Unguarded);

        let gf = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[1], &[2])], 3);
        assert_eq!(classify_region_engine(&gf), EngineClass::GuardFlowD0);

        let nr = region_from_flat_ops(vec![CompactOp::from_slices(&[0, 1], &[], &[2])], 3);
        assert_eq!(classify_region_engine(&nr), EngineClass::NonrenewableL0);

        let ir_1771 =
            lower_tree(&decode(&Nat::from_u64(1771), &Limits::l0(), None).unwrap()).unwrap();
        assert_eq!(
            classify_region_engine(&ir_1771),
            EngineClass::ResourceLoopDeltaClosed
        );

        let auto_d0 = region_from_flat_ops(
            vec![
                CompactOp::from_slices(&[0, 1], &[], &[2]),
                CompactOp::from_slices(&[1], &[], &[3]),
                CompactOp::from_slices(&[3], &[], &[1]),
            ],
            4,
        );
        assert_eq!(
            classify_region_engine(&auto_d0),
            EngineClass::ResourceLoopAutonomousD0
        );

        let ir_call =
            lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
        assert_eq!(
            classify_region_engine(&ir_call),
            EngineClass::Hierarchical(1)
        );
    }

    #[test]
    fn run_census_sums_cleanly() {
        let report = run_census(&Nat::from_u64(1), 200, &Limits::l0(), 3);
        assert_eq!(report.total_decoded, 200);
        assert_eq!(report.decode_errors, 0);
        assert!(report.hierarchy_breakdown.is_empty());
        let sum: u64 = report.classes.iter().map(|c| c.count).sum();
        assert_eq!(sum, 200);
        for c in &report.classes {
            assert!(c.samples.len() <= 3);
            assert!(!c.samples.is_empty());
        }

        let canon = run_census(&Nat::from_u64(1), 1000, &Limits::default(), 3);
        let hier_class_sum: u64 = canon
            .classes
            .iter()
            .filter(|c| matches!(c.class, EngineClass::Hierarchical(_)))
            .map(|c| c.count)
            .sum();
        assert!(hier_class_sum > 0);
        let hier_sub_sum: u64 = canon.hierarchy_breakdown.iter().map(|h| h.count).sum();
        assert_eq!(hier_sub_sum, hier_class_sum);
        assert!(canon
            .hierarchy_breakdown
            .iter()
            .any(|h| h.label == "BoundedMacroL0" && h.count > 0));
        assert!(canon.quotient.is_none());
        for pid in [526u64, 528, 570] {
            let nodes = decode(&Nat::from_u64(pid), &Limits::default(), None).unwrap();
            let ir = lower_tree(&nodes).unwrap();
            assert_eq!(
                classify_hierarchy_kind(&ir),
                HierarchyClass::GeneralHierarchical
            );
            assert!(is_bounded_macro_l0(&ir));
        }
    }

    #[test]
    fn parallel_census_matches_single_thread_and_computes_quotients() {
        let single =
            run_census_with_options(&Nat::from_u64(1), 500, &Limits::l0(), 4, Some(1), true);
        let parallel =
            run_census_with_options(&Nat::from_u64(1), 500, &Limits::l0(), 4, Some(4), true);
        assert_eq!(single.total_decoded, parallel.total_decoded);
        assert_eq!(single.decode_errors, parallel.decode_errors);
        assert_eq!(single.classes.len(), parallel.classes.len());
        for (a, b) in single.classes.iter().zip(parallel.classes.iter()) {
            assert_eq!(a.class, b.class);
            assert_eq!(a.count, b.count);
            assert_eq!(a.samples, b.samples);
        }
        assert_eq!(single.quotient, parallel.quotient);

        let q = parallel.quotient.expect("quotient should be present");
        let d0_cnt = parallel
            .classes
            .iter()
            .find(|c| c.class == EngineClass::PureD0Unguarded)
            .map_or(0, |c| c.count);
        let gf_cnt = parallel
            .classes
            .iter()
            .find(|c| c.class == EngineClass::GuardFlowD0)
            .map_or(0, |c| c.count);
        assert_eq!(q.d0_total, d0_cnt);
        assert_eq!(q.guard_flow_total, gf_cnt);
        assert!(q.d0_unique_matrices > 0 && q.d0_unique_matrices <= q.d0_total);
        assert!(q.d0_top_classes.len() <= 10);
        for w in q.d0_top_classes.windows(2) {
            assert!(w[0].count >= w[1].count);
            if w[0].count == w[1].count {
                let p0 = Nat::from_decimal_str(&w[0].min_pid).unwrap();
                let p1 = Nat::from_decimal_str(&w[1].min_pid).unwrap();
                assert!(p0 <= p1);
            }
        }
    }

    #[test]
    fn guard_flow_quotient_collapses_equiv_and_falls_back_above_8_rel_vars() {
        // Two syntactically different GuardFlow programs with identical face-matrix mapping:
        // Program A: (0|1->2)
        // Program B: (0|1->2), (0|1->2) (second op never fires after first moves 0->2? Wait:
        // if x0 is emptied on first op, second op also reads x0=0, so same matrix!)
        let ir_a = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[1], &[2])], 3);
        let ir_b = region_from_flat_ops(
            vec![
                CompactOp::from_slices(&[0], &[1], &[2]),
                CompactOp::from_slices(&[0], &[1], &[2]),
            ],
            3,
        );
        assert_ne!(ir_a.ir_hash, ir_b.ir_hash);
        assert_eq!(
            guard_flow_quotient_hash(&ir_a),
            guard_flow_quotient_hash(&ir_b)
        );

        // 9 guard-relevant variables -> fallback to IrHash
        let ops_9: Vec<CompactOp> = (0u32..9)
            .map(|i| CompactOp::from_slices(&[i], &[i], &[(i + 1) % 9]))
            .collect();
        let ir_9 = region_from_flat_ops(ops_9, 9);
        assert_eq!(guard_flow_quotient_hash(&ir_9), ir_9.ir_hash.0);
    }
}
