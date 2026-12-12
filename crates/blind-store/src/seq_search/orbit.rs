//! Prefix queries share one state per cluster. The live bits identify the
//! requests whose prefixes still agree with that state. No prefix tree or
//! materialized history is needed, even for long, repeated prefixes.

use super::{
    pad_input, ClusterMatch, DyadicWeight, NextPrediction, OrbitSearchResult, QuotientCluster,
    SequenceAtlas,
};
use blind_bigint::Nat;
use blind_core::Pool;
use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::cmp::Reverse;

const BATCH_SIZE: usize = u32::BITS as usize;
const MAX_TOP: usize = 32;

fn rank(
    weight: DyadicWeight,
    count: u64,
    pid: &Nat,
) -> (Reverse<DyadicWeight>, Reverse<u64>, &Nat) {
    (Reverse(weight), Reverse(count), pid)
}

#[derive(Default)]
struct OrbitSummary {
    count: usize,
    pids: u64,
    weight: DyadicWeight,
    buckets: FxHashMap<Nat, (u64, u64, DyadicWeight, Nat)>,
    matches: Vec<ClusterMatch>,
}

impl OrbitSummary {
    fn count_match(&mut self, c: &QuotientCluster) {
        self.count += 1;
        self.pids += c.pid_count;
        self.weight = self.weight.add(&c.weight);
    }

    fn predict(&mut self, c: &QuotientCluster, value: &Nat) {
        self.buckets
            .entry(value.clone())
            .and_modify(|e| {
                e.0 += 1;
                e.1 += c.pid_count;
                e.2 = e.2.add(&c.weight);
                if c.min_pid < e.3 {
                    e.3 = c.min_pid.clone();
                }
            })
            .or_insert_with(|| (1, c.pid_count, c.weight, c.min_pid.clone()));
    }

    fn hit(c: &QuotientCluster, value: Nat) -> ClusterMatch {
        ClusterMatch {
            quotient_hash: c.quotient_hash,
            min_pid: c.min_pid.clone(),
            pid_count: c.pid_count,
            weight: c.weight,
            posterior_decimal: String::new(),
            width: c.width,
            engine_class: c.engine_class,
            predicted_next: Some(vec![value]),
        }
    }

    fn offer(&mut self, c: &QuotientCluster, value: &Nat, cap: usize) {
        self.count_match(c);
        self.predict(c, value);

        // A bounded sorted vector doubles as the output. Equal keys follow
        // earlier arrivals, exactly like the stable sort in query_orbit.
        let key = rank(c.weight, c.pid_count, &c.min_pid);
        let before = |m: &ClusterMatch| rank(m.weight, m.pid_count, &m.min_pid) <= key;
        if self.matches.len() == cap {
            if before(&self.matches[cap - 1]) {
                return;
            }
            self.matches.pop();
        } else if self.matches.len() == self.matches.capacity() {
            // Avoid rounding a small user cap up to the next power of two.
            let len = self.matches.len();
            self.matches.reserve_exact((cap - len).min(len.max(1)));
        }
        let i = self.matches.partition_point(before);
        self.matches.insert(i, Self::hit(c, value.clone()));
    }

    fn into_unformatted(self, total_indexed_pids: u64, total_clusters: usize) -> OrbitSearchResult {
        let mut next_predictions: Vec<_> = self
            .buckets
            .into_iter()
            .map(
                |(value, (cluster_count, pid_count, weight, example_min_pid))| NextPrediction {
                    value,
                    cluster_count,
                    pid_count,
                    posterior_decimal: String::new(),
                    weight,
                    example_min_pid,
                },
            )
            .collect();
        next_predictions.sort_by(|a, b| {
            b.weight
                .cmp(&a.weight)
                .then_with(|| b.pid_count.cmp(&a.pid_count))
                .then_with(|| a.value.cmp(&b.value))
        });
        OrbitSearchResult {
            total_indexed_pids,
            total_clusters,
            matching_clusters: self.count,
            matching_pids: self.pids,
            matching_weight: self.weight,
            matches: self.matches,
            next_predictions,
        }
    }
}

impl OrbitSearchResult {
    fn with_posteriors(mut self) -> Self {
        for m in &mut self.matches {
            m.posterior_decimal = m.weight.share_decimal_string(&self.matching_weight, 6);
        }
        for p in &mut self.next_predictions {
            p.posterior_decimal = p.weight.share_decimal_string(&self.matching_weight, 6);
        }
        self
    }
}

/// Streaming counterpart of [`SequenceAtlas::query_orbit_batch`] for callers
/// that already own an index. Feed each cluster in index order with its pool.
/// Only the best matches and complete prediction buckets survive each push.
pub struct OrbitBatch<'a> {
    seed: Cow<'a, [Nat]>,
    var_index: usize,
    prefixes: Cow<'a, [Vec<Nat>]>,
    cap: usize,
    total_pids: u64,
    clusters: usize,
    results: [OrbitSummary; BATCH_SIZE],
}

impl<'a> OrbitBatch<'a> {
    /// Supports 2..=32 prefixes and 1..=32 retained matches per prefix.
    #[must_use]
    pub fn new(
        seed: &'a [Nat],
        var_index: usize,
        prefixes: &'a [Vec<Nat>],
        max_results: usize,
    ) -> Option<Self> {
        Self::from_inputs(
            Cow::Borrowed(seed),
            var_index,
            Cow::Borrowed(prefixes),
            max_results,
        )
    }

    pub(crate) fn from_inputs(
        seed: Cow<'a, [Nat]>,
        var_index: usize,
        prefixes: Cow<'a, [Vec<Nat>]>,
        max_results: usize,
    ) -> Option<Self> {
        if !(2..=BATCH_SIZE).contains(&prefixes.len()) || !(1..=MAX_TOP).contains(&max_results) {
            return None;
        }
        Some(Self {
            seed,
            var_index,
            prefixes,
            cap: max_results,
            total_pids: 0,
            clusters: 0,
            results: std::array::from_fn(|_| OrbitSummary::default()),
        })
    }

    /// Returns false if the input cannot be represented exactly. In that case
    /// discard this batch and retry using individual queries. Evaluation errors
    /// simply exclude the cluster from prefixes requiring the failed step.
    #[must_use]
    pub fn push(&mut self, pool: &mut Pool, c: &QuotientCluster) -> bool {
        // With a common denominator of 2^64, each numerator is bounded
        // by pid_count * 2^64. Their sum fits in u128 in any order, so
        // accumulating buckets before ranking agrees with query_orbit.
        let Some(pids) = self.total_pids.checked_add(c.pid_count) else {
            return false;
        };
        let shift = c.weight.weight_exp_shift;
        if c.width != c.ir.width
            || shift > 64
            || c.weight.weight_mantissa > (u128::from(c.pid_count) << shift)
        {
            return false;
        }
        self.total_pids = pids;
        self.clusters += 1;
        if c.width <= self.var_index {
            return true;
        }
        let Some(mut state) = pad_input(&self.seed, c.width) else {
            return true;
        };
        let mut live = u32::MAX >> (BATCH_SIZE - self.prefixes.len());
        let mut depth = 0;
        while live != 0 {
            let Ok(step) = pool.evaluate(&c.ir, &state, &Nat::ONE, None) else {
                break;
            };
            state = step.values;
            let x = &state[self.var_index];
            let mut pending = live;
            while pending != 0 {
                let i = pending.trailing_zeros() as usize;
                pending &= pending - 1;
                match self.prefixes[i].get(depth) {
                    Some(expected) if expected == x => continue,
                    None => self.results[i].offer(c, x, self.cap),
                    Some(_) => {}
                }
                live &= !(1 << i);
            }
            depth += 1;
        }
        true
    }

    /// Bindings format the exact weights themselves.
    pub(crate) fn into_unformatted(self) -> impl Iterator<Item = OrbitSearchResult> {
        self.results
            .into_iter()
            .take(self.prefixes.len())
            .map(move |r| r.into_unformatted(self.total_pids, self.clusters))
    }

    /// Emit one result per input prefix, preserving duplicate requests.
    #[must_use]
    pub fn finish(self) -> Vec<OrbitSearchResult> {
        self.into_unformatted()
            .map(OrbitSearchResult::with_posteriors)
            .collect()
    }
}

impl SequenceAtlas {
    /// Search multiple prefixes on one seed and coordinate, preserving input
    /// order, counts, posterior probabilities and ties from [Self::query_orbit].
    /// Unbounded rankings and wide dyadic weights use the individual path.
    pub fn query_orbit_batch(
        &self,
        pool: &mut Pool,
        seed: &[Nat],
        var_index: usize,
        prefixes: &[Vec<Nat>],
        max_results: usize,
    ) -> Vec<OrbitSearchResult> {
        let grouped = prefixes.len() >= 2
            && (1..=MAX_TOP).contains(&max_results)
            && max_results < self.clusters.len()
            && self
                .clusters
                .iter()
                .all(|c| c.weight.weight_exp_shift <= 64);
        let mut out = Vec::with_capacity(prefixes.len());
        for qs in prefixes.chunks(BATCH_SIZE) {
            let batch = grouped
                .then(|| OrbitBatch::new(seed, var_index, qs, max_results))
                .flatten();
            if let Some(mut batch) = batch {
                if self.clusters.iter().all(|c| batch.push(pool, c)) {
                    out.extend(
                        batch
                            .into_unformatted()
                            .map(OrbitSearchResult::with_posteriors),
                    );
                    continue;
                }
            }
            out.extend(
                qs.iter()
                    .map(|q| self.query_orbit(pool, seed, var_index, q, max_results)),
            );
        }
        out
    }

    /// Search clusters whose orbit on `var_index` starting from `seed` matches `prefix` at steps
    /// `1, 2, ..., prefix.len()`, and rank divergence predictions for step `prefix.len() + 1`.
    pub fn query_orbit(
        &self,
        pool: &mut Pool,
        seed: &[Nat],
        var_index: usize,
        prefix: &[Nat],
        max_results: usize,
    ) -> OrbitSearchResult {
        let mut matched = Vec::new();
        let mut summary = OrbitSummary::default();

        'cluster: for c in &self.clusters {
            if c.width <= var_index {
                continue;
            }
            let Some(mut state) = pad_input(seed, c.width) else {
                continue;
            };
            for expected in prefix {
                match pool.evaluate(&c.ir, &state, &Nat::ONE, None) {
                    Ok(res) if &res.values[var_index] == expected => state = res.values,
                    _ => continue 'cluster,
                }
            }
            let Ok(next) = pool.evaluate(&c.ir, &state, &Nat::ONE, None) else {
                continue;
            };
            summary.count_match(c);
            matched.push((c, next.values[var_index].clone()));
        }

        matched.sort_by(|(a, _), (b, _)| {
            rank(a.weight, a.pid_count, &a.min_pid).cmp(&rank(b.weight, b.pid_count, &b.min_pid))
        });
        // Keep rank order for bucket sums when the fixed-width dyadic
        // representation cannot guarantee associativity.
        for (c, value) in &matched {
            summary.predict(c, value);
        }
        let cap = if max_results == 0 {
            matched.len()
        } else {
            max_results
        };
        summary.matches = matched
            .into_iter()
            .take(cap)
            .map(|(c, value)| OrbitSummary::hit(c, value))
            .collect();
        summary
            .into_unformatted(self.total_pids, self.clusters.len())
            .with_posteriors()
    }
}
