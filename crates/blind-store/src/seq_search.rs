//! Deterministic quotient sequence search and exact zero-float algorithmic probability atlas.
//!
//! Indexes PID ranges through `Pool`, collapses mathematically equivalent syntactic clones into
//! `QuotientCluster`s, tracks exact dyadic Solomonoff prior weights `sum 2^{-bit_len(p)}` using
//! pure integer arithmetic (zero floats), and answers both orbit-prefix and I/O queries with
//! ranked divergence predictions.

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::census::{classify_region_engine, EngineClass};
use blind_core::d0::{behavioral_hash_d0, compile_leaf_matrix, NatMatrix};
use blind_core::Pool;
use blind_ir::{prune_dead_at_cut, region_from_flat_ops, CompactOp, Hasher128, RegionIr};
use rustc_hash::FxHashMap;
use std::cmp::Ordering;
use std::sync::Arc;

/// Exact zero-float dyadic rational `weight_mantissa / 2^{weight_exp_shift}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DyadicWeight {
    pub weight_mantissa: u128,
    pub weight_exp_shift: u32,
}

impl DyadicWeight {
    pub const ZERO: Self = Self {
        weight_mantissa: 0,
        weight_exp_shift: 0,
    };

    /// Exact prior weight `2^{-bit_len(pid)}` for a positive PID (`bit_len >= 1`).
    #[must_use]
    pub fn from_pid(pid: &Nat) -> Self {
        let bits = pid.bit_len().max(1);
        let shift = u32::try_from(bits).unwrap_or(u32::MAX);
        Self {
            weight_mantissa: 1,
            weight_exp_shift: shift,
        }
    }

    #[must_use]
    pub fn from_parts(mantissa: u128, exp_shift: u32) -> Self {
        let mut w = Self {
            weight_mantissa: mantissa,
            weight_exp_shift: exp_shift,
        };
        w.normalize();
        w
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.weight_mantissa == 0
    }

    fn normalize(&mut self) {
        if self.weight_mantissa == 0 {
            self.weight_exp_shift = 0;
            return;
        }
        let tz = self
            .weight_mantissa
            .trailing_zeros()
            .min(self.weight_exp_shift);
        self.weight_mantissa >>= tz;
        self.weight_exp_shift -= tz;
    }

    /// Add exactly when representable in the fixed 128-bit store format.
    /// For wider sums retain the most significant bits, saturating at u128::MAX.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return *rhs;
        }
        if rhs.is_zero() {
            return *self;
        }
        let (coarse, fine) = if self.weight_exp_shift <= rhs.weight_exp_shift {
            (self, rhs)
        } else {
            (rhs, self)
        };
        // checked_shl checks only the shift count, not whether high bits are lost.
        let gap = fine.weight_exp_shift - coarse.weight_exp_shift;
        let shift = gap.min(coarse.weight_mantissa.leading_zeros());
        let exp = coarse.weight_exp_shift + shift;
        let a = coarse.weight_mantissa << shift;
        let b = fine.weight_mantissa.checked_shr(gap - shift).unwrap_or(0);
        let (sum, carry) = a.overflowing_add(b);
        if !carry {
            Self::from_parts(sum, exp)
        } else if exp > 0 {
            Self::from_parts((1 << 127) | (sum >> 1), exp - 1)
        } else {
            Self::from_parts(u128::MAX, 0)
        }
    }

    /// Format as an exact reduced fraction `"num/den"` (or `"0"` / integer when `exp_shift == 0`).
    #[must_use]
    pub fn to_ratio_string(&self) -> String {
        if self.weight_mantissa == 0 {
            return "0".to_string();
        }
        if self.weight_exp_shift == 0 {
            return self.weight_mantissa.to_string();
        }
        let den = pow2_nat(self.weight_exp_shift);
        format!("{}/{}", self.weight_mantissa, den.to_decimal_string())
    }

    /// Exact integer-scaled decimal formatting to `decimals` fractional digits (zero floats).
    #[must_use]
    pub fn to_decimal_string(&self, decimals: u32) -> String {
        if self.weight_mantissa == 0 {
            return format_scaled_nat(&Nat::ZERO, decimals);
        }
        let num = Nat::from_u128(self.weight_mantissa).mul_ref(&pow10_nat(decimals));
        let den = pow2_nat(self.weight_exp_shift);
        let (q, _) = num.div_rem(&den);
        format_scaled_nat(&q, decimals)
    }

    /// Exact conditional posterior probability `self / total` formatted to `decimals` digits.
    #[must_use]
    pub fn share_decimal_string(&self, total: &Self, decimals: u32) -> String {
        if self.weight_mantissa == 0 || total.weight_mantissa == 0 {
            return format_scaled_nat(&Nat::ZERO, decimals);
        }
        let mut num = Nat::from_u128(self.weight_mantissa).mul_ref(&pow10_nat(decimals));
        let mut den = Nat::from_u128(total.weight_mantissa);
        if total.weight_exp_shift >= self.weight_exp_shift {
            num = num.mul_ref(&pow2_nat(total.weight_exp_shift - self.weight_exp_shift));
        } else {
            den = den.mul_ref(&pow2_nat(self.weight_exp_shift - total.weight_exp_shift));
        }
        let (q, _) = num.div_rem(&den);
        format_scaled_nat(&q, decimals)
    }
}

impl Ord for DyadicWeight {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.weight_mantissa == 0, other.weight_mantissa == 0) {
            (true, true) => return Ordering::Equal,
            (true, false) => return Ordering::Less,
            (false, true) => return Ordering::Greater,
            (false, false) => {}
        }
        let la = self.weight_mantissa.leading_zeros();
        let lb = other.weight_mantissa.leading_zeros();
        // self = (m_a << la) * 2^{-(exp_a + la)}, both aligned mantissas in [2^127, 2^128).
        let eff_a = i64::from(self.weight_exp_shift) + i64::from(la);
        let eff_b = i64::from(other.weight_exp_shift) + i64::from(lb);
        // Smaller negative exponent (eff_a < eff_b) means strictly larger value!
        match eff_b.cmp(&eff_a) {
            Ordering::Equal => (self.weight_mantissa << la).cmp(&(other.weight_mantissa << lb)),
            ord => ord,
        }
    }
}

impl PartialOrd for DyadicWeight {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn pow2_nat(exp: u32) -> Nat {
    if exp < 128 {
        return Nat::from_u128(1u128 << exp);
    }
    let bytes_len = (exp as usize / 8) + 1;
    let mut bytes = vec![0u8; bytes_len];
    bytes[exp as usize / 8] = 1u8 << (exp % 8);
    Nat::from_le_bytes(&bytes)
}

fn pow10_nat(exp: u32) -> Nat {
    let mut acc = Nat::ONE;
    let mut base = Nat::from_u64(10);
    let mut e = exp;
    while e > 0 {
        if (e & 1) == 1 {
            acc = acc.mul_ref(&base);
        }
        e >>= 1;
        if e > 0 {
            base = base.mul_ref(&base);
        }
    }
    acc
}

fn format_scaled_nat(scaled: &Nat, decimals: u32) -> String {
    let s = scaled.to_decimal_string();
    let d = decimals as usize;
    if d == 0 {
        return s;
    }
    if s.len() <= d {
        format!("0.{}{}", "0".repeat(d - s.len()), s)
    } else {
        let split = s.len() - d;
        format!("{}.{}", &s[..split], &s[split..])
    }
}

/// Format a 16-byte hash as lowercase hex.
#[must_use]
pub fn hash16_hex(bytes: &[u8; 16]) -> String {
    let mut out = String::with_capacity(32);
    for b in bytes {
        use core::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Quotient equivalence class aggregating semantically identical syntactic PID clones.
#[derive(Debug, Clone)]
pub struct QuotientCluster {
    pub quotient_hash: [u8; 16],
    pub min_pid: Nat,
    pub pid_count: u64,
    pub weight: DyadicWeight,
    pub width: usize,
    pub engine_class: EngineClass,
    pub ir: Arc<RegionIr>,
}

/// Ranked cluster match returned by `query_orbit` or `query_io`.
#[derive(Debug, Clone)]
pub struct ClusterMatch {
    pub quotient_hash: [u8; 16],
    pub min_pid: Nat,
    pub pid_count: u64,
    pub weight: DyadicWeight,
    pub posterior_decimal: String,
    pub width: usize,
    pub engine_class: EngineClass,
    pub predicted_next: Option<Vec<Nat>>,
}

/// Aggregated divergence prediction across all matching clusters predicting the same next value.
#[derive(Debug, Clone)]
pub struct NextPrediction {
    pub value: Nat,
    pub cluster_count: u64,
    pub pid_count: u64,
    pub weight: DyadicWeight,
    pub posterior_decimal: String,
    pub example_min_pid: Nat,
}

/// Aggregated probe divergence prediction for `query_io`.
#[derive(Debug, Clone)]
pub struct IoPrediction {
    pub output: Vec<Nat>,
    pub cluster_count: u64,
    pub pid_count: u64,
    pub weight: DyadicWeight,
    pub posterior_decimal: String,
    pub example_min_pid: Nat,
}

/// Result of `SequenceAtlas::query_orbit`.
#[derive(Debug, Clone)]
pub struct OrbitSearchResult {
    pub total_indexed_pids: u64,
    pub total_clusters: usize,
    pub matching_clusters: usize,
    pub matching_pids: u64,
    pub matching_weight: DyadicWeight,
    pub matches: Vec<ClusterMatch>,
    pub next_predictions: Vec<NextPrediction>,
}

/// Result of `SequenceAtlas::query_io`.
#[derive(Debug, Clone)]
pub struct IoSearchResult {
    pub total_indexed_pids: u64,
    pub total_clusters: usize,
    pub matching_clusters: usize,
    pub matching_pids: u64,
    pub matching_weight: DyadicWeight,
    pub matches: Vec<ClusterMatch>,
    pub probe_predictions: Vec<IoPrediction>,
}

/// Quotienting mode for `SequenceAtlas`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum QuotientMode {
    /// Collapse exact syntactic / 1-step matrix & ROBDD clones (default, `v1.2.0` compatible).
    #[default]
    Syntactic,
    /// Collapse behavioral D0 bisimulation equivalents on the first `observable_ports` coordinates.
    Behavioral { observable_ports: usize },
}

/// Compute a 100% sound semantic quotient hash collapsing provably identical clones.
fn canonical_quotient_hash_with_mode(ir: &RegionIr, mode: QuotientMode) -> [u8; 16] {
    if let QuotientMode::Behavioral { observable_ports } = mode {
        if !ir.has_calls && !ir.has_deltas && observable_ports > 0 && observable_ports <= ir.width {
            if let Some(ops) = ir.flat_ops() {
                let obs: Vec<usize> = (0..observable_ports).collect();
                if let Some(bh) = behavioral_hash_d0(ops, ir.width, &obs) {
                    return bh.0;
                }
            }
        }
    }
    canonical_quotient_hash(ir)
}

/// Compute a 100% sound semantic quotient hash collapsing provably identical syntactic clones.
fn canonical_quotient_hash(ir: &RegionIr) -> [u8; 16] {
    let mut h = Hasher128::new();
    h.write_u64(ir.width as u64);
    if !ir.has_calls {
        if let Some(ops) = ir.flat_ops() {
            let pruned_buf;
            let eff: &[CompactOp] = if ir.has_deltas {
                pruned_buf = prune_dead_at_cut(ops, ir.width);
                &pruned_buf
            } else {
                ops
            };
            if !eff.iter().any(CompactOp::is_delta) {
                if !eff.iter().any(|op| op.nguard > 0) {
                    let mat = NatMatrix::from_d0_ops(eff, ir.width);
                    h.write_u8(1);
                    h.write_bytes(&mat.hash.0);
                    return h.finish().0;
                }
                if let Some(lm) = compile_leaf_matrix(eff, ir.width, 8) {
                    h.write_u8(2);
                    h.write_bytes(&lm.hash.0);
                    return h.finish().0;
                }
            }
            if eff.len() < ops.len() {
                let pruned_ir = region_from_flat_ops(eff.to_vec(), ir.width);
                h.write_u8(3);
                h.write_bytes(&pruned_ir.ir_hash.0);
                return h.finish().0;
            }
        }
    }
    h.write_u8(4);
    h.write_bytes(&ir.ir_hash.0);
    h.finish().0
}

fn pad_input(seed: &[Nat], width: usize) -> Option<Vec<Nat>> {
    if seed.len() > width {
        return None;
    }
    let mut out = Vec::with_capacity(width);
    out.extend_from_slice(seed);
    out.resize(width, Nat::ZERO);
    Some(out)
}

/// Deterministic quotient sequence search & algorithmic probability atlas.
#[derive(Debug, Clone)]
pub struct SequenceAtlas {
    limits: Limits,
    mode: QuotientMode,
    clusters: Vec<QuotientCluster>,
    by_hash: FxHashMap<[u8; 16], usize>,
    total_pids: u64,
    total_weight: DyadicWeight,
}

impl SequenceAtlas {
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self::new_with_mode(limits, QuotientMode::Syntactic)
    }

    #[must_use]
    pub fn new_with_mode(limits: Limits, mode: QuotientMode) -> Self {
        Self {
            limits,
            mode,
            clusters: Vec::new(),
            by_hash: FxHashMap::default(),
            total_pids: 0,
            total_weight: DyadicWeight::ZERO,
        }
    }

    #[must_use]
    pub const fn mode(&self) -> QuotientMode {
        self.mode
    }

    #[must_use]
    pub const fn limits(&self) -> Limits {
        self.limits
    }

    #[must_use]
    pub const fn total_pids(&self) -> u64 {
        self.total_pids
    }

    #[must_use]
    pub fn cluster_count(&self) -> usize {
        self.clusters.len()
    }

    #[must_use]
    pub const fn total_weight(&self) -> DyadicWeight {
        self.total_weight
    }

    #[must_use]
    pub fn clusters(&self) -> &[QuotientCluster] {
        &self.clusters
    }

    /// Index a single PID into the quotient atlas.
    pub fn index_pid(&mut self, pool: &mut Pool, pid: &Nat) -> Result<(), String> {
        let ir = pool
            .analyze(pid, &self.limits, None)
            .map_err(|e| e.to_string())?;
        let qhash = canonical_quotient_hash_with_mode(&ir, self.mode);
        let w = DyadicWeight::from_pid(pid);
        self.total_pids += 1;
        self.total_weight = self.total_weight.add(&w);
        if let Some(&idx) = self.by_hash.get(&qhash) {
            let c = &mut self.clusters[idx];
            c.pid_count += 1;
            c.weight = c.weight.add(&w);
            if pid < &c.min_pid {
                c.min_pid = pid.clone();
                c.ir = ir;
            }
        } else {
            let idx = self.clusters.len();
            let engine_class = classify_region_engine(&ir);
            let width = ir.width;
            self.by_hash.insert(qhash, idx);
            self.clusters.push(QuotientCluster {
                quotient_hash: qhash,
                min_pid: pid.clone(),
                pid_count: 1,
                weight: w,
                width,
                engine_class,
                ir,
            });
        }
        Ok(())
    }

    /// Index a contiguous range `[start, start + count)` of PIDs through `pool`.
    pub fn index_range(&mut self, pool: &mut Pool, start: &Nat, count: u64) -> u64 {
        let mut cur = start.clone();
        let mut ok = 0u64;
        for _ in 0..count {
            if self.index_pid(pool, &cur).is_ok() {
                ok += 1;
            }
            cur = cur.add_u64(1);
        }
        ok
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
        let mut matched: Vec<(&QuotientCluster, Nat)> = Vec::new();
        let mut total_w = DyadicWeight::ZERO;
        let mut total_p = 0u64;
        let one = Nat::ONE;

        for c in &self.clusters {
            if c.width <= var_index {
                continue;
            }
            let Some(mut state) = pad_input(seed, c.width) else {
                continue;
            };
            let mut ok = true;
            for expected in prefix {
                match pool.evaluate(&c.ir, &state, &one, None) {
                    Ok(res) if &res.values[var_index] == expected => {
                        state = res.values;
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let Ok(next_res) = pool.evaluate(&c.ir, &state, &one, None) else {
                continue;
            };
            let next_val = next_res.values[var_index].clone();
            total_w = total_w.add(&c.weight);
            total_p += c.pid_count;
            matched.push((c, next_val));
        }

        matched.sort_by(|(a, _), (b, _)| {
            b.weight
                .cmp(&a.weight)
                .then_with(|| b.pid_count.cmp(&a.pid_count))
                .then_with(|| a.min_pid.cmp(&b.min_pid))
        });

        let mut pred_map: FxHashMap<Nat, (u64, u64, DyadicWeight, Nat)> = FxHashMap::default();
        for (c, next_val) in &matched {
            pred_map
                .entry(next_val.clone())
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
        let mut next_predictions: Vec<NextPrediction> = pred_map
            .into_iter()
            .map(
                |(value, (cluster_count, pid_count, weight, example_min_pid))| NextPrediction {
                    value,
                    cluster_count,
                    pid_count,
                    posterior_decimal: weight.share_decimal_string(&total_w, 6),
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

        let matching_clusters = matched.len();
        let cap = if max_results == 0 {
            matching_clusters
        } else {
            max_results.min(matching_clusters)
        };
        let matches = matched
            .into_iter()
            .take(cap)
            .map(|(c, next_val)| ClusterMatch {
                quotient_hash: c.quotient_hash,
                min_pid: c.min_pid.clone(),
                pid_count: c.pid_count,
                posterior_decimal: c.weight.share_decimal_string(&total_w, 6),
                weight: c.weight,
                width: c.width,
                engine_class: c.engine_class,
                predicted_next: Some(vec![next_val]),
            })
            .collect();

        OrbitSearchResult {
            total_indexed_pids: self.total_pids,
            total_clusters: self.clusters.len(),
            matching_clusters,
            matching_pids: total_p,
            matching_weight: total_w,
            matches,
            next_predictions,
        }
    }

    /// Search clusters satisfying all `(input, expected_output)` pairs at step `steps`,
    /// with optional divergence ranking on `probe_input`.
    pub fn query_io(
        &self,
        pool: &mut Pool,
        pairs: &[(Vec<Nat>, Vec<Nat>)],
        steps: &Nat,
        probe_input: Option<&[Nat]>,
        max_results: usize,
    ) -> IoSearchResult {
        let mut matched: Vec<(&QuotientCluster, Option<Vec<Nat>>)> = Vec::new();
        let mut total_w = DyadicWeight::ZERO;
        let mut total_p = 0u64;
        let out_len = pairs
            .iter()
            .map(|(_, o)| o.len())
            .max()
            .unwrap_or_else(|| probe_input.map_or(0, <[Nat]>::len));

        for c in &self.clusters {
            let mut ok = true;
            for (inp, exp) in pairs {
                if c.width < exp.len() {
                    ok = false;
                    break;
                }
                let Some(state) = pad_input(inp, c.width) else {
                    ok = false;
                    break;
                };
                match pool.evaluate(&c.ir, &state, steps, None) {
                    Ok(res) if res.values[..exp.len()] == exp[..] => {}
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let probe_out = if let Some(probe) = probe_input {
                let Some(pstate) = pad_input(probe, c.width) else {
                    continue;
                };
                let Ok(pres) = pool.evaluate(&c.ir, &pstate, steps, None) else {
                    continue;
                };
                let slice_len = if out_len > 0 && out_len <= pres.values.len() {
                    out_len
                } else {
                    pres.values.len()
                };
                Some(pres.values[..slice_len].to_vec())
            } else {
                None
            };
            total_w = total_w.add(&c.weight);
            total_p += c.pid_count;
            matched.push((c, probe_out));
        }

        matched.sort_by(|(a, _), (b, _)| {
            b.weight
                .cmp(&a.weight)
                .then_with(|| b.pid_count.cmp(&a.pid_count))
                .then_with(|| a.min_pid.cmp(&b.min_pid))
        });

        let mut probe_map: FxHashMap<Vec<Nat>, (u64, u64, DyadicWeight, Nat)> =
            FxHashMap::default();
        for (c, opt_out) in &matched {
            if let Some(ref out) = opt_out {
                probe_map
                    .entry(out.clone())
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
        }
        let mut probe_predictions: Vec<IoPrediction> = probe_map
            .into_iter()
            .map(
                |(output, (cluster_count, pid_count, weight, example_min_pid))| IoPrediction {
                    output,
                    cluster_count,
                    pid_count,
                    posterior_decimal: weight.share_decimal_string(&total_w, 6),
                    weight,
                    example_min_pid,
                },
            )
            .collect();
        probe_predictions.sort_by(|a, b| {
            b.weight
                .cmp(&a.weight)
                .then_with(|| b.pid_count.cmp(&a.pid_count))
                .then_with(|| a.output.cmp(&b.output))
        });

        let matching_clusters = matched.len();
        let cap = if max_results == 0 {
            matching_clusters
        } else {
            max_results.min(matching_clusters)
        };
        let matches = matched
            .into_iter()
            .take(cap)
            .map(|(c, probe_out)| ClusterMatch {
                quotient_hash: c.quotient_hash,
                min_pid: c.min_pid.clone(),
                pid_count: c.pid_count,
                posterior_decimal: c.weight.share_decimal_string(&total_w, 6),
                weight: c.weight,
                width: c.width,
                engine_class: c.engine_class,
                predicted_next: probe_out,
            })
            .collect();

        IoSearchResult {
            total_indexed_pids: self.total_pids,
            total_clusters: self.clusters.len(),
            matching_clusters,
            matching_pids: total_p,
            matching_weight: total_w,
            matches,
            probe_predictions,
        }
    }
}
