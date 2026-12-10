//! Exact Zero-Float Signed `INT8 QDQ` Multi-Layer Neural Network Verifier & `QF_LIA` Exporter.
//!
//! Pure exact signed integer arithmetic (`i64`/`i128`, zero floating-point types):
//! - Signed `QdqLayer` with weights, biases, arithmetic right-shift (`floor((acc + offset) / 2^shift)`),
//!   optional ReLU, and saturation clamping (`[clamp_min, clamp_max]`, default `[-128, 127]`).
//! - Exact forward evaluator (`eval_qdq_network`).
//! - Sound exact verifier (`verify_qdq_int8`) combining exact integer Interval Bound Propagation
//!   (IBP), zero-float symbolic linear relaxation, feasibility-based bound tightening (FBBT), and
//!   branch-and-bound splitting on unstable ReLU/clamp pre-activations and input boxes.
//! - Pure `(set-logic QF_LIA)` SMT-LIB2 exporter (`export_qdq_smt2`) matching Rust bit-for-bit.

use core::cmp::Ordering;
use core::fmt::Write as _;
use serde::{Deserialize, Serialize};
use std::collections::BinaryHeap;

/// Default signed INT8 minimum clamp value (`-128`).
pub const INT8_CLAMP_MIN: i64 = -128;
/// Default signed INT8 maximum clamp value (`127`).
pub const INT8_CLAMP_MAX: i64 = 127;
/// Maximum denominator retained in exact integer symbolic bounds before constant fallback.
const MAX_SYM_DENOM: i128 = 1i128 << 30;

type BoxBounds = Vec<(i128, i128)>;
type QOverrides = Vec<(usize, usize, i128, i128)>;

/// Single signed integer QDQ neural network layer (pure integer arithmetic).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QdqLayer {
    pub weights: Vec<Vec<i64>>,
    pub bias: Vec<i64>,
    pub shift: u32,
    pub round_half_up: bool,
    pub apply_relu: bool,
    pub clamp_min: i64,
    pub clamp_max: i64,
}

impl QdqLayer {
    #[must_use]
    pub fn int8(
        weights: Vec<Vec<i64>>,
        bias: Vec<i64>,
        shift: u32,
        round_half_up: bool,
        apply_relu: bool,
    ) -> Self {
        Self::new(weights, bias, shift, round_half_up, apply_relu, INT8_CLAMP_MIN, INT8_CLAMP_MAX)
    }

    #[must_use]
    pub fn new(
        weights: Vec<Vec<i64>>,
        bias: Vec<i64>,
        shift: u32,
        round_half_up: bool,
        apply_relu: bool,
        clamp_min: i64,
        clamp_max: i64,
    ) -> Self {
        Self { weights, bias, shift, round_half_up, apply_relu, clamp_min, clamp_max }
    }

    #[inline]
    #[must_use]
    pub fn out_dim(&self) -> usize {
        self.weights.len()
    }

    #[inline]
    #[must_use]
    pub const fn round_offset(&self) -> i128 {
        if self.round_half_up && self.shift > 0 && self.shift < 126 {
            1i128 << (self.shift - 1)
        } else {
            0
        }
    }
}

/// Multi-layer quantized signed integer network with closed integer input box bounds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QdqNetwork {
    pub input_bounds: Vec<(i64, i64)>,
    pub layers: Vec<QdqLayer>,
}

impl QdqNetwork {
    #[inline]
    #[must_use]
    pub fn input_dim(&self) -> usize {
        self.input_bounds.len()
    }

    #[inline]
    #[must_use]
    pub fn output_dim(&self) -> usize {
        self.layers.last().map_or(self.input_bounds.len(), QdqLayer::out_dim)
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.input_bounds.is_empty() {
            return Err("QdqNetwork must have at least one input".into());
        }
        for (i, &(lo, hi)) in self.input_bounds.iter().enumerate() {
            if lo > hi {
                return Err(format!("input bound {i} inverted: {lo} > {hi}"));
            }
        }
        let mut prev_dim = self.input_bounds.len();
        for (l, layer) in self.layers.iter().enumerate() {
            if layer.weights.is_empty() || layer.weights.len() != layer.bias.len() {
                return Err(format!("layer {l} invalid weights/bias shape"));
            }
            if layer.shift >= 63 || layer.clamp_min > layer.clamp_max {
                return Err(format!("layer {l} invalid shift/clamp parameters"));
            }
            if layer.weights.iter().any(|r| r.len() != prev_dim) {
                return Err(format!("layer {l} input dim mismatch (expected {prev_dim})"));
            }
            prev_dim = layer.weights.len();
        }
        Ok(())
    }
}

/// Single linear inequality on network outputs: `sum_j coeffs[j] * y_j <= rhs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QdqLinearClause {
    pub coeffs: Vec<i64>,
    pub rhs: i64,
}

impl QdqLinearClause {
    #[must_use]
    pub fn eval_lhs(&self, output: &[i64]) -> i128 {
        self.coeffs
            .iter()
            .zip(output.iter())
            .fold(0i128, |acc, (&c, &y)| acc + (c as i128) * (y as i128))
    }

    #[must_use]
    pub fn is_satisfied(&self, output: &[i64]) -> bool {
        self.eval_lhs(output) <= self.rhs as i128
    }
}

/// Conjunction of linear inequalities specifying an unsafe output region (`.vnnlib` semantics).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QdqUnsafeProperty {
    pub clauses: Vec<QdqLinearClause>,
}

impl QdqUnsafeProperty {
    #[must_use]
    pub fn is_unsafe_output(&self, output: &[i64]) -> bool {
        self.clauses.iter().all(|c| c.is_satisfied(output))
    }
}

/// Result of exact zero-float signed `INT8 QDQ` verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum QdqVerdict {
    Safe {
        visited_regions: usize,
        proved_by_intervals: bool,
        smt2: Option<String>,
    },
    Counterexample {
        input: Vec<i64>,
        output: Vec<i64>,
    },
    Unknown {
        visited_regions: usize,
    },
}

/// Exact arithmetic right shift `floor((acc + round_offset) / 2^shift)` (matches SMT-LIB2 `div`).
#[inline]
#[must_use]
pub const fn shift_qdq(acc: i128, shift: u32, round_half_up: bool) -> i128 {
    if shift == 0 {
        acc
    } else {
        let offset = if round_half_up { 1i128 << (shift - 1) } else { 0 };
        (acc + offset) >> shift
    }
}

/// Exact zero-float forward evaluation of a [`QdqNetwork`] on signed integer `input`.
#[must_use]
pub fn eval_qdq_network(net: &QdqNetwork, input: &[i64]) -> Vec<i64> {
    let mut cur: Vec<i64> = input.to_vec();
    for layer in &net.layers {
        let mut next = Vec::with_capacity(layer.weights.len());
        for (o, row) in layer.weights.iter().enumerate() {
            let mut acc: i128 = layer.bias[o] as i128;
            for (&w, &x) in row.iter().zip(cur.iter()) {
                acc += (w as i128) * (x as i128);
            }
            let q = shift_qdq(acc, layer.shift, layer.round_half_up);
            let r = if layer.apply_relu { q.max(0) } else { q };
            next.push(r.clamp(layer.clamp_min as i128, layer.clamp_max as i128) as i64);
        }
        cur = next;
    }
    cur
}

#[inline]
const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
fn div_ceil_pos(num: i128, denom: i128) -> i128 {
    let q = num.div_euclid(denom);
    if num.rem_euclid(denom) == 0 { q } else { q + 1 }
}

/// Exact integer affine form `denom * z >= / <= sum_i coeffs[i] * x_i + constant` (`denom >= 1`).
#[derive(Clone, Debug)]
struct SymBound {
    denom: i128,
    coeffs: Vec<i128>,
    constant: i128,
}

impl SymBound {
    fn constant(val: i128, n_in: usize) -> Self {
        Self { denom: 1, coeffs: vec![0; n_in], constant: val }
    }

    fn input(idx: usize, n_in: usize) -> Self {
        let mut coeffs = vec![0; n_in];
        coeffs[idx] = 1;
        Self { denom: 1, coeffs, constant: 0 }
    }

    fn normalize(&mut self) {
        if self.denom <= 1 {
            return;
        }
        let mut g = gcd_u128(self.denom.unsigned_abs(), self.constant.unsigned_abs());
        for &c in &self.coeffs {
            if g == 1 {
                return;
            }
            g = gcd_u128(g, c.unsigned_abs());
        }
        if g > 1 {
            let gi = g as i128;
            self.denom /= gi;
            self.constant /= gi;
            for c in &mut self.coeffs {
                *c /= gi;
            }
        }
    }

    fn try_add_scaled(&mut self, weight: i128, other: &Self) -> bool {
        if weight == 0 {
            return true;
        }
        let g = gcd_u128(self.denom.unsigned_abs(), other.denom.unsigned_abs()) as i128;
        let (m1, m2) = (other.denom / g, self.denom / g);
        let Some(new_d) = self.denom.checked_mul(m1).filter(|&d| d <= MAX_SYM_DENOM) else {
            return false;
        };
        let Some(wm2) = weight.checked_mul(m2) else { return false; };
        let Some(new_const) = self
            .constant
            .checked_mul(m1)
            .and_then(|c1| other.constant.checked_mul(wm2).and_then(|c2| c1.checked_add(c2)))
        else {
            return false;
        };
        let mut new_coeffs = Vec::with_capacity(self.coeffs.len());
        for (&a, &b) in self.coeffs.iter().zip(other.coeffs.iter()) {
            let Some(s) = a
                .checked_mul(m1)
                .and_then(|t1| b.checked_mul(wm2).and_then(|t2| t1.checked_add(t2)))
            else {
                return false;
            };
            new_coeffs.push(s);
        }
        self.denom = new_d;
        self.constant = new_const;
        self.coeffs = new_coeffs;
        self.normalize();
        true
    }

    fn try_scale_affine(&self, num_scale: i128, extra_const: i128, extra_denom: i128) -> Option<Self> {
        let new_d = self.denom.checked_mul(extra_denom).filter(|&d| d <= MAX_SYM_DENOM)?;
        let ec = extra_const.checked_mul(self.denom)?;
        let new_const = self.constant.checked_mul(num_scale)?.checked_add(ec)?;
        let mut new_coeffs = Vec::with_capacity(self.coeffs.len());
        for &a in &self.coeffs {
            new_coeffs.push(a.checked_mul(num_scale)?);
        }
        let mut out = Self { denom: new_d, coeffs: new_coeffs, constant: new_const };
        out.normalize();
        Some(out)
    }

    fn eval_min_over_box(&self, box_bounds: &[(i128, i128)]) -> Option<i128> {
        let mut acc = self.constant;
        for (&a, &(lo, hi)) in self.coeffs.iter().zip(box_bounds.iter()) {
            if a != 0 {
                acc = acc.checked_add(a.checked_mul(if a > 0 { lo } else { hi })?)?;
            }
        }
        Some(div_ceil_pos(acc, self.denom))
    }

    fn eval_max_over_box(&self, box_bounds: &[(i128, i128)]) -> Option<i128> {
        let mut acc = self.constant;
        for (&a, &(lo, hi)) in self.coeffs.iter().zip(box_bounds.iter()) {
            if a != 0 {
                acc = acc.checked_add(a.checked_mul(if a > 0 { hi } else { lo })?)?;
            }
        }
        Some(acc.div_euclid(self.denom))
    }
}

#[derive(Clone)]
struct NeuronState {
    lo: i128,
    hi: i128,
    sym_lo: SymBound,
    sym_hi: SymBound,
}

#[derive(Clone, Debug)]
struct UnstableSplit {
    layer: usize,
    neuron: usize,
    threshold: i128,
    instability: i128,
    q_sym_lo: SymBound,
    q_sym_hi: SymBound,
}

struct EvalBoxResult {
    pruned: bool,
    min_margin: i128,
    guide_sym: Option<SymBound>,
    best_neuron_split: Option<UnstableSplit>,
}

fn pruned_result(margin: i128) -> EvalBoxResult {
    EvalBoxResult { pruned: true, min_margin: margin, guide_sym: None, best_neuron_split: None }
}

/// Exact integer Feasibility-Based Bound Tightening for `sum_i a_i * x_i + c <= rhs`.
fn fbbt_tighten_le(coeffs: &[i128], constant: i128, rhs: i128, box_bounds: &mut [(i128, i128)]) -> bool {
    let mut min_all = constant;
    for (&a, &(lo, hi)) in coeffs.iter().zip(box_bounds.iter()) {
        if a != 0 {
            let Some(term) = a.checked_mul(if a > 0 { lo } else { hi }) else { return true; };
            let Some(next) = min_all.checked_add(term) else { return true; };
            min_all = next;
        }
    }
    if min_all > rhs {
        return false;
    }
    for (&a, bnd) in coeffs.iter().zip(box_bounds.iter_mut()) {
        if a == 0 {
            continue;
        }
        let Some(self_min) = a.checked_mul(if a > 0 { bnd.0 } else { bnd.1 }) else { continue; };
        let Some(slack) = min_all.checked_sub(self_min).and_then(|r| rhs.checked_sub(r)) else {
            continue;
        };
        if a > 0 {
            bnd.1 = bnd.1.min(slack.div_euclid(a));
        } else if let (Some(ns), Some(pa)) = (slack.checked_neg(), a.checked_neg()) {
            bnd.0 = bnd.0.max(div_ceil_pos(ns, pa));
        }
        if bnd.0 > bnd.1 {
            return false;
        }
    }
    true
}

fn find_override(overrides: &[(usize, usize, i128, i128)], layer: usize, neuron: usize) -> Option<(i128, i128)> {
    overrides.iter().find(|&&(l, n, _, _)| l == layer && n == neuron).map(|&(_, _, lo, hi)| (lo, hi))
}

fn merge_override(
    overrides: &[(usize, usize, i128, i128)],
    layer: usize,
    neuron: usize,
    add_lo: Option<i128>,
    add_hi: Option<i128>,
) -> Option<QOverrides> {
    let mut out = overrides.to_vec();
    if let Some(entry) = out.iter_mut().find(|e| e.0 == layer && e.1 == neuron) {
        if let Some(lo) = add_lo {
            entry.2 = entry.2.max(lo);
        }
        if let Some(hi) = add_hi {
            entry.3 = entry.3.min(hi);
        }
        if entry.2 > entry.3 {
            return None;
        }
    } else {
        let (lo, hi) = (add_lo.unwrap_or(i128::MIN / 4), add_hi.unwrap_or(i128::MAX / 4));
        if lo > hi {
            return None;
        }
        out.push((layer, neuron, lo, hi));
    }
    Some(out)
}

#[allow(clippy::too_many_lines)]
fn analyze_box(
    net: &QdqNetwork,
    unsafe_prop: &QdqUnsafeProperty,
    box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)],
) -> EvalBoxResult {
    let n_in = net.input_dim();
    let mut prev: Vec<NeuronState> = (0..n_in)
        .map(|i| NeuronState {
            lo: box_bounds[i].0,
            hi: box_bounds[i].1,
            sym_lo: SymBound::input(i, n_in),
            sym_hi: SymBound::input(i, n_in),
        })
        .collect();
    let mut best_split: Option<UnstableSplit> = None;

    for (l_idx, layer) in net.layers.iter().enumerate() {
        let mut next_layer = Vec::with_capacity(layer.weights.len());
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (layer.clamp_min as i128, layer.clamp_max as i128);

        for (o_idx, row) in layer.weights.iter().enumerate() {
            let b = layer.bias[o_idx] as i128;
            let (mut acc_lo, mut acc_hi) = (b, b);
            let (mut acc_sym_lo, mut acc_sym_hi) = (SymBound::constant(b, n_in), SymBound::constant(b, n_in));
            let (mut sym_lo_ok, mut sym_hi_ok) = (true, true);

            for (&w_i64, st) in row.iter().zip(prev.iter()) {
                let w = w_i64 as i128;
                if w > 0 {
                    acc_lo += w * st.lo;
                    acc_hi += w * st.hi;
                    sym_lo_ok = sym_lo_ok && acc_sym_lo.try_add_scaled(w, &st.sym_lo);
                    sym_hi_ok = sym_hi_ok && acc_sym_hi.try_add_scaled(w, &st.sym_hi);
                } else if w < 0 {
                    acc_lo += w * st.hi;
                    acc_hi += w * st.lo;
                    sym_lo_ok = sym_lo_ok && acc_sym_lo.try_add_scaled(w, &st.sym_hi);
                    sym_hi_ok = sym_hi_ok && acc_sym_hi.try_add_scaled(w, &st.sym_lo);
                }
            }
            if sym_lo_ok {
                if let Some(s) = acc_sym_lo.eval_min_over_box(box_bounds) {
                    acc_lo = acc_lo.max(s);
                }
            } else {
                acc_sym_lo = SymBound::constant(acc_lo, n_in);
            }
            if sym_hi_ok {
                if let Some(s) = acc_sym_hi.eval_max_over_box(box_bounds) {
                    acc_hi = acc_hi.min(s);
                }
            } else {
                acc_sym_hi = SymBound::constant(acc_hi, n_in);
            }
            if acc_lo > acc_hi {
                return pruned_result(1);
            }

            let mut q_lo = shift_qdq(acc_lo, layer.shift, layer.round_half_up);
            let mut q_hi = shift_qdq(acc_hi, layer.shift, layer.round_half_up);
            let mut q_sym_lo = if layer.shift == 0 {
                acc_sym_lo
            } else {
                acc_sym_lo
                    .try_scale_affine(1, round_off - (d_shift - 1), d_shift)
                    .unwrap_or_else(|| SymBound::constant(q_lo, n_in))
            };
            let mut q_sym_hi = if layer.shift == 0 {
                acc_sym_hi
            } else {
                acc_sym_hi
                    .try_scale_affine(1, round_off, d_shift)
                    .unwrap_or_else(|| SymBound::constant(q_hi, n_in))
            };
            if let Some(s) = q_sym_lo.eval_min_over_box(box_bounds) {
                q_lo = q_lo.max(s);
            }
            if let Some(s) = q_sym_hi.eval_max_over_box(box_bounds) {
                q_hi = q_hi.min(s);
            }
            if let Some((ov_lo, ov_hi)) = find_override(q_overrides, l_idx, o_idx) {
                q_lo = q_lo.max(ov_lo);
                q_hi = q_hi.min(ov_hi);
            }
            if q_lo > q_hi {
                return pruned_result(1);
            }
            if q_lo == q_hi {
                q_sym_lo = SymBound::constant(q_lo, n_in);
                q_sym_hi = SymBound::constant(q_hi, n_in);
            }

            let mut consider_split = |threshold: i128| {
                if q_lo <= threshold && threshold < q_hi {
                    let instab = (threshold - q_lo + 1).min(q_hi - threshold);
                    let better = best_split.as_ref().is_none_or(|cur| {
                        l_idx < cur.layer || (l_idx == cur.layer && instab > cur.instability)
                    });
                    if better {
                        best_split = Some(UnstableSplit {
                            layer: l_idx,
                            neuron: o_idx,
                            threshold,
                            instability: instab,
                            q_sym_lo: q_sym_lo.clone(),
                            q_sym_hi: q_sym_hi.clone(),
                        });
                    }
                }
            };
            if layer.apply_relu && q_lo < 0 && q_hi > 0 {
                consider_split(0);
            }
            if (!layer.apply_relu || cmin > 0) && q_lo < cmin && q_hi > cmin {
                consider_split(cmin);
            }
            if (!layer.apply_relu || cmax >= 0) && q_lo < cmax && q_hi > cmax {
                consider_split(cmax);
            }

            // ReLU relaxation
            let (r_lo, r_hi, r_sym_lo, r_sym_hi) = if !layer.apply_relu || q_lo >= 0 {
                (q_lo, q_hi, q_sym_lo, q_sym_hi)
            } else if q_hi <= 0 {
                (0, 0, SymBound::constant(0, n_in), SymBound::constant(0, n_in))
            } else {
                let sl = if q_hi >= -q_lo { q_sym_lo } else { SymBound::constant(0, n_in) };
                let sh = q_hi
                    .checked_mul(q_lo)
                    .and_then(i128::checked_neg)
                    .and_then(|ec| q_sym_hi.try_scale_affine(q_hi, ec, q_hi - q_lo))
                    .unwrap_or_else(|| SymBound::constant(q_hi, n_in));
                (0, q_hi, sl, sh)
            };

            // Clamp relaxation `clamp(r, cmin, cmax)`
            let (y_lo, y_hi, y_sym_lo, y_sym_hi) = if r_hi <= cmin {
                (cmin, cmin, SymBound::constant(cmin, n_in), SymBound::constant(cmin, n_in))
            } else if r_lo >= cmax {
                (cmax, cmax, SymBound::constant(cmax, n_in), SymBound::constant(cmax, n_in))
            } else if r_lo >= cmin && r_hi <= cmax {
                (r_lo, r_hi, r_sym_lo, r_sym_hi)
            } else if r_lo < cmin && r_hi <= cmax {
                let sl = if (r_hi - cmin) >= (cmin - r_lo) {
                    r_sym_lo
                } else {
                    SymBound::constant(cmin, n_in)
                };
                let (span, slope_num) = (r_hi - r_lo, r_hi - cmin);
                let sh = span
                    .checked_mul(cmin)
                    .and_then(|t| slope_num.checked_mul(r_lo).and_then(|s| t.checked_sub(s)))
                    .and_then(|ec| r_sym_hi.try_scale_affine(slope_num, ec, span))
                    .unwrap_or_else(|| SymBound::constant(r_hi, n_in));
                (cmin, r_hi, sl, sh)
            } else if r_lo >= cmin && r_hi > cmax {
                let sh = if (cmax - r_lo) >= (r_hi - cmax) {
                    r_sym_hi
                } else {
                    SymBound::constant(cmax, n_in)
                };
                let (span, slope_num) = (r_hi - r_lo, cmax - r_lo);
                let sl = span
                    .checked_mul(r_lo)
                    .and_then(|t| slope_num.checked_mul(r_lo).and_then(|s| t.checked_sub(s)))
                    .and_then(|ec| r_sym_lo.try_scale_affine(slope_num, ec, span))
                    .unwrap_or_else(|| SymBound::constant(r_lo, n_in));
                (r_lo, cmax, sl, sh)
            } else {
                (cmin, cmax, SymBound::constant(cmin, n_in), SymBound::constant(cmax, n_in))
            };

            let lo = y_sym_lo
                .eval_min_over_box(box_bounds)
                .map_or(y_lo, |s| y_lo.max(s).clamp(cmin, cmax));
            let hi = y_sym_hi
                .eval_max_over_box(box_bounds)
                .map_or(y_hi, |s| y_hi.min(s).clamp(cmin, cmax));
            if lo > hi {
                return pruned_result(1);
            }
            next_layer.push(NeuronState { lo, hi, sym_lo: y_sym_lo, sym_hi: y_sym_hi });
        }
        prev = next_layer;
    }

    let mut worst_margin = if unsafe_prop.clauses.is_empty() { 0 } else { i128::MAX };
    let mut guide_sym: Option<SymBound> = None;
    for clause in &unsafe_prop.clauses {
        let mut ibp_min = 0i128;
        let mut sym_lhs = SymBound::constant(0, n_in);
        let mut sym_ok = true;
        for (&c_i64, st) in clause.coeffs.iter().zip(prev.iter()) {
            let c = c_i64 as i128;
            if c > 0 {
                ibp_min += c * st.lo;
                sym_ok = sym_ok && sym_lhs.try_add_scaled(c, &st.sym_lo);
            } else if c < 0 {
                ibp_min += c * st.hi;
                sym_ok = sym_ok && sym_lhs.try_add_scaled(c, &st.sym_hi);
            }
        }
        let mut lhs_min = ibp_min;
        if sym_ok {
            if let Some(s_min) = sym_lhs.eval_min_over_box(box_bounds) {
                lhs_min = lhs_min.max(s_min);
            }
        }
        let margin = lhs_min - clause.rhs as i128;
        if margin > 0 {
            return pruned_result(margin);
        }
        if margin < worst_margin {
            worst_margin = margin;
            guide_sym = sym_ok.then_some(sym_lhs);
        }
    }

    EvalBoxResult {
        pruned: false,
        min_margin: worst_margin,
        guide_sym,
        best_neuron_split: best_split,
    }
}

fn check_candidate(net: &QdqNetwork, unsafe_prop: &QdqUnsafeProperty, cand: &[i64]) -> Option<QdqVerdict> {
    if cand.len() != net.input_bounds.len()
        || cand.iter().zip(net.input_bounds.iter()).any(|(&x, &(lo, hi))| x < lo || x > hi)
    {
        return None;
    }
    let output = eval_qdq_network(net, cand);
    unsafe_prop
        .is_unsafe_output(&output)
        .then(|| QdqVerdict::Counterexample { input: cand.to_vec(), output })
}

fn probe_box_counterexample(
    net: &QdqNetwork,
    unsafe_prop: &QdqUnsafeProperty,
    box_bounds: &[(i128, i128)],
    guide_sym: Option<&SymBound>,
    probe_corners: bool,
) -> Option<QdqVerdict> {
    let mid: Vec<i64> = box_bounds.iter().map(|&(lo, hi)| (lo + (hi - lo) / 2) as i64).collect();
    if let Some(cex) = check_candidate(net, unsafe_prop, &mid) {
        return Some(cex);
    }
    if let Some(sym) = guide_sym {
        let guided: Vec<i64> = sym
            .coeffs
            .iter()
            .zip(box_bounds.iter())
            .map(|(&a, &(lo, hi))| if a >= 0 { lo as i64 } else { hi as i64 })
            .collect();
        if let Some(cex) = check_candidate(net, unsafe_prop, &guided) {
            return Some(cex);
        }
    }
    if probe_corners {
        let lo_pt: Vec<i64> = box_bounds.iter().map(|&(lo, _)| lo as i64).collect();
        if let Some(cex) = check_candidate(net, unsafe_prop, &lo_pt) {
            return Some(cex);
        }
        let hi_pt: Vec<i64> = box_bounds.iter().map(|&(_, hi)| hi as i64).collect();
        if let Some(cex) = check_candidate(net, unsafe_prop, &hi_pt) {
            return Some(cex);
        }
    }
    None
}

#[derive(Clone)]
struct BabNode {
    priority: i128,
    seq: usize,
    box_bounds: BoxBounds,
    q_overrides: QOverrides,
    best_split: Option<UnstableSplit>,
    guide_sym: Option<SymBound>,
}

impl PartialEq for BabNode {
    fn eq(&self, other: &Self) -> bool {
        self.priority == other.priority && self.seq == other.seq
    }
}
impl Eq for BabNode {}
impl PartialOrd for BabNode {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for BabNode {
    fn cmp(&self, other: &Self) -> Ordering {
        self.priority.cmp(&other.priority).then_with(|| other.seq.cmp(&self.seq))
    }
}

/// Exact zero-float verifier for signed `INT8 QDQ` multi-layer networks.
#[must_use]
pub fn verify_qdq_int8(
    net: &QdqNetwork,
    unsafe_prop: &QdqUnsafeProperty,
    max_splits: usize,
) -> QdqVerdict {
    if net.validate().is_err()
        || unsafe_prop.clauses.iter().any(|c| c.coeffs.len() != net.output_dim())
    {
        return QdqVerdict::Unknown { visited_regions: 0 };
    }
    let root_box: BoxBounds = net.input_bounds.iter().map(|&(lo, hi)| (lo as i128, hi as i128)).collect();
    let root_eval = analyze_box(net, unsafe_prop, &root_box, &[]);
    if root_eval.pruned {
        return QdqVerdict::Safe {
            visited_regions: 1,
            proved_by_intervals: true,
            smt2: Some(export_qdq_smt2(net, unsafe_prop)),
        };
    }
    if let Some(cex) =
        probe_box_counterexample(net, unsafe_prop, &root_box, root_eval.guide_sym.as_ref(), true)
    {
        return cex;
    }

    let mut heap = BinaryHeap::new();
    let mut next_seq = 1usize;
    heap.push(BabNode {
        priority: -root_eval.min_margin,
        seq: 0,
        box_bounds: root_box,
        q_overrides: Vec::new(),
        best_split: root_eval.best_neuron_split,
        guide_sym: root_eval.guide_sym,
    });
    let mut visited_regions = 1usize;
    let budget = max_splits.max(1);

    while let Some(node) = heap.pop() {
        if visited_regions >= budget {
            return QdqVerdict::Unknown { visited_regions };
        }
        let mut children: Vec<(BoxBounds, QOverrides)> = Vec::with_capacity(2);
        if let Some(sp) = node.best_split {
            if let Some(left_ov) =
                merge_override(&node.q_overrides, sp.layer, sp.neuron, None, Some(sp.threshold))
            {
                let mut left_box = node.box_bounds.clone();
                let ok = sp.threshold.checked_mul(sp.q_sym_lo.denom).is_none_or(|r| {
                    fbbt_tighten_le(&sp.q_sym_lo.coeffs, sp.q_sym_lo.constant, r, &mut left_box)
                });
                if ok {
                    children.push((left_box, left_ov));
                }
            }
            let right_lo = sp.threshold + 1;
            if let Some(right_ov) =
                merge_override(&node.q_overrides, sp.layer, sp.neuron, Some(right_lo), None)
            {
                let mut right_box = node.box_bounds.clone();
                let nc: Option<Vec<i128>> = sp.q_sym_hi.coeffs.iter().map(|&c| c.checked_neg()).collect();
                let nk = sp.q_sym_hi.constant.checked_neg();
                let nr = right_lo.checked_mul(sp.q_sym_hi.denom).and_then(i128::checked_neg);
                let ok = match (nc, nk, nr) {
                    (Some(c), Some(k), Some(r)) => fbbt_tighten_le(&c, k, r, &mut right_box),
                    _ => true,
                };
                if ok {
                    children.push((right_box, right_ov));
                }
            }
        } else {
            let best_dim = node
                .box_bounds
                .iter()
                .enumerate()
                .filter(|&(_, &(lo, hi))| lo < hi)
                .max_by_key(|&(i, &(lo, hi))| {
                    let sens = node
                        .guide_sym
                        .as_ref()
                        .map_or(1, |g| g.coeffs[i].abs().saturating_add(1));
                    (hi - lo).saturating_mul(sens)
                })
                .map(|(i, _)| i);
            let Some(dim) = best_dim else {
                let pt: Vec<i64> = node.box_bounds.iter().map(|&(lo, _)| lo as i64).collect();
                if let Some(cex) = check_candidate(net, unsafe_prop, &pt) {
                    return cex;
                }
                continue;
            };
            let (lo, hi) = node.box_bounds[dim];
            let mid = lo + (hi - lo) / 2;
            let mut left_box = node.box_bounds.clone();
            left_box[dim].1 = mid;
            let mut right_box = node.box_bounds;
            right_box[dim].0 = mid + 1;
            children.push((left_box, node.q_overrides.clone()));
            children.push((right_box, node.q_overrides));
        }

        for (c_box, c_ov) in children {
            visited_regions += 1;
            let ev = analyze_box(net, unsafe_prop, &c_box, &c_ov);
            if ev.pruned {
                continue;
            }
            if let Some(cex) =
                probe_box_counterexample(net, unsafe_prop, &c_box, ev.guide_sym.as_ref(), false)
            {
                return cex;
            }
            heap.push(BabNode {
                priority: -ev.min_margin,
                seq: next_seq,
                box_bounds: c_box,
                q_overrides: c_ov,
                best_split: ev.best_neuron_split,
                guide_sym: ev.guide_sym,
            });
            next_seq += 1;
        }
    }

    QdqVerdict::Safe {
        visited_regions,
        proved_by_intervals: false,
        smt2: Some(export_qdq_smt2(net, unsafe_prop)),
    }
}

fn fmt_smt_int(v: i128) -> String {
    if v < 0 { format!("(- {})", v.unsigned_abs()) } else { v.to_string() }
}

fn fmt_smt_sum(terms: &[String]) -> String {
    match terms.len() {
        0 => "0".into(),
        1 => terms[0].clone(),
        _ => format!("(+ {})", terms.join(" ")),
    }
}

fn fmt_smt_term(coeff: i64, var: &str) -> String {
    match coeff {
        1 => var.to_string(),
        -1 => format!("(- {var})"),
        c => format!("(* {} {var})", fmt_smt_int(c as i128)),
    }
}

/// Export an exact pure `(set-logic QF_LIA)` SMT-LIB2 script encoding `net` and `unsafe_prop`.
#[must_use]
pub fn export_qdq_smt2(net: &QdqNetwork, unsafe_prop: &QdqUnsafeProperty) -> String {
    let mut s = String::from(
        "; Blind Wave 47 Exact Zero-Float Signed INT8 QDQ Verification Query\n(set-logic QF_LIA)\n",
    );
    let mut prev_vars = Vec::with_capacity(net.input_bounds.len());
    for (i, &(lo, hi)) in net.input_bounds.iter().enumerate() {
        let v = format!("x_{i}");
        let _ = writeln!(s, "(declare-const {v} Int)");
        let _ = writeln!(
            s,
            "(assert (and (>= {v} {}) (<= {v} {})))",
            fmt_smt_int(lo as i128),
            fmt_smt_int(hi as i128)
        );
        prev_vars.push(v);
    }

    for (l, layer) in net.layers.iter().enumerate() {
        let mut next_vars = Vec::with_capacity(layer.weights.len());
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (fmt_smt_int(layer.clamp_min as i128), fmt_smt_int(layer.clamp_max as i128));
        for (o, row) in layer.weights.iter().enumerate() {
            let (acc_v, q_v, r_v, y_v) = (
                format!("acc_{l}_{o}"),
                format!("q_{l}_{o}"),
                format!("r_{l}_{o}"),
                format!("y_{l}_{o}"),
            );
            let mut terms = Vec::new();
            if layer.bias[o] != 0 {
                terms.push(fmt_smt_int(layer.bias[o] as i128));
            }
            for (&w, pv) in row.iter().zip(prev_vars.iter()) {
                if w != 0 {
                    terms.push(fmt_smt_term(w, pv));
                }
            }
            let _ = writeln!(s, "(declare-const {acc_v} Int)");
            let _ = writeln!(s, "(assert (= {acc_v} {}))", fmt_smt_sum(&terms));
            let _ = writeln!(s, "(declare-const {q_v} Int)");
            if layer.shift == 0 {
                let _ = writeln!(s, "(assert (= {q_v} {acc_v}))");
            } else if round_off == 0 {
                let _ = writeln!(s, "(assert (= {q_v} (div {acc_v} {})))", fmt_smt_int(d_shift));
            } else {
                let _ = writeln!(
                    s,
                    "(assert (= {q_v} (div (+ {acc_v} {}) {})))",
                    fmt_smt_int(round_off),
                    fmt_smt_int(d_shift)
                );
            }
            let _ = writeln!(s, "(declare-const {r_v} Int)");
            if layer.apply_relu {
                let _ = writeln!(s, "(assert (= {r_v} (ite (< {q_v} 0) 0 {q_v})))");
            } else {
                let _ = writeln!(s, "(assert (= {r_v} {q_v}))");
            }
            let _ = writeln!(s, "(declare-const {y_v} Int)");
            let _ = writeln!(
                s,
                "(assert (= {y_v} (ite (< {r_v} {cmin}) {cmin} (ite (> {r_v} {cmax}) {cmax} {r_v}))))"
            );
            next_vars.push(y_v);
        }
        prev_vars = next_vars;
    }

    for clause in &unsafe_prop.clauses {
        let terms: Vec<String> = clause
            .coeffs
            .iter()
            .zip(prev_vars.iter())
            .filter(|&(&c, _)| c != 0)
            .map(|(&c, yv)| fmt_smt_term(c, yv))
            .collect();
        let _ = writeln!(s, "(assert (<= {} {}))", fmt_smt_sum(&terms), fmt_smt_int(clause.rhs as i128));
    }
    s.push_str("(check-sat)\n");
    s
}
