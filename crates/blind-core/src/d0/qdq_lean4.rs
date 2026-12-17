//! Zero-`axiom`, Zero-`sorry` Lean 4.37.0 Exporter for Signed `INT8 QDQ` Neural Networks.
//!
//! Emits standalone zero-Mathlib Lean 4.37.0 proof modules (`namespace BlindQdq ... end BlindQdq`)
//! certifying safety of signed `INT8 QDQ` multi-layer networks ([`QdqNetwork`]) against linear
//! unsafe properties ([`QdqUnsafeProperty`]).
//!
//! Semantics parity with [`super::qdq_int8`]:
//! - `qdqShift acc off d := (acc + off) / d` (`Int.ediv`, proved equal to `Int.fdiv` for `d > 0`
//!   via `qdqShift_eq_fdiv`, matching Rust `(acc + off) >> shift` on `-1`, `-3`, `-129`).
//! - `qdqRelu q := if q < 0 then 0 else q`.
//! - `qdqClamp r cmin cmax := if r < cmin then cmin else if r > cmax then cmax else r`.
//!
//! Soundness: [`export_qdq_lean4`] gates strictly on [`verify_qdq_int8`] returning `Safe` and
//! returns `None` for any unsafe or unknown network.

use core::fmt::Write as _;

use super::qdq_int8::{shift_qdq, verify_qdq_int8, QdqNetwork, QdqUnsafeProperty, QdqVerdict};

const MAX_SYM_DENOM: i128 = 1i128 << 30;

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
    if num.rem_euclid(denom) == 0 {
        q
    } else {
        q + 1
    }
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
        Self {
            denom: 1,
            coeffs: vec![0; n_in],
            constant: val,
        }
    }
    fn input(idx: usize, n_in: usize) -> Self {
        let mut coeffs = vec![0; n_in];
        coeffs[idx] = 1;
        Self {
            denom: 1,
            coeffs,
            constant: 0,
        }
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
        let Some(wm2) = weight.checked_mul(m2) else {
            return false;
        };
        let Some(new_const) = self.constant.checked_mul(m1).and_then(|c1| {
            other
                .constant
                .checked_mul(wm2)
                .and_then(|c2| c1.checked_add(c2))
        }) else {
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
    fn try_scale_affine(
        &self,
        num_scale: i128,
        extra_const: i128,
        extra_denom: i128,
    ) -> Option<Self> {
        let new_d = self
            .denom
            .checked_mul(extra_denom)
            .filter(|&d| d <= MAX_SYM_DENOM)?;
        let ec = extra_const.checked_mul(self.denom)?;
        let new_const = self.constant.checked_mul(num_scale)?.checked_add(ec)?;
        let mut new_coeffs = Vec::with_capacity(self.coeffs.len());
        for &a in &self.coeffs {
            new_coeffs.push(a.checked_mul(num_scale)?);
        }
        let mut out = Self {
            denom: new_d,
            coeffs: new_coeffs,
            constant: new_const,
        };
        out.normalize();
        Some(out)
    }
    fn eval_ext(&self, box_bounds: &[(i128, i128)], is_min: bool) -> Option<i128> {
        let mut acc = self.constant;
        for (&a, &(lo, hi)) in self.coeffs.iter().zip(box_bounds.iter()) {
            if a != 0 {
                let pick = if (a > 0) == is_min { lo } else { hi };
                acc = acc.checked_add(a.checked_mul(pick)?)?;
            }
        }
        Some(if is_min {
            div_ceil_pos(acc, self.denom)
        } else {
            acc.div_euclid(self.denom)
        })
    }
    fn eval_min(&self, b: &[(i128, i128)]) -> Option<i128> {
        self.eval_ext(b, true)
    }
    fn eval_max(&self, b: &[(i128, i128)]) -> Option<i128> {
        self.eval_ext(b, false)
    }
}

/// Active linear cut `sum_i coeffs[i] * x_i + constant <= 0` from an ancestor neuron split.
#[derive(Clone, Debug)]
struct LinearCut {
    coeffs: Vec<i128>,
    constant: i128,
}

impl LinearCut {
    fn lower_bound_on(&self, b: &SymBound) -> Option<i128> {
        let (p, q) = prop_ratio(&b.coeffs, &self.coeffs, true)?;
        let num = b
            .constant
            .checked_mul(q)?
            .checked_add(self.constant.checked_mul(p)?)?;
        Some(div_ceil_pos(num, b.denom.checked_mul(q)?))
    }
    fn upper_bound_on(&self, b: &SymBound) -> Option<i128> {
        let (p, q) = prop_ratio(&b.coeffs, &self.coeffs, false)?;
        let num = b
            .constant
            .checked_mul(q)?
            .checked_sub(self.constant.checked_mul(p)?)?;
        Some(num.div_euclid(b.denom.checked_mul(q)?))
    }
}

fn prop_ratio(a: &[i128], b: &[i128], negate_b: bool) -> Option<(i128, i128)> {
    let mut ratio: Option<(i128, i128)> = None;
    for (&ai, &bi_raw) in a.iter().zip(b.iter()) {
        let bi = if negate_b {
            bi_raw.checked_neg()?
        } else {
            bi_raw
        };
        if ai == 0 && bi == 0 {
            continue;
        }
        if ai == 0 || bi == 0 || (ai > 0) != (bi > 0) {
            return None;
        }
        let (aa, ab) = (ai.unsigned_abs(), bi.unsigned_abs());
        let g = gcd_u128(aa, ab);
        let pair = ((aa / g) as i128, (ab / g) as i128);
        match ratio {
            None => ratio = Some(pair),
            Some(prev) if prev != pair => return None,
            _ => {}
        }
    }
    ratio
}

#[derive(Clone, Copy, Debug)]
enum ReluMode {
    None,
    Active,
    Inactive,
    Unstable { q_lo: i128, q_hi: i128 },
}

#[derive(Clone, Copy, Debug)]
enum ClampMode {
    Min,
    Max,
    InRange,
    LowSecant { r_lo: i128, r_hi: i128 },
    HighSecant { r_lo: i128, r_hi: i128 },
    Both,
}

#[derive(Clone, Debug)]
struct NeuronRec {
    acc_lo: i128,
    acc_hi: i128,
    q_lo: i128,
    q_hi: i128,
    r_lo: i128,
    r_hi: i128,
    y_lo: i128,
    y_hi: i128,
    y_sym_lo: SymBound,
    y_sym_hi: SymBound,
    relu_mode: ReluMode,
    clamp_mode: ClampMode,
}

impl NeuronRec {
    fn ibp(
        acc: (i128, i128),
        q: (i128, i128),
        r: (i128, i128),
        y: (i128, i128),
        n_in: usize,
    ) -> Self {
        let z = SymBound::constant(0, n_in);
        Self {
            acc_lo: acc.0,
            acc_hi: acc.1,
            q_lo: q.0,
            q_hi: q.1,
            r_lo: r.0,
            r_hi: r.1,
            y_lo: y.0,
            y_hi: y.1,
            y_sym_lo: z.clone(),
            y_sym_hi: z,
            relu_mode: ReluMode::None,
            clamp_mode: ClampMode::InRange,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum PruneReason {
    EmptyNeuron { layer: usize, neuron: usize },
    ClauseViolated,
}

#[derive(Clone, Debug)]
struct LeafProof {
    ibp_only: bool,
    layers: Vec<Vec<NeuronRec>>,
    reason: PruneReason,
}

#[derive(Clone, Debug)]
struct SplitChild {
    cut: Option<LinearCut>,
    tightened: Vec<(usize, i128, i128)>,
    tree: Option<Box<ProofTree>>,
}

#[derive(Clone, Debug)]
struct SplitNeuronInfo {
    layer: usize,
    neuron: usize,
    threshold: i128,
    prefix_layers: Vec<Vec<NeuronRec>>,
    q_sym_lo: SymBound,
    q_sym_hi: SymBound,
    left: SplitChild,
    right: SplitChild,
}

#[derive(Clone, Debug)]
enum ProofTree {
    Leaf(LeafProof),
    SplitNeuron(Box<SplitNeuronInfo>),
    SplitInput {
        dim: usize,
        mid: i128,
        left: Box<ProofTree>,
        right: Box<ProofTree>,
    },
}

struct UnstableChoice {
    layer: usize,
    neuron: usize,
    threshold: i128,
    instability: i128,
    q_sym_lo: SymBound,
    q_sym_hi: SymBound,
}

struct TraceResult {
    leaf: Option<LeafProof>,
    layers: Vec<Vec<NeuronRec>>,
    best_split: Option<UnstableChoice>,
    guide_sym: Option<SymBound>,
}

fn find_override(ov: &[(usize, usize, i128, i128)], l: usize, n: usize) -> Option<(i128, i128)> {
    ov.iter()
        .find(|&&(ol, on, _, _)| ol == l && on == n)
        .map(|&(_, _, lo, hi)| (lo, hi))
}

fn merge_override(
    ov: &[(usize, usize, i128, i128)],
    l: usize,
    n: usize,
    add_lo: Option<i128>,
    add_hi: Option<i128>,
) -> Option<Vec<(usize, usize, i128, i128)>> {
    let mut out = ov.to_vec();
    if let Some(e) = out.iter_mut().find(|e| e.0 == l && e.1 == n) {
        if let Some(lo) = add_lo {
            e.2 = e.2.max(lo);
        }
        if let Some(hi) = add_hi {
            e.3 = e.3.min(hi);
        }
        if e.2 > e.3 {
            return None;
        }
    } else {
        let (lo, hi) = (
            add_lo.unwrap_or(i128::MIN / 4),
            add_hi.unwrap_or(i128::MAX / 4),
        );
        if lo > hi {
            return None;
        }
        out.push((l, n, lo, hi));
    }
    Some(out)
}

fn fbbt_tighten_le(coeffs: &[i128], constant: i128, box_bounds: &mut [(i128, i128)]) -> bool {
    let mut min_all = constant;
    for (&a, &(lo, hi)) in coeffs.iter().zip(box_bounds.iter()) {
        if a != 0 {
            let Some(term) = a.checked_mul(if a > 0 { lo } else { hi }) else {
                return true;
            };
            let Some(next) = min_all.checked_add(term) else {
                return true;
            };
            min_all = next;
        }
    }
    if min_all > 0 {
        return false;
    }
    for (&a, bnd) in coeffs.iter().zip(box_bounds.iter_mut()) {
        if a == 0 {
            continue;
        }
        let Some(self_min) = a.checked_mul(if a > 0 { bnd.0 } else { bnd.1 }) else {
            continue;
        };
        let Some(slack) = min_all.checked_sub(self_min).and_then(i128::checked_neg) else {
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

fn try_pure_ibp_leaf(
    net: &QdqNetwork,
    unsafe_prop: &QdqUnsafeProperty,
    box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)],
) -> Option<LeafProof> {
    let n_in = net.input_dim();
    let mut prev: Vec<(i128, i128)> = box_bounds.to_vec();
    let mut layers_rec = Vec::with_capacity(net.layers.len());
    for (l_idx, layer) in net.layers.iter().enumerate() {
        let (mut next, mut recs) = (
            Vec::with_capacity(layer.out_dim()),
            Vec::with_capacity(layer.out_dim()),
        );
        let (cmin, cmax) = (layer.clamp_min as i128, layer.clamp_max as i128);
        for (o_idx, row) in layer.weights.iter().enumerate() {
            let b = layer.bias[o_idx] as i128;
            let (mut acc_lo, mut acc_hi) = (b, b);
            for (&w_i64, &(plo, phi)) in row.iter().zip(prev.iter()) {
                let w = w_i64 as i128;
                if w > 0 {
                    acc_lo += w * plo;
                    acc_hi += w * phi;
                } else if w < 0 {
                    acc_lo += w * phi;
                    acc_hi += w * plo;
                }
            }
            let mut q_lo = shift_qdq(acc_lo, layer.shift, layer.round_half_up);
            let mut q_hi = shift_qdq(acc_hi, layer.shift, layer.round_half_up);
            if let Some((ov_lo, ov_hi)) = find_override(q_overrides, l_idx, o_idx) {
                q_lo = q_lo.max(ov_lo);
                q_hi = q_hi.min(ov_hi);
            }
            if q_lo > q_hi {
                recs.push(NeuronRec::ibp(
                    (acc_lo, acc_hi),
                    (q_lo, q_hi),
                    (0, 0),
                    (0, 0),
                    n_in,
                ));
                layers_rec.push(recs);
                return Some(LeafProof {
                    ibp_only: true,
                    layers: layers_rec,
                    reason: PruneReason::EmptyNeuron {
                        layer: l_idx,
                        neuron: o_idx,
                    },
                });
            }
            let (r_lo, r_hi) = if layer.apply_relu {
                (q_lo.max(0), q_hi.max(0))
            } else {
                (q_lo, q_hi)
            };
            let (y_lo, y_hi) = (r_lo.clamp(cmin, cmax), r_hi.clamp(cmin, cmax));
            next.push((y_lo, y_hi));
            recs.push(NeuronRec::ibp(
                (acc_lo, acc_hi),
                (q_lo, q_hi),
                (r_lo, r_hi),
                (y_lo, y_hi),
                n_in,
            ));
        }
        prev = next;
        layers_rec.push(recs);
    }
    for clause in &unsafe_prop.clauses {
        let mut lhs_min = 0i128;
        for (&c_i64, &(ylo, yhi)) in clause.coeffs.iter().zip(prev.iter()) {
            let c = c_i64 as i128;
            if c > 0 {
                lhs_min += c * ylo;
            } else if c < 0 {
                lhs_min += c * yhi;
            }
        }
        if lhs_min > clause.rhs as i128 {
            return Some(LeafProof {
                ibp_only: true,
                layers: layers_rec,
                reason: PruneReason::ClauseViolated,
            });
        }
    }
    None
}

#[allow(clippy::too_many_lines)]
fn trace_box(
    net: &QdqNetwork,
    unsafe_prop: &QdqUnsafeProperty,
    box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)],
    cuts: &[LinearCut],
) -> TraceResult {
    if let Some(leaf) = try_pure_ibp_leaf(net, unsafe_prop, box_bounds, q_overrides) {
        return TraceResult {
            leaf: Some(leaf),
            layers: Vec::new(),
            best_split: None,
            guide_sym: None,
        };
    }
    let n_in = net.input_dim();
    let mut prev_lo: Vec<i128> = box_bounds.iter().map(|&(lo, _)| lo).collect();
    let mut prev_hi: Vec<i128> = box_bounds.iter().map(|&(_, hi)| hi).collect();
    let mut prev_sym_lo: Vec<SymBound> = (0..n_in).map(|i| SymBound::input(i, n_in)).collect();
    let mut prev_sym_hi: Vec<SymBound> = (0..n_in).map(|i| SymBound::input(i, n_in)).collect();
    let mut layers_rec = Vec::with_capacity(net.layers.len());
    let mut best_split: Option<UnstableChoice> = None;

    for (l_idx, layer) in net.layers.iter().enumerate() {
        let m = layer.out_dim();
        let (mut next_lo, mut next_hi) = (Vec::with_capacity(m), Vec::with_capacity(m));
        let (mut next_sym_lo, mut next_sym_hi) = (Vec::with_capacity(m), Vec::with_capacity(m));
        let mut recs = Vec::with_capacity(m);
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (layer.clamp_min as i128, layer.clamp_max as i128);

        for (o_idx, row) in layer.weights.iter().enumerate() {
            let b = layer.bias[o_idx] as i128;
            let (mut acc_lo, mut acc_hi) = (b, b);
            let (mut acc_sym_lo, mut acc_sym_hi) =
                (SymBound::constant(b, n_in), SymBound::constant(b, n_in));
            let (mut slo_ok, mut shi_ok) = (true, true);
            for (j, &w_i64) in row.iter().enumerate() {
                let w = w_i64 as i128;
                if w > 0 {
                    acc_lo += w * prev_lo[j];
                    acc_hi += w * prev_hi[j];
                    slo_ok = slo_ok && acc_sym_lo.try_add_scaled(w, &prev_sym_lo[j]);
                    shi_ok = shi_ok && acc_sym_hi.try_add_scaled(w, &prev_sym_hi[j]);
                } else if w < 0 {
                    acc_lo += w * prev_hi[j];
                    acc_hi += w * prev_lo[j];
                    slo_ok = slo_ok && acc_sym_lo.try_add_scaled(w, &prev_sym_hi[j]);
                    shi_ok = shi_ok && acc_sym_hi.try_add_scaled(w, &prev_sym_lo[j]);
                }
            }
            if slo_ok {
                if let Some(s) = acc_sym_lo.eval_min(box_bounds) {
                    acc_lo = acc_lo.max(s);
                }
                for c in cuts {
                    if let Some(s) = c.lower_bound_on(&acc_sym_lo) {
                        acc_lo = acc_lo.max(s);
                    }
                }
            } else {
                acc_sym_lo = SymBound::constant(acc_lo, n_in);
            }
            if shi_ok {
                if let Some(s) = acc_sym_hi.eval_max(box_bounds) {
                    acc_hi = acc_hi.min(s);
                }
                for c in cuts {
                    if let Some(s) = c.upper_bound_on(&acc_sym_hi) {
                        acc_hi = acc_hi.min(s);
                    }
                }
            } else {
                acc_sym_hi = SymBound::constant(acc_hi, n_in);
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
            if let Some(s) = q_sym_lo.eval_min(box_bounds) {
                q_lo = q_lo.max(s);
            }
            if let Some(s) = q_sym_hi.eval_max(box_bounds) {
                q_hi = q_hi.min(s);
            }
            for c in cuts {
                if let Some(s) = c.lower_bound_on(&q_sym_lo) {
                    q_lo = q_lo.max(s);
                }
                if let Some(s) = c.upper_bound_on(&q_sym_hi) {
                    q_hi = q_hi.min(s);
                }
            }
            if let Some((ov_lo, ov_hi)) = find_override(q_overrides, l_idx, o_idx) {
                q_lo = q_lo.max(ov_lo);
                q_hi = q_hi.min(ov_hi);
            }
            if acc_lo > acc_hi || q_lo > q_hi {
                recs.push(NeuronRec::ibp(
                    (acc_lo, acc_hi),
                    (q_lo, q_hi),
                    (0, 0),
                    (0, 0),
                    n_in,
                ));
                layers_rec.push(recs);
                return TraceResult {
                    leaf: Some(LeafProof {
                        ibp_only: false,
                        layers: layers_rec,
                        reason: PruneReason::EmptyNeuron {
                            layer: l_idx,
                            neuron: o_idx,
                        },
                    }),
                    layers: Vec::new(),
                    best_split: None,
                    guide_sym: None,
                };
            }
            if q_lo == q_hi {
                q_sym_lo = SymBound::constant(q_lo, n_in);
                q_sym_hi = SymBound::constant(q_hi, n_in);
            }

            let mut consider = |threshold: i128| {
                if q_lo <= threshold && threshold < q_hi {
                    let instab = (threshold - q_lo + 1).min(q_hi - threshold);
                    let better = best_split.as_ref().is_none_or(|cur| {
                        l_idx < cur.layer || (l_idx == cur.layer && instab > cur.instability)
                    });
                    if better {
                        best_split = Some(UnstableChoice {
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
                consider(0);
            }
            if (!layer.apply_relu || cmin > 0) && q_lo < cmin && q_hi > cmin {
                consider(cmin);
            }
            if (!layer.apply_relu || cmax >= 0) && q_lo < cmax && q_hi > cmax {
                consider(cmax);
            }

            let (r_lo, r_hi, r_sym_lo, r_sym_hi, relu_mode) = if !layer.apply_relu {
                (q_lo, q_hi, q_sym_lo, q_sym_hi, ReluMode::None)
            } else if q_lo >= 0 {
                (q_lo, q_hi, q_sym_lo, q_sym_hi, ReluMode::Active)
            } else if q_hi <= 0 {
                (
                    0,
                    0,
                    SymBound::constant(0, n_in),
                    SymBound::constant(0, n_in),
                    ReluMode::Inactive,
                )
            } else {
                let sl = if q_hi >= -q_lo {
                    q_sym_lo
                } else {
                    SymBound::constant(0, n_in)
                };
                let sh = q_hi
                    .checked_mul(q_lo)
                    .and_then(i128::checked_neg)
                    .and_then(|ec| q_sym_hi.try_scale_affine(q_hi, ec, q_hi - q_lo))
                    .unwrap_or_else(|| SymBound::constant(q_hi, n_in));
                (0, q_hi, sl, sh, ReluMode::Unstable { q_lo, q_hi })
            };

            let (y_lo_raw, y_hi_raw, y_sym_lo, y_sym_hi, clamp_mode) = if r_hi <= cmin {
                (
                    cmin,
                    cmin,
                    SymBound::constant(cmin, n_in),
                    SymBound::constant(cmin, n_in),
                    ClampMode::Min,
                )
            } else if r_lo >= cmax {
                (
                    cmax,
                    cmax,
                    SymBound::constant(cmax, n_in),
                    SymBound::constant(cmax, n_in),
                    ClampMode::Max,
                )
            } else if r_lo >= cmin && r_hi <= cmax {
                (r_lo, r_hi, r_sym_lo, r_sym_hi, ClampMode::InRange)
            } else if r_lo < cmin && r_hi <= cmax {
                let sl = if (r_hi - cmin) >= (cmin - r_lo) {
                    r_sym_lo
                } else {
                    SymBound::constant(cmin, n_in)
                };
                let (span, slope) = (r_hi - r_lo, r_hi - cmin);
                let sh = span
                    .checked_mul(cmin)
                    .and_then(|t| slope.checked_mul(r_lo).and_then(|s| t.checked_sub(s)))
                    .and_then(|ec| r_sym_hi.try_scale_affine(slope, ec, span))
                    .unwrap_or_else(|| SymBound::constant(r_hi, n_in));
                (cmin, r_hi, sl, sh, ClampMode::LowSecant { r_lo, r_hi })
            } else if r_lo >= cmin && r_hi > cmax {
                let sh = if (cmax - r_lo) >= (r_hi - cmax) {
                    r_sym_hi
                } else {
                    SymBound::constant(cmax, n_in)
                };
                let (span, slope) = (r_hi - r_lo, cmax - r_lo);
                let sl = span
                    .checked_mul(r_lo)
                    .and_then(|t| slope.checked_mul(r_lo).and_then(|s| t.checked_sub(s)))
                    .and_then(|ec| r_sym_lo.try_scale_affine(slope, ec, span))
                    .unwrap_or_else(|| SymBound::constant(r_lo, n_in));
                (r_lo, cmax, sl, sh, ClampMode::HighSecant { r_lo, r_hi })
            } else {
                (
                    cmin,
                    cmax,
                    SymBound::constant(cmin, n_in),
                    SymBound::constant(cmax, n_in),
                    ClampMode::Both,
                )
            };

            let mut y_lo = y_sym_lo
                .eval_min(box_bounds)
                .map_or(y_lo_raw, |s| y_lo_raw.max(s).clamp(cmin, cmax));
            let mut y_hi = y_sym_hi
                .eval_max(box_bounds)
                .map_or(y_hi_raw, |s| y_hi_raw.min(s).clamp(cmin, cmax));
            for c in cuts {
                if let Some(s) = c.lower_bound_on(&y_sym_lo) {
                    y_lo = y_lo.max(s.clamp(cmin, cmax));
                }
                if let Some(s) = c.upper_bound_on(&y_sym_hi) {
                    y_hi = y_hi.min(s.clamp(cmin, cmax));
                }
            }
            next_lo.push(y_lo);
            next_hi.push(y_hi);
            next_sym_lo.push(y_sym_lo.clone());
            next_sym_hi.push(y_sym_hi.clone());
            recs.push(NeuronRec {
                acc_lo,
                acc_hi,
                q_lo,
                q_hi,
                r_lo,
                r_hi,
                y_lo,
                y_hi,
                y_sym_lo,
                y_sym_hi,
                relu_mode,
                clamp_mode,
            });
            if y_lo > y_hi {
                layers_rec.push(recs);
                return TraceResult {
                    leaf: Some(LeafProof {
                        ibp_only: false,
                        layers: layers_rec,
                        reason: PruneReason::EmptyNeuron {
                            layer: l_idx,
                            neuron: o_idx,
                        },
                    }),
                    layers: Vec::new(),
                    best_split: None,
                    guide_sym: None,
                };
            }
        }
        prev_lo = next_lo;
        prev_hi = next_hi;
        prev_sym_lo = next_sym_lo;
        prev_sym_hi = next_sym_hi;
        layers_rec.push(recs);
    }

    let (mut worst_margin, mut guide_sym) = (i128::MAX, None);
    for clause in &unsafe_prop.clauses {
        let (mut ibp_min, mut sym_lhs, mut sym_ok) = (0i128, SymBound::constant(0, n_in), true);
        for (j, &c_i64) in clause.coeffs.iter().enumerate() {
            let c = c_i64 as i128;
            if c > 0 {
                ibp_min += c * prev_lo[j];
                sym_ok = sym_ok && sym_lhs.try_add_scaled(c, &prev_sym_lo[j]);
            } else if c < 0 {
                ibp_min += c * prev_hi[j];
                sym_ok = sym_ok && sym_lhs.try_add_scaled(c, &prev_sym_hi[j]);
            }
        }
        let mut lhs_min = ibp_min;
        if sym_ok {
            if let Some(s) = sym_lhs.eval_min(box_bounds) {
                lhs_min = lhs_min.max(s);
            }
            for c in cuts {
                if let Some(s) = c.lower_bound_on(&sym_lhs) {
                    lhs_min = lhs_min.max(s);
                }
            }
        }
        let margin = lhs_min - clause.rhs as i128;
        if margin > 0 {
            return TraceResult {
                leaf: Some(LeafProof {
                    ibp_only: false,
                    layers: layers_rec,
                    reason: PruneReason::ClauseViolated,
                }),
                layers: Vec::new(),
                best_split: None,
                guide_sym: None,
            };
        }
        if margin < worst_margin {
            worst_margin = margin;
            guide_sym = sym_ok.then_some(sym_lhs);
        }
    }
    TraceResult {
        leaf: None,
        layers: layers_rec,
        best_split,
        guide_sym,
    }
}

mod export;
pub use export::export_qdq_lean4;
