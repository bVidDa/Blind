//! Zero-`axiom`, Zero-`sorry` Lean 4.36.0 Exporter for Signed `INT8 QDQ` Neural Networks.
//!
//! Emits standalone zero-Mathlib Lean 4.36.0 proof modules (`namespace BlindQdq ... end BlindQdq`)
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
const LEAN4_PRELUDE: &str = "\
namespace BlindQdq

def qdqShift (acc off d : Int) : Int := (acc + off) / d
def qdqRelu (q : Int) : Int := if q < 0 then 0 else q
def qdqClamp (r cmin cmax : Int) : Int :=
  if r < cmin then cmin else if r > cmax then cmax else r

theorem qdqShift_eq_fdiv (acc off d : Int) (hd : 0 < d) :
    qdqShift acc off d = Int.fdiv (acc + off) d := by
  unfold qdqShift; exact (Int.fdiv_eq_ediv_of_nonneg (acc + off) (by omega)).symm

theorem qdqShift_neg_unit_check :
    qdqShift (-1) 0 2 = -1 ∧ qdqShift (-1) 1 2 = 0 ∧
    qdqShift (-3) 0 2 = -2 ∧ qdqShift (-3) 1 2 = -1 ∧
    qdqShift (-129) 0 4 = -33 ∧ qdqShift (-129) 2 4 = -32 := by decide

theorem qdqShift_bounds (acc off d lo hi : Int) (hd : 0 < d) (hlo : lo ≤ acc) (hhi : acc ≤ hi) :
    qdqShift lo off d ≤ qdqShift acc off d ∧ qdqShift acc off d ≤ qdqShift hi off d := by
  unfold qdqShift; exact ⟨Int.ediv_le_ediv (by omega) (by omega), Int.ediv_le_ediv (by omega) (by omega)⟩

theorem qdqShift_bounds_const (acc off d lo hi qlo qhi : Int) (hd : 0 < d)
    (hlo : lo ≤ acc) (hhi : acc ≤ hi) (hql : qlo = (lo + off) / d) (hqh : qhi = (hi + off) / d) :
    qlo ≤ qdqShift acc off d ∧ qdqShift acc off d ≤ qhi := by
  subst hql; subst hqh; exact qdqShift_bounds acc off d lo hi hd hlo hhi

theorem qdqShift_linear (acc off d : Int) (hd : 0 < d) :
    d * qdqShift acc off d ≤ acc + off ∧ acc + off ≤ d * qdqShift acc off d + (d - 1) := by
  unfold qdqShift
  have h1 := Int.mul_ediv_add_emod (acc + off) d
  have h2 := Int.emod_nonneg (acc + off) (by omega : d ≠ 0)
  have h3 := Int.emod_lt_of_pos (acc + off) hd; omega

theorem relu_bounds (q lo hi : Int) (hlo : lo ≤ q) (hhi : q ≤ hi) :
    qdqRelu lo ≤ qdqRelu q ∧ qdqRelu q ≤ qdqRelu hi := by unfold qdqRelu; omega

theorem relu_bounds_const (q lo hi rlo rhi : Int)
    (hlo : lo ≤ q) (hhi : q ≤ hi) (hrl : rlo = qdqRelu lo) (hrh : rhi = qdqRelu hi) :
    rlo ≤ qdqRelu q ∧ qdqRelu q ≤ rhi := by subst hrl; subst hrh; exact relu_bounds q lo hi hlo hhi

theorem relu_eq_of_nonneg (q : Int) (h : 0 ≤ q) : qdqRelu q = q := by unfold qdqRelu; omega
theorem relu_eq_zero_of_nonpos (q : Int) (h : q ≤ 0) : qdqRelu q = 0 := by unfold qdqRelu; omega

theorem relu_triangle (q lo hi : Int) (hlo : lo ≤ q) (hhi : q ≤ hi) (hln : lo < 0) (hhp : 0 < hi) :
    0 ≤ qdqRelu q ∧ q ≤ qdqRelu q ∧ (hi - lo) * qdqRelu q ≤ hi * (q - lo) := by
  unfold qdqRelu; split
  · refine ⟨by omega, by omega, ?_⟩
    have h1 : 0 ≤ hi * (q - lo) := Int.mul_nonneg (by omega) (by omega); omega
  · refine ⟨by omega, by omega, ?_⟩
    have h2 : 0 ≤ (-lo) * (hi - q) := Int.mul_nonneg (by omega) (by omega)
    have h3 : (hi - lo) * q + (-lo) * (hi - q) = hi * (q - lo) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul]
      have hcomm : lo * hi = hi * lo := Int.mul_comm lo hi; omega
    omega

theorem clamp_bounds (r lo hi cmin cmax : Int) (hlo : lo ≤ r) (hhi : r ≤ hi) (hc : cmin ≤ cmax) :
    qdqClamp lo cmin cmax ≤ qdqClamp r cmin cmax ∧ qdqClamp r cmin cmax ≤ qdqClamp hi cmin cmax := by
  unfold qdqClamp; omega

theorem clamp_bounds_const (r lo hi cmin cmax ylo yhi : Int) (hlo : lo ≤ r) (hhi : r ≤ hi)
    (hc : cmin ≤ cmax) (hyl : ylo = qdqClamp lo cmin cmax) (hyh : yhi = qdqClamp hi cmin cmax) :
    ylo ≤ qdqClamp r cmin cmax ∧ qdqClamp r cmin cmax ≤ yhi := by
  subst hyl; subst hyh; exact clamp_bounds r lo hi cmin cmax hlo hhi hc

theorem clamp_eq_min (r cmin cmax : Int) (h : r ≤ cmin) (hc : cmin ≤ cmax) :
    qdqClamp r cmin cmax = cmin := by unfold qdqClamp; omega
theorem clamp_eq_max (r cmin cmax : Int) (h : cmax ≤ r) (hc : cmin ≤ cmax) :
    qdqClamp r cmin cmax = cmax := by unfold qdqClamp; omega
theorem clamp_eq_of_in_range (r cmin cmax : Int) (hlo : cmin ≤ r) (hhi : r ≤ cmax) :
    qdqClamp r cmin cmax = r := by unfold qdqClamp; omega

theorem clamp_low_secant (r lo hi cmin cmax : Int) (hlo : lo ≤ r) (hhi : r ≤ hi)
    (hlc : lo < cmin) (hcm : cmin < hi) (hhc : hi ≤ cmax) :
    cmin ≤ qdqClamp r cmin cmax ∧ r ≤ qdqClamp r cmin cmax ∧
    (hi - lo) * qdqClamp r cmin cmax ≤ (hi - cmin) * r + ((hi - lo) * cmin - (hi - cmin) * lo) := by
  unfold qdqClamp; split
  · refine ⟨by omega, by omega, ?_⟩
    have h1 : 0 ≤ (hi - cmin) * (r - lo) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (hi - cmin) * (r - lo) = (hi - cmin) * r - (hi - cmin) * lo := Int.mul_sub _ _ _; omega
  · split
    · omega
    · refine ⟨by omega, by omega, ?_⟩
      have h1 : 0 ≤ (cmin - lo) * (hi - r) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (hi - lo) * r + (cmin - lo) * (hi - r) = (hi - cmin) * r + ((hi - lo) * cmin - (hi - cmin) * lo) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have := Int.mul_comm cmin hi; have := Int.mul_comm lo hi; have := Int.mul_comm cmin lo; omega
      omega

theorem clamp_high_secant (r lo hi cmin cmax : Int) (hlo : lo ≤ r) (hhi : r ≤ hi)
    (hlc : cmin ≤ lo) (hcm : lo < cmax) (hhc : cmax < hi) :
    qdqClamp r cmin cmax ≤ cmax ∧ qdqClamp r cmin cmax ≤ r ∧
    (cmax - lo) * r + ((hi - lo) * lo - (cmax - lo) * lo) ≤ (hi - lo) * qdqClamp r cmin cmax := by
  unfold qdqClamp; split
  · omega
  · split
    · refine ⟨by omega, by omega, ?_⟩
      have h1 : 0 ≤ (cmax - lo) * (hi - r) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (cmax - lo) * (hi - r) = (cmax - lo) * hi - (cmax - lo) * r := Int.mul_sub _ _ _
      have h3 : (hi - lo) * cmax - ((cmax - lo) * hi + ((hi - lo) * lo - (cmax - lo) * lo)) = 0 := by
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have := Int.mul_comm cmax hi; have := Int.mul_comm lo cmax; have := Int.mul_comm lo hi; omega
      omega
    · refine ⟨by omega, by omega, ?_⟩
      have h1 : 0 ≤ (hi - cmax) * (r - lo) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (hi - lo) * r - (hi - cmax) * (r - lo) = (cmax - lo) * r + ((hi - lo) * lo - (cmax - lo) * lo) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have := Int.mul_comm cmax lo; have := Int.mul_comm hi lo; omega
      omega

";

#[inline]
const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

#[inline]
fn div_ceil_pos(num: i128, denom: i128) -> i128 {
    let q = num.div_euclid(denom);
    if num.rem_euclid(denom) == 0 { q } else { q + 1 }
}

/// Exact integer affine form `denom * z >= / <= sum_i coeffs[i] * x_i + constant` (`denom >= 1`).
#[derive(Clone, Debug)]
struct SymBound { denom: i128, coeffs: Vec<i128>, constant: i128 }

impl SymBound {
    fn constant(val: i128, n_in: usize) -> Self { Self { denom: 1, coeffs: vec![0; n_in], constant: val } }
    fn input(idx: usize, n_in: usize) -> Self {
        let mut coeffs = vec![0; n_in];
        coeffs[idx] = 1;
        Self { denom: 1, coeffs, constant: 0 }
    }
    fn normalize(&mut self) {
        if self.denom <= 1 { return; }
        let mut g = gcd_u128(self.denom.unsigned_abs(), self.constant.unsigned_abs());
        for &c in &self.coeffs {
            if g == 1 { return; }
            g = gcd_u128(g, c.unsigned_abs());
        }
        if g > 1 {
            let gi = g as i128;
            self.denom /= gi;
            self.constant /= gi;
            for c in &mut self.coeffs { *c /= gi; }
        }
    }
    fn try_add_scaled(&mut self, weight: i128, other: &Self) -> bool {
        if weight == 0 { return true; }
        let g = gcd_u128(self.denom.unsigned_abs(), other.denom.unsigned_abs()) as i128;
        let (m1, m2) = (other.denom / g, self.denom / g);
        let Some(new_d) = self.denom.checked_mul(m1).filter(|&d| d <= MAX_SYM_DENOM) else { return false };
        let Some(wm2) = weight.checked_mul(m2) else { return false };
        let Some(new_const) = self.constant.checked_mul(m1)
            .and_then(|c1| other.constant.checked_mul(wm2).and_then(|c2| c1.checked_add(c2)))
        else { return false };
        let mut new_coeffs = Vec::with_capacity(self.coeffs.len());
        for (&a, &b) in self.coeffs.iter().zip(other.coeffs.iter()) {
            let Some(s) = a.checked_mul(m1).and_then(|t1| b.checked_mul(wm2).and_then(|t2| t1.checked_add(t2)))
            else { return false };
            new_coeffs.push(s);
        }
        self.denom = new_d; self.constant = new_const; self.coeffs = new_coeffs;
        self.normalize();
        true
    }
    fn try_scale_affine(&self, num_scale: i128, extra_const: i128, extra_denom: i128) -> Option<Self> {
        let new_d = self.denom.checked_mul(extra_denom).filter(|&d| d <= MAX_SYM_DENOM)?;
        let ec = extra_const.checked_mul(self.denom)?;
        let new_const = self.constant.checked_mul(num_scale)?.checked_add(ec)?;
        let mut new_coeffs = Vec::with_capacity(self.coeffs.len());
        for &a in &self.coeffs { new_coeffs.push(a.checked_mul(num_scale)?); }
        let mut out = Self { denom: new_d, coeffs: new_coeffs, constant: new_const };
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
        Some(if is_min { div_ceil_pos(acc, self.denom) } else { acc.div_euclid(self.denom) })
    }
    fn eval_min(&self, b: &[(i128, i128)]) -> Option<i128> { self.eval_ext(b, true) }
    fn eval_max(&self, b: &[(i128, i128)]) -> Option<i128> { self.eval_ext(b, false) }
}

/// Active linear cut `sum_i coeffs[i] * x_i + constant <= 0` from an ancestor neuron split.
#[derive(Clone, Debug)]
struct LinearCut { coeffs: Vec<i128>, constant: i128 }

impl LinearCut {
    fn lower_bound_on(&self, b: &SymBound) -> Option<i128> {
        let (p, q) = prop_ratio(&b.coeffs, &self.coeffs, true)?;
        let num = b.constant.checked_mul(q)?.checked_add(self.constant.checked_mul(p)?)?;
        Some(div_ceil_pos(num, b.denom.checked_mul(q)?))
    }
    fn upper_bound_on(&self, b: &SymBound) -> Option<i128> {
        let (p, q) = prop_ratio(&b.coeffs, &self.coeffs, false)?;
        let num = b.constant.checked_mul(q)?.checked_sub(self.constant.checked_mul(p)?)?;
        Some(num.div_euclid(b.denom.checked_mul(q)?))
    }
}

fn prop_ratio(a: &[i128], b: &[i128], negate_b: bool) -> Option<(i128, i128)> {
    let mut ratio: Option<(i128, i128)> = None;
    for (&ai, &bi_raw) in a.iter().zip(b.iter()) {
        let bi = if negate_b { bi_raw.checked_neg()? } else { bi_raw };
        if ai == 0 && bi == 0 { continue; }
        if ai == 0 || bi == 0 || (ai > 0) != (bi > 0) { return None; }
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
enum ReluMode { None, Active, Inactive, Unstable { q_lo: i128, q_hi: i128 } }

#[derive(Clone, Copy, Debug)]
enum ClampMode {
    Min, Max, InRange,
    LowSecant { r_lo: i128, r_hi: i128 },
    HighSecant { r_lo: i128, r_hi: i128 },
    Both,
}

#[derive(Clone, Debug)]
struct NeuronRec {
    acc_lo: i128, acc_hi: i128, q_lo: i128, q_hi: i128,
    r_lo: i128, r_hi: i128, y_lo: i128, y_hi: i128,
    y_sym_lo: SymBound, y_sym_hi: SymBound,
    relu_mode: ReluMode, clamp_mode: ClampMode,
}

impl NeuronRec {
    fn ibp(acc: (i128, i128), q: (i128, i128), r: (i128, i128), y: (i128, i128), n_in: usize) -> Self {
        let z = SymBound::constant(0, n_in);
        Self {
            acc_lo: acc.0, acc_hi: acc.1, q_lo: q.0, q_hi: q.1, r_lo: r.0, r_hi: r.1,
            y_lo: y.0, y_hi: y.1, y_sym_lo: z.clone(), y_sym_hi: z,
            relu_mode: ReluMode::None, clamp_mode: ClampMode::InRange,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum PruneReason { EmptyNeuron { layer: usize, neuron: usize }, ClauseViolated }

#[derive(Clone, Debug)]
struct LeafProof { ibp_only: bool, layers: Vec<Vec<NeuronRec>>, reason: PruneReason }

#[derive(Clone, Debug)]
struct SplitChild {
    cut: Option<LinearCut>,
    tightened: Vec<(usize, i128, i128)>,
    tree: Option<Box<ProofTree>>,
}

#[derive(Clone, Debug)]
struct SplitNeuronInfo {
    layer: usize, neuron: usize, threshold: i128,
    prefix_layers: Vec<Vec<NeuronRec>>,
    q_sym_lo: SymBound, q_sym_hi: SymBound,
    left: SplitChild, right: SplitChild,
}

#[derive(Clone, Debug)]
enum ProofTree {
    Leaf(LeafProof),
    SplitNeuron(Box<SplitNeuronInfo>),
    SplitInput { dim: usize, mid: i128, left: Box<ProofTree>, right: Box<ProofTree> },
}

struct UnstableChoice {
    layer: usize, neuron: usize, threshold: i128, instability: i128,
    q_sym_lo: SymBound, q_sym_hi: SymBound,
}

struct TraceResult {
    leaf: Option<LeafProof>,
    layers: Vec<Vec<NeuronRec>>,
    best_split: Option<UnstableChoice>,
    guide_sym: Option<SymBound>,
}

fn find_override(ov: &[(usize, usize, i128, i128)], l: usize, n: usize) -> Option<(i128, i128)> {
    ov.iter().find(|&&(ol, on, _, _)| ol == l && on == n).map(|&(_, _, lo, hi)| (lo, hi))
}

fn merge_override(
    ov: &[(usize, usize, i128, i128)], l: usize, n: usize, add_lo: Option<i128>, add_hi: Option<i128>,
) -> Option<Vec<(usize, usize, i128, i128)>> {
    let mut out = ov.to_vec();
    if let Some(e) = out.iter_mut().find(|e| e.0 == l && e.1 == n) {
        if let Some(lo) = add_lo { e.2 = e.2.max(lo); }
        if let Some(hi) = add_hi { e.3 = e.3.min(hi); }
        if e.2 > e.3 { return None; }
    } else {
        let (lo, hi) = (add_lo.unwrap_or(i128::MIN / 4), add_hi.unwrap_or(i128::MAX / 4));
        if lo > hi { return None; }
        out.push((l, n, lo, hi));
    }
    Some(out)
}

fn fbbt_tighten_le(coeffs: &[i128], constant: i128, box_bounds: &mut [(i128, i128)]) -> bool {
    let mut min_all = constant;
    for (&a, &(lo, hi)) in coeffs.iter().zip(box_bounds.iter()) {
        if a != 0 {
            let Some(term) = a.checked_mul(if a > 0 { lo } else { hi }) else { return true };
            let Some(next) = min_all.checked_add(term) else { return true };
            min_all = next;
        }
    }
    if min_all > 0 { return false; }
    for (&a, bnd) in coeffs.iter().zip(box_bounds.iter_mut()) {
        if a == 0 { continue; }
        let Some(self_min) = a.checked_mul(if a > 0 { bnd.0 } else { bnd.1 }) else { continue };
        let Some(slack) = min_all.checked_sub(self_min).and_then(i128::checked_neg) else { continue };
        if a > 0 { bnd.1 = bnd.1.min(slack.div_euclid(a)); }
        else if let (Some(ns), Some(pa)) = (slack.checked_neg(), a.checked_neg()) {
            bnd.0 = bnd.0.max(div_ceil_pos(ns, pa));
        }
        if bnd.0 > bnd.1 { return false; }
    }
    true
}

fn try_pure_ibp_leaf(
    net: &QdqNetwork, unsafe_prop: &QdqUnsafeProperty,
    box_bounds: &[(i128, i128)], q_overrides: &[(usize, usize, i128, i128)],
) -> Option<LeafProof> {
    let n_in = net.input_dim();
    let mut prev: Vec<(i128, i128)> = box_bounds.to_vec();
    let mut layers_rec = Vec::with_capacity(net.layers.len());
    for (l_idx, layer) in net.layers.iter().enumerate() {
        let (mut next, mut recs) = (Vec::with_capacity(layer.out_dim()), Vec::with_capacity(layer.out_dim()));
        let (cmin, cmax) = (layer.clamp_min as i128, layer.clamp_max as i128);
        for (o_idx, row) in layer.weights.iter().enumerate() {
            let b = layer.bias[o_idx] as i128;
            let (mut acc_lo, mut acc_hi) = (b, b);
            for (&w_i64, &(plo, phi)) in row.iter().zip(prev.iter()) {
                let w = w_i64 as i128;
                if w > 0 { acc_lo += w * plo; acc_hi += w * phi; }
                else if w < 0 { acc_lo += w * phi; acc_hi += w * plo; }
            }
            let mut q_lo = shift_qdq(acc_lo, layer.shift, layer.round_half_up);
            let mut q_hi = shift_qdq(acc_hi, layer.shift, layer.round_half_up);
            if let Some((ov_lo, ov_hi)) = find_override(q_overrides, l_idx, o_idx) {
                q_lo = q_lo.max(ov_lo); q_hi = q_hi.min(ov_hi);
            }
            if q_lo > q_hi {
                recs.push(NeuronRec::ibp((acc_lo, acc_hi), (q_lo, q_hi), (0, 0), (0, 0), n_in));
                layers_rec.push(recs);
                return Some(LeafProof {
                    ibp_only: true, layers: layers_rec,
                    reason: PruneReason::EmptyNeuron { layer: l_idx, neuron: o_idx },
                });
            }
            let (r_lo, r_hi) = if layer.apply_relu { (q_lo.max(0), q_hi.max(0)) } else { (q_lo, q_hi) };
            let (y_lo, y_hi) = (r_lo.clamp(cmin, cmax), r_hi.clamp(cmin, cmax));
            next.push((y_lo, y_hi));
            recs.push(NeuronRec::ibp((acc_lo, acc_hi), (q_lo, q_hi), (r_lo, r_hi), (y_lo, y_hi), n_in));
        }
        prev = next; layers_rec.push(recs);
    }
    for clause in &unsafe_prop.clauses {
        let mut lhs_min = 0i128;
        for (&c_i64, &(ylo, yhi)) in clause.coeffs.iter().zip(prev.iter()) {
            let c = c_i64 as i128;
            if c > 0 { lhs_min += c * ylo; } else if c < 0 { lhs_min += c * yhi; }
        }
        if lhs_min > clause.rhs as i128 {
            return Some(LeafProof { ibp_only: true, layers: layers_rec, reason: PruneReason::ClauseViolated });
        }
    }
    None
}

#[allow(clippy::too_many_lines)]
fn trace_box(
    net: &QdqNetwork, unsafe_prop: &QdqUnsafeProperty, box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)], cuts: &[LinearCut],
) -> TraceResult {
    if let Some(leaf) = try_pure_ibp_leaf(net, unsafe_prop, box_bounds, q_overrides) {
        return TraceResult { leaf: Some(leaf), layers: Vec::new(), best_split: None, guide_sym: None };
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
            let (mut acc_sym_lo, mut acc_sym_hi) = (SymBound::constant(b, n_in), SymBound::constant(b, n_in));
            let (mut slo_ok, mut shi_ok) = (true, true);
            for (j, &w_i64) in row.iter().enumerate() {
                let w = w_i64 as i128;
                if w > 0 {
                    acc_lo += w * prev_lo[j]; acc_hi += w * prev_hi[j];
                    slo_ok = slo_ok && acc_sym_lo.try_add_scaled(w, &prev_sym_lo[j]);
                    shi_ok = shi_ok && acc_sym_hi.try_add_scaled(w, &prev_sym_hi[j]);
                } else if w < 0 {
                    acc_lo += w * prev_hi[j]; acc_hi += w * prev_lo[j];
                    slo_ok = slo_ok && acc_sym_lo.try_add_scaled(w, &prev_sym_hi[j]);
                    shi_ok = shi_ok && acc_sym_hi.try_add_scaled(w, &prev_sym_lo[j]);
                }
            }
            if slo_ok {
                if let Some(s) = acc_sym_lo.eval_min(box_bounds) { acc_lo = acc_lo.max(s); }
                for c in cuts { if let Some(s) = c.lower_bound_on(&acc_sym_lo) { acc_lo = acc_lo.max(s); } }
            } else { acc_sym_lo = SymBound::constant(acc_lo, n_in); }
            if shi_ok {
                if let Some(s) = acc_sym_hi.eval_max(box_bounds) { acc_hi = acc_hi.min(s); }
                for c in cuts { if let Some(s) = c.upper_bound_on(&acc_sym_hi) { acc_hi = acc_hi.min(s); } }
            } else { acc_sym_hi = SymBound::constant(acc_hi, n_in); }

            let mut q_lo = shift_qdq(acc_lo, layer.shift, layer.round_half_up);
            let mut q_hi = shift_qdq(acc_hi, layer.shift, layer.round_half_up);
            let mut q_sym_lo = if layer.shift == 0 { acc_sym_lo } else {
                acc_sym_lo.try_scale_affine(1, round_off - (d_shift - 1), d_shift)
                    .unwrap_or_else(|| SymBound::constant(q_lo, n_in))
            };
            let mut q_sym_hi = if layer.shift == 0 { acc_sym_hi } else {
                acc_sym_hi.try_scale_affine(1, round_off, d_shift)
                    .unwrap_or_else(|| SymBound::constant(q_hi, n_in))
            };
            if let Some(s) = q_sym_lo.eval_min(box_bounds) { q_lo = q_lo.max(s); }
            if let Some(s) = q_sym_hi.eval_max(box_bounds) { q_hi = q_hi.min(s); }
            for c in cuts {
                if let Some(s) = c.lower_bound_on(&q_sym_lo) { q_lo = q_lo.max(s); }
                if let Some(s) = c.upper_bound_on(&q_sym_hi) { q_hi = q_hi.min(s); }
            }
            if let Some((ov_lo, ov_hi)) = find_override(q_overrides, l_idx, o_idx) {
                q_lo = q_lo.max(ov_lo); q_hi = q_hi.min(ov_hi);
            }
            if acc_lo > acc_hi || q_lo > q_hi {
                recs.push(NeuronRec::ibp((acc_lo, acc_hi), (q_lo, q_hi), (0, 0), (0, 0), n_in));
                layers_rec.push(recs);
                return TraceResult {
                    leaf: Some(LeafProof {
                        ibp_only: false, layers: layers_rec,
                        reason: PruneReason::EmptyNeuron { layer: l_idx, neuron: o_idx },
                    }),
                    layers: Vec::new(), best_split: None, guide_sym: None,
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
                            layer: l_idx, neuron: o_idx, threshold, instability: instab,
                            q_sym_lo: q_sym_lo.clone(), q_sym_hi: q_sym_hi.clone(),
                        });
                    }
                }
            };
            if layer.apply_relu && q_lo < 0 && q_hi > 0 { consider(0); }
            if (!layer.apply_relu || cmin > 0) && q_lo < cmin && q_hi > cmin { consider(cmin); }
            if (!layer.apply_relu || cmax >= 0) && q_lo < cmax && q_hi > cmax { consider(cmax); }

            let (r_lo, r_hi, r_sym_lo, r_sym_hi, relu_mode) = if !layer.apply_relu {
                (q_lo, q_hi, q_sym_lo, q_sym_hi, ReluMode::None)
            } else if q_lo >= 0 {
                (q_lo, q_hi, q_sym_lo, q_sym_hi, ReluMode::Active)
            } else if q_hi <= 0 {
                (0, 0, SymBound::constant(0, n_in), SymBound::constant(0, n_in), ReluMode::Inactive)
            } else {
                let sl = if q_hi >= -q_lo { q_sym_lo } else { SymBound::constant(0, n_in) };
                let sh = q_hi.checked_mul(q_lo).and_then(i128::checked_neg)
                    .and_then(|ec| q_sym_hi.try_scale_affine(q_hi, ec, q_hi - q_lo))
                    .unwrap_or_else(|| SymBound::constant(q_hi, n_in));
                (0, q_hi, sl, sh, ReluMode::Unstable { q_lo, q_hi })
            };

            let (y_lo_raw, y_hi_raw, y_sym_lo, y_sym_hi, clamp_mode) = if r_hi <= cmin {
                (cmin, cmin, SymBound::constant(cmin, n_in), SymBound::constant(cmin, n_in), ClampMode::Min)
            } else if r_lo >= cmax {
                (cmax, cmax, SymBound::constant(cmax, n_in), SymBound::constant(cmax, n_in), ClampMode::Max)
            } else if r_lo >= cmin && r_hi <= cmax {
                (r_lo, r_hi, r_sym_lo, r_sym_hi, ClampMode::InRange)
            } else if r_lo < cmin && r_hi <= cmax {
                let sl = if (r_hi - cmin) >= (cmin - r_lo) { r_sym_lo } else { SymBound::constant(cmin, n_in) };
                let (span, slope) = (r_hi - r_lo, r_hi - cmin);
                let sh = span.checked_mul(cmin)
                    .and_then(|t| slope.checked_mul(r_lo).and_then(|s| t.checked_sub(s)))
                    .and_then(|ec| r_sym_hi.try_scale_affine(slope, ec, span))
                    .unwrap_or_else(|| SymBound::constant(r_hi, n_in));
                (cmin, r_hi, sl, sh, ClampMode::LowSecant { r_lo, r_hi })
            } else if r_lo >= cmin && r_hi > cmax {
                let sh = if (cmax - r_lo) >= (r_hi - cmax) { r_sym_hi } else { SymBound::constant(cmax, n_in) };
                let (span, slope) = (r_hi - r_lo, cmax - r_lo);
                let sl = span.checked_mul(r_lo)
                    .and_then(|t| slope.checked_mul(r_lo).and_then(|s| t.checked_sub(s)))
                    .and_then(|ec| r_sym_lo.try_scale_affine(slope, ec, span))
                    .unwrap_or_else(|| SymBound::constant(r_lo, n_in));
                (r_lo, cmax, sl, sh, ClampMode::HighSecant { r_lo, r_hi })
            } else {
                (cmin, cmax, SymBound::constant(cmin, n_in), SymBound::constant(cmax, n_in), ClampMode::Both)
            };

            let mut y_lo = y_sym_lo.eval_min(box_bounds).map_or(y_lo_raw, |s| y_lo_raw.max(s).clamp(cmin, cmax));
            let mut y_hi = y_sym_hi.eval_max(box_bounds).map_or(y_hi_raw, |s| y_hi_raw.min(s).clamp(cmin, cmax));
            for c in cuts {
                if let Some(s) = c.lower_bound_on(&y_sym_lo) { y_lo = y_lo.max(s.clamp(cmin, cmax)); }
                if let Some(s) = c.upper_bound_on(&y_sym_hi) { y_hi = y_hi.min(s.clamp(cmin, cmax)); }
            }
            next_lo.push(y_lo); next_hi.push(y_hi);
            next_sym_lo.push(y_sym_lo.clone()); next_sym_hi.push(y_sym_hi.clone());
            recs.push(NeuronRec {
                acc_lo, acc_hi, q_lo, q_hi, r_lo, r_hi, y_lo, y_hi, y_sym_lo, y_sym_hi, relu_mode, clamp_mode,
            });
            if y_lo > y_hi {
                layers_rec.push(recs);
                return TraceResult {
                    leaf: Some(LeafProof {
                        ibp_only: false, layers: layers_rec,
                        reason: PruneReason::EmptyNeuron { layer: l_idx, neuron: o_idx },
                    }),
                    layers: Vec::new(), best_split: None, guide_sym: None,
                };
            }
        }
        prev_lo = next_lo; prev_hi = next_hi; prev_sym_lo = next_sym_lo; prev_sym_hi = next_sym_hi;
        layers_rec.push(recs);
    }

    let (mut worst_margin, mut guide_sym) = (i128::MAX, None);
    for clause in &unsafe_prop.clauses {
        let (mut ibp_min, mut sym_lhs, mut sym_ok) = (0i128, SymBound::constant(0, n_in), true);
        for (j, &c_i64) in clause.coeffs.iter().enumerate() {
            let c = c_i64 as i128;
            if c > 0 { ibp_min += c * prev_lo[j]; sym_ok = sym_ok && sym_lhs.try_add_scaled(c, &prev_sym_lo[j]); }
            else if c < 0 { ibp_min += c * prev_hi[j]; sym_ok = sym_ok && sym_lhs.try_add_scaled(c, &prev_sym_hi[j]); }
        }
        let mut lhs_min = ibp_min;
        if sym_ok {
            if let Some(s) = sym_lhs.eval_min(box_bounds) { lhs_min = lhs_min.max(s); }
            for c in cuts { if let Some(s) = c.lower_bound_on(&sym_lhs) { lhs_min = lhs_min.max(s); } }
        }
        let margin = lhs_min - clause.rhs as i128;
        if margin > 0 {
            return TraceResult {
                leaf: Some(LeafProof { ibp_only: false, layers: layers_rec, reason: PruneReason::ClauseViolated }),
                layers: Vec::new(), best_split: None, guide_sym: None,
            };
        }
        if margin < worst_margin { worst_margin = margin; guide_sym = sym_ok.then_some(sym_lhs); }
    }
    TraceResult { leaf: None, layers: layers_rec, best_split, guide_sym }
}

struct BabEnv<'a> { net: &'a QdqNetwork, prop: &'a QdqUnsafeProperty, remaining: usize }

fn build_neuron_child(
    env: &mut BabEnv<'_>, box_bounds: &[(i128, i128)], q_overrides: &[(usize, usize, i128, i128)],
    cuts: &[LinearCut], loc: (usize, usize), ov_bounds: (Option<i128>, Option<i128>),
    cut: Option<LinearCut>,
) -> Option<SplitChild> {
    let mut cbox = box_bounds.to_vec();
    let ok = cut.as_ref().is_none_or(|c| fbbt_tighten_le(&c.coeffs, c.constant, &mut cbox));
    let tightened: Vec<(usize, i128, i128)> = cbox.iter().zip(box_bounds.iter()).enumerate()
        .filter(|&(_, (n, o))| n != o).map(|(i, (&(lo, hi), _))| (i, lo, hi)).collect();
    let tree = if ok {
        let ov = merge_override(q_overrides, loc.0, loc.1, ov_bounds.0, ov_bounds.1)?;
        let mut next_cuts = cuts.to_vec();
        if let Some(c) = &cut { next_cuts.push(c.clone()); }
        Some(Box::new(build_proof_tree(env, &cbox, &ov, &next_cuts)?))
    } else {
        None
    };
    Some(SplitChild { cut, tightened, tree })
}

fn build_proof_tree(
    env: &mut BabEnv<'_>, box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)], cuts: &[LinearCut],
) -> Option<ProofTree> {
    if env.remaining == 0 { return None; }
    env.remaining -= 1;
    let tr = trace_box(env.net, env.prop, box_bounds, q_overrides, cuts);
    if let Some(leaf) = tr.leaf { return Some(ProofTree::Leaf(leaf)); }

    if let Some(sp) = tr.best_split {
        let mut prefix_layers: Vec<Vec<NeuronRec>> = tr.layers[..sp.layer].to_vec();
        prefix_layers.push(tr.layers[sp.layer][..=sp.neuron].to_vec());
        let left_cut = sp.threshold.checked_mul(sp.q_sym_lo.denom)
            .and_then(|dt| sp.q_sym_lo.constant.checked_sub(dt))
            .map(|constant| LinearCut { coeffs: sp.q_sym_lo.coeffs.clone(), constant });
        let left = build_neuron_child(
            env, box_bounds, q_overrides, cuts, (sp.layer, sp.neuron), (None, Some(sp.threshold)), left_cut,
        )?;
        let right_lo = sp.threshold + 1;
        let right_cut = sp.q_sym_hi.coeffs.iter().map(|&c| c.checked_neg()).collect::<Option<Vec<_>>>()
            .and_then(|coeffs| {
                right_lo.checked_mul(sp.q_sym_hi.denom)
                    .and_then(|dr| dr.checked_sub(sp.q_sym_hi.constant))
                    .map(|constant| LinearCut { coeffs, constant })
            });
        let right = build_neuron_child(
            env, box_bounds, q_overrides, cuts, (sp.layer, sp.neuron), (Some(right_lo), None), right_cut,
        )?;
        return Some(ProofTree::SplitNeuron(Box::new(SplitNeuronInfo {
            layer: sp.layer, neuron: sp.neuron, threshold: sp.threshold, prefix_layers,
            q_sym_lo: sp.q_sym_lo, q_sym_hi: sp.q_sym_hi, left, right,
        })));
    }

    let dim = box_bounds.iter().enumerate().filter(|&(_, &(lo, hi))| lo < hi)
        .max_by_key(|&(i, &(lo, hi))| {
            let sens = tr.guide_sym.as_ref().map_or(1, |g| g.coeffs[i].abs().saturating_add(1));
            (hi - lo).saturating_mul(sens)
        }).map(|(i, _)| i)?;
    let (lo, hi) = box_bounds[dim];
    let mid = lo + (hi - lo) / 2;
    let (mut left_box, mut right_box) = (box_bounds.to_vec(), box_bounds.to_vec());
    left_box[dim].1 = mid;
    right_box[dim].0 = mid + 1;
    let left = Box::new(build_proof_tree(env, &left_box, q_overrides, cuts)?);
    let right = Box::new(build_proof_tree(env, &right_box, q_overrides, cuts)?);
    Some(ProofTree::SplitInput { dim, mid, left, right })
}

// ---------------------------------------------------------------------------
// Lean 4.36.0 Code Emission
// ---------------------------------------------------------------------------

fn fmt_arg(v: i128) -> String { if v < 0 { format!("({v})") } else { v.to_string() } }
fn fmt_linear(bias: i128, coeffs: &[i128], vars: &[String]) -> String {
    let (mut out, mut any) = (String::new(), false);
    if bias != 0 { let _ = write!(out, "{bias}"); any = true; }
    for (&c, v) in coeffs.iter().zip(vars.iter()) {
        if c == 0 { continue; }
        match (any, c) {
            (false, 1) => out.push_str(v),
            (false, -1) => { let _ = write!(out, "-{v}"); }
            (false, _) => { let _ = write!(out, "{} * {v}", fmt_arg(c)); }
            (true, 1) => { let _ = write!(out, " + {v}"); }
            (true, -1) => { let _ = write!(out, " - {v}"); }
            (true, c) if c > 0 => { let _ = write!(out, " + {c} * {v}"); }
            (true, c) => { let _ = write!(out, " - {} * {v}", c.unsigned_abs()); }
        }
        any = true;
    }
    if !any { out.push('0'); }
    out
}
fn fmt_sym_le(sym: &SymBound, var: &str, x_vars: &[String], is_lower: bool) -> String {
    let lhs = if sym.denom == 1 { var.to_string() } else { format!("{} * {var}", sym.denom) };
    let rhs = fmt_linear(sym.constant, &sym.coeffs, x_vars);
    if is_lower { format!("{rhs} ≤ {lhs}") } else { format!("{lhs} ≤ {rhs}") }
}
fn layer_prev_vars(l: usize, n_in: usize, prev_dim: usize) -> Vec<String> {
    if l == 0 { (0..n_in).map(|i| format!("x{i}")).collect() }
    else { (0..prev_dim).map(|j| format!("l{}.y{j}", l - 1)).collect() }
}
fn neuron_acc_expr(net: &QdqNetwork, l: usize, o: usize) -> String {
    let layer = &net.layers[l];
    let prev_dim = if l == 0 { net.input_dim() } else { net.layers[l - 1].out_dim() };
    let pvars = layer_prev_vars(l, net.input_dim(), prev_dim);
    let coeffs: Vec<i128> = layer.weights[o].iter().map(|&w| w as i128).collect();
    fmt_linear(layer.bias[o] as i128, &coeffs, &pvars)
}

fn emit_network_defs(s: &mut String, net: &QdqNetwork) {
    let n_in = net.input_dim();
    let x_vars: Vec<String> = (0..n_in).map(|i| format!("x{i}")).collect();
    for (l, layer) in net.layers.iter().enumerate() {
        let _ = writeln!(s, "structure Layer{l}Out where");
        for o in 0..layer.out_dim() { let _ = writeln!(s, "  y{o} : Int"); }
        let prev_dim = if l == 0 { n_in } else { net.layers[l - 1].out_dim() };
        let params: Vec<String> = if l == 0 { x_vars.clone() } else { (0..prev_dim).map(|j| format!("h{j}")).collect() };
        let _ = writeln!(s, "\ndef evalLayer{l} ({} : Int) : Layer{l}Out :=", params.join(" "));
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (fmt_arg(layer.clamp_min as i128), fmt_arg(layer.clamp_max as i128));
        for (o, row) in layer.weights.iter().enumerate() {
            let coeffs: Vec<i128> = row.iter().map(|&w| w as i128).collect();
            let acc = fmt_linear(layer.bias[o] as i128, &coeffs, &params);
            let q = format!("qdqShift ({acc}) {} {}", fmt_arg(round_off), fmt_arg(d_shift));
            let r = if layer.apply_relu { format!("qdqRelu ({q})") } else { q };
            let (pre, suf) = (if o == 0 { "  { " } else { "  , " }, if o + 1 == layer.out_dim() { " }" } else { "" });
            let _ = writeln!(s, "{pre}y{o} := qdqClamp ({r}) {cmin} {cmax}{suf}");
        }
        s.push('\n');
    }
    let last_l = net.layers.len() - 1;
    let _ = writeln!(s, "def evalNet ({} : Int) : Layer{last_l}Out :=", x_vars.join(" "));
    for l in 0..net.layers.len() {
        let args = if l == 0 { x_vars.join(" ") } else {
            (0..net.layers[l - 1].out_dim()).map(|j| format!("l{}.y{j}", l - 1)).collect::<Vec<_>>().join(" ")
        };
        if l + 1 < net.layers.len() { let _ = writeln!(s, "  let l{l} := evalLayer{l} {args}"); }
        else { let _ = writeln!(s, "  evalLayer{l} {args}\n"); }
    }
}

struct EmitCtx<'a> { net: &'a QdqNetwork, x_vars: Vec<String>, scope_id: usize }
impl<'a> EmitCtx<'a> { fn next_id(&mut self) -> usize { self.scope_id += 1; self.scope_id } }

fn emit_ibp_neuron(
    s: &mut String, ctx: &EmitCtx<'_>, loc: (usize, usize), rec: &NeuronRec, pad: &str, tag: usize, is_empty: bool,
) {
    let (l, o) = loc;
    let layer = &ctx.net.layers[l];
    let acc = neuron_acc_expr(ctx.net, l, o);
    let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
    let (qrl, qrh) = (shift_qdq(rec.acc_lo, layer.shift, layer.round_half_up), shift_qdq(rec.acc_hi, layer.shift, layer.round_half_up));
    if is_empty {
        let _ = writeln!(s, "{pad}have hacc : {} ≤ ({acc}) ∧ ({acc}) ≤ {} := by omega", rec.acc_lo, rec.acc_hi);
        let _ = writeln!(s, "{pad}have hq := qdqShift_bounds_const ({acc}) {} {} {} {} {} {} (by decide) hacc.1 hacc.2 (by decide) (by decide)",
            fmt_arg(round_off), fmt_arg(d_shift), fmt_arg(rec.acc_lo), fmt_arg(rec.acc_hi), fmt_arg(qrl), fmt_arg(qrh));
        let _ = writeln!(s, "{pad}rw [hq_{l}_{o}] at hq; omega");
        return;
    }
    let _ = writeln!(s, "{pad}have hyb{tag}_{l}_{o} : {} ≤ l{l}.y{o} ∧ l{l}.y{o} ≤ {} := by", rec.y_lo, rec.y_hi);
    let _ = writeln!(s, "{pad}  have hacc : {} ≤ ({acc}) ∧ ({acc}) ≤ {} := by omega", rec.acc_lo, rec.acc_hi);
    let _ = writeln!(s, "{pad}  have hq0 := qdqShift_bounds_const ({acc}) {} {} {} {} {} {} (by decide) hacc.1 hacc.2 (by decide) (by decide)",
        fmt_arg(round_off), fmt_arg(d_shift), fmt_arg(rec.acc_lo), fmt_arg(rec.acc_hi), fmt_arg(qrl), fmt_arg(qrh));
    let _ = writeln!(s, "{pad}  rw [hq_{l}_{o}] at hq0");
    let _ = writeln!(s, "{pad}  have hq : {} ≤ q_{l}_{o} ∧ q_{l}_{o} ≤ {} := by omega", rec.q_lo, rec.q_hi);
    let r_var = if layer.apply_relu {
        let _ = writeln!(s, "{pad}  have hr := relu_bounds_const q_{l}_{o} {} {} {} {} hq.1 hq.2 (by decide) (by decide)",
            fmt_arg(rec.q_lo), fmt_arg(rec.q_hi), fmt_arg(rec.r_lo), fmt_arg(rec.r_hi));
        format!("(qdqRelu q_{l}_{o})")
    } else {
        let _ = writeln!(s, "{pad}  have hr := hq");
        format!("q_{l}_{o}")
    };
    let _ = writeln!(s, "{pad}  have hc := clamp_bounds_const {r_var} {} {} {} {} {} {} hr.1 hr.2 (by decide) (by decide) (by decide)",
        fmt_arg(rec.r_lo), fmt_arg(rec.r_hi), fmt_arg(layer.clamp_min as i128), fmt_arg(layer.clamp_max as i128),
        fmt_arg(rec.y_lo), fmt_arg(rec.y_hi));
    let _ = writeln!(s, "{pad}  rw [hy_{l}_{o}]; exact hc");
}

fn emit_sym_neuron(
    s: &mut String, ctx: &EmitCtx<'_>, loc: (usize, usize), rec: &NeuronRec, pad: &str, tag: usize, is_empty: bool,
) {
    let (l, o) = loc;
    let layer = &ctx.net.layers[l];
    let acc = neuron_acc_expr(ctx.net, l, o);
    let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
    let (cmin, cmax) = (layer.clamp_min as i128, layer.clamp_max as i128);
    let (y_var, q_var) = (format!("l{l}.y{o}"), format!("q_{l}_{o}"));
    let emit_body = |s: &mut String, ip: &str, close_false: bool| {
        let _ = writeln!(s, "{ip}have hqlin := qdqShift_linear ({acc}) {} {} (by decide)", fmt_arg(round_off), fmt_arg(d_shift));
        let _ = writeln!(s, "{ip}rw [hq_{l}_{o}] at hqlin");
        if rec.acc_lo > rec.acc_hi || rec.q_lo > rec.q_hi { let _ = writeln!(s, "{ip}omega"); return; }
        let _ = writeln!(s, "{ip}have hq_b : {} ≤ {q_var} ∧ {q_var} ≤ {} := by omega", rec.q_lo, rec.q_hi);
        let r_expr = match rec.relu_mode {
            ReluMode::None => q_var.clone(),
            ReluMode::Active => { let _ = writeln!(s, "{ip}have hr_eq := relu_eq_of_nonneg {q_var} (by omega)"); format!("(qdqRelu {q_var})") }
            ReluMode::Inactive => { let _ = writeln!(s, "{ip}have hr_eq := relu_eq_zero_of_nonpos {q_var} (by omega)"); format!("(qdqRelu {q_var})") }
            ReluMode::Unstable { q_lo, q_hi } => {
                let _ = writeln!(s, "{ip}have hr_tri := relu_triangle {q_var} {} {} hq_b.1 hq_b.2 (by decide) (by decide)", fmt_arg(q_lo), fmt_arg(q_hi));
                format!("(qdqRelu {q_var})")
            }
        };
        let _ = writeln!(s, "{ip}have hr_b : {} ≤ {r_expr} ∧ {r_expr} ≤ {} := by omega", rec.r_lo, rec.r_hi);
        match rec.clamp_mode {
            ClampMode::Min => { let _ = writeln!(s, "{ip}have hc_eq := clamp_eq_min {r_expr} {} {} (by omega) (by decide)", fmt_arg(cmin), fmt_arg(cmax)); }
            ClampMode::Max => { let _ = writeln!(s, "{ip}have hc_eq := clamp_eq_max {r_expr} {} {} (by omega) (by decide)", fmt_arg(cmin), fmt_arg(cmax)); }
            ClampMode::InRange => { let _ = writeln!(s, "{ip}have hc_eq := clamp_eq_of_in_range {r_expr} {} {} (by omega) (by omega)", fmt_arg(cmin), fmt_arg(cmax)); }
            ClampMode::LowSecant { r_lo, r_hi } => {
                let _ = writeln!(s, "{ip}have hc_sec := clamp_low_secant {r_expr} {} {} {} {} hr_b.1 hr_b.2 (by decide) (by decide) (by decide)",
                    fmt_arg(r_lo), fmt_arg(r_hi), fmt_arg(cmin), fmt_arg(cmax));
            }
            ClampMode::HighSecant { r_lo, r_hi } => {
                let _ = writeln!(s, "{ip}have hc_sec := clamp_high_secant {r_expr} {} {} {} {} hr_b.1 hr_b.2 (by decide) (by decide) (by decide)",
                    fmt_arg(r_lo), fmt_arg(r_hi), fmt_arg(cmin), fmt_arg(cmax));
            }
            ClampMode::Both => {
                let _ = writeln!(s, "{ip}have hc_b := clamp_bounds_const {r_expr} {} {} {} {} {} {} hr_b.1 hr_b.2 (by decide) (by decide) (by decide)",
                    fmt_arg(rec.r_lo), fmt_arg(rec.r_hi), fmt_arg(cmin), fmt_arg(cmax), fmt_arg(cmin), fmt_arg(cmax));
            }
        }
        let _ = writeln!(s, "{ip}rw [hy_{l}_{o}]");
        if close_false { let _ = writeln!(s, "{ip}omega"); }
        else { let _ = writeln!(s, "{ip}refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩"); }
    };
    if is_empty { emit_body(s, pad, true); return; }
    let slo = fmt_sym_le(&rec.y_sym_lo, &y_var, &ctx.x_vars, true);
    let shi = fmt_sym_le(&rec.y_sym_hi, &y_var, &ctx.x_vars, false);
    let _ = writeln!(s, "{pad}have hys{tag}_{l}_{o} : ({} ≤ {y_var} ∧ {y_var} ≤ {}) ∧ ({slo}) ∧ ({shi}) := by", rec.y_lo, rec.y_hi);
    emit_body(s, &format!("{pad}  "), false);
}

fn emit_child_branch(s: &mut String, ctx: &mut EmitCtx<'_>, child: &SplitChild, side: char, sid: usize, sub: &str) {
    if let Some(cut) = &child.cut {
        let _ = writeln!(s, "{sub}have hcut{side}_{sid} : {} ≤ 0 := by omega", fmt_linear(cut.constant, &cut.coeffs, &ctx.x_vars));
    }
    for &(dim, lo, hi) in &child.tightened {
        let _ = writeln!(s, "{sub}have htb{side}_{sid}_{dim} : {lo} ≤ x{dim} ∧ x{dim} ≤ {hi} := by omega");
    }
    match &child.tree {
        Some(t) => emit_proof_tree(s, ctx, t, sub),
        None => { let _ = writeln!(s, "{sub}omega"); }
    }
}

fn emit_proof_tree(s: &mut String, ctx: &mut EmitCtx<'_>, tree: &ProofTree, pad: &str) {
    match tree {
        ProofTree::Leaf(leaf) => {
            let tag = ctx.next_id();
            for (l, recs) in leaf.layers.iter().enumerate() {
                for (o, rec) in recs.iter().enumerate() {
                    let is_empty = matches!(leaf.reason, PruneReason::EmptyNeuron { layer, neuron } if layer == l && neuron == o);
                    if leaf.ibp_only { emit_ibp_neuron(s, ctx, (l, o), rec, pad, tag, is_empty); }
                    else { emit_sym_neuron(s, ctx, (l, o), rec, pad, tag, is_empty); }
                    if is_empty { return; }
                }
            }
            let _ = writeln!(s, "{pad}omega");
        }
        ProofTree::SplitInput { dim, mid, left, right } => {
            let sid = ctx.next_id();
            let sub = format!("{pad}  ");
            let _ = writeln!(s, "{pad}by_cases hsp_{sid} : x{dim} ≤ {mid}\n{pad}·");
            emit_proof_tree(s, ctx, left, &sub);
            let _ = writeln!(s, "{pad}· have hsp_{sid}' : {} ≤ x{dim} := by omega", mid + 1);
            emit_proof_tree(s, ctx, right, &sub);
        }
        ProofTree::SplitNeuron(info) => {
            let sid = ctx.next_id();
            let need_sym = info.left.tree.is_none() || info.right.tree.is_none()
                || !info.left.tightened.is_empty() || !info.right.tightened.is_empty()
                || info.left.cut.is_some() || info.right.cut.is_some();
            if need_sym {
                let ptag = ctx.next_id();
                for (l, recs) in info.prefix_layers.iter().enumerate() {
                    for (o, rec) in recs.iter().enumerate() {
                        if l == info.layer && o == info.neuron {
                            let layer = &ctx.net.layers[l];
                            let acc = neuron_acc_expr(ctx.net, l, o);
                            let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
                            let q_var = format!("q_{l}_{o}");
                            let qlo = fmt_sym_le(&info.q_sym_lo, &q_var, &ctx.x_vars, true);
                            let qhi = fmt_sym_le(&info.q_sym_hi, &q_var, &ctx.x_vars, false);
                            let _ = writeln!(s, "{pad}have hqpre_{sid} : ({qlo}) ∧ ({qhi}) := by");
                            let _ = writeln!(s, "{pad}  have hqlin := qdqShift_linear ({acc}) {} {} (by decide)", fmt_arg(round_off), fmt_arg(d_shift));
                            let _ = writeln!(s, "{pad}  rw [hq_{l}_{o}] at hqlin; exact ⟨by omega, by omega⟩");
                        } else {
                            emit_sym_neuron(s, ctx, (l, o), rec, pad, ptag, false);
                        }
                    }
                }
            }
            let sub = format!("{pad}  ");
            let _ = writeln!(s, "{pad}by_cases hsp_{sid} : q_{}_{} ≤ {}\n{pad}·", info.layer, info.neuron, info.threshold);
            emit_child_branch(s, ctx, &info.left, 'L', sid, &sub);
            let _ = writeln!(s, "{pad}· have hsp_{sid}' : {} ≤ q_{}_{} := by omega", info.threshold + 1, info.layer, info.neuron);
            emit_child_branch(s, ctx, &info.right, 'R', sid, &sub);
        }
    }
}

fn fmt_right_conj(parts: &[String]) -> String {
    match parts.len() {
        0 => "True".into(),
        1 => parts[0].clone(),
        _ => {
            let mut acc = parts.last().unwrap().clone();
            for p in parts[..parts.len() - 1].iter().rev() { acc = format!("({p}) ∧ ({acc})"); }
            acc
        }
    }
}

/// Export a standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 safety certificate
/// (`namespace BlindQdq ... end BlindQdq`) for a verified signed `INT8 QDQ` network.
///
/// Returns `None` unless [`verify_qdq_int8`] strictly proves `Safe` within `max_splits`.
#[must_use]
pub fn export_qdq_lean4(
    net: &QdqNetwork, unsafe_prop: &QdqUnsafeProperty, max_splits: usize,
) -> Option<String> {
    if net.validate().is_err() || net.layers.is_empty() || unsafe_prop.clauses.is_empty()
        || unsafe_prop.clauses.iter().any(|c| c.coeffs.len() != net.output_dim())
    {
        return None;
    }
    if !matches!(verify_qdq_int8(net, unsafe_prop, max_splits), QdqVerdict::Safe { .. }) {
        return None;
    }
    let root_box: Vec<(i128, i128)> = net.input_bounds.iter().map(|&(lo, hi)| (lo as i128, hi as i128)).collect();
    let mut env = BabEnv { net, prop: unsafe_prop, remaining: max_splits.max(1).saturating_mul(4) };
    let tree = build_proof_tree(&mut env, &root_box, &[], &[])?;
    let (n_in, x_vars) = (net.input_dim(), (0..net.input_dim()).map(|i| format!("x{i}")).collect::<Vec<_>>());
    let mut s = String::with_capacity(8192);
    s.push_str(LEAN4_PRELUDE);
    emit_network_defs(&mut s, net);
    let bound_parts: Vec<String> = net.input_bounds.iter().enumerate().map(|(i, &(lo, hi))| format!("{lo} ≤ x{i} ∧ x{i} ≤ {hi}")).collect();
    let out_vars: Vec<String> = (0..net.output_dim()).map(|o| format!("(evalNet {}).y{o}", x_vars.join(" "))).collect();
    let clause_parts: Vec<String> = unsafe_prop.clauses.iter().map(|c| {
        let coeffs: Vec<i128> = c.coeffs.iter().map(|&w| w as i128).collect();
        format!("{} ≤ {}", fmt_linear(0, &coeffs, &out_vars), c.rhs)
    }).collect();
    let _ = writeln!(s, "theorem qdq_safe ({} : Int)\n    (hb : {}) :\n    ¬({}) := by",
        x_vars.join(" "), fmt_right_conj(&bound_parts), fmt_right_conj(&clause_parts));
    if n_in == 1 { let _ = writeln!(s, "  rcases hb with ⟨hx0_lo, hx0_hi⟩"); }
    else { let _ = writeln!(s, "  rcases hb with ⟨{}⟩", (0..n_in).map(|i| format!("⟨hx{i}_lo, hx{i}_hi⟩")).collect::<Vec<_>>().join(", ")); }
    let hc_names: Vec<String> = (0..unsafe_prop.clauses.len()).map(|i| format!("hc{i}")).collect();
    if hc_names.len() == 1 { let _ = writeln!(s, "  intro hc0"); }
    else { let _ = writeln!(s, "  intro h_prop\n  rcases h_prop with ⟨{}⟩", hc_names.join(", ")); }
    let hc_list = hc_names.join(" ");
    let _ = writeln!(s, "  dsimp only [evalNet] at {hc_list}");
    for l in 0..net.layers.len() {
        let args = if l == 0 { x_vars.join(" ") } else {
            (0..net.layers[l - 1].out_dim()).map(|j| format!("l{}.y{j}", l - 1)).collect::<Vec<_>>().join(" ")
        };
        let _ = writeln!(s, "  generalize hl{l} : evalLayer{l} {args} = l{l} at {hc_list}");
    }
    for (l, layer) in net.layers.iter().enumerate() {
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (fmt_arg(layer.clamp_min as i128), fmt_arg(layer.clamp_max as i128));
        for o in 0..layer.out_dim() {
            let acc = neuron_acc_expr(net, l, o);
            let q = format!("qdqShift ({acc}) {} {}", fmt_arg(round_off), fmt_arg(d_shift));
            let r = if layer.apply_relu { format!("qdqRelu ({q})") } else { q.clone() };
            let _ = writeln!(s, "  have hy_{l}_{o} : l{l}.y{o} = qdqClamp ({r}) {cmin} {cmax} := by rw [← hl{l}]; rfl\n  generalize hq_{l}_{o} : {q} = q_{l}_{o} at hy_{l}_{o}");
        }
    }
    let mut ctx = EmitCtx { net, x_vars, scope_id: 0 };
    emit_proof_tree(&mut s, &mut ctx, &tree, "  ");
    s.push_str("\nend BlindQdq\n");
    Some(s)
}
