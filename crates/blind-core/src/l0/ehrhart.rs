//! Exact zero-float parametric density & Ehrhart lattice-point counting for rational cones
//! (`d <= 12`) and `ConeUnroll` / 1-pass delta-branch partitions.
//!
//! Computes:
//! - Exact rational asymptotic density `p / q` (`gcd(p, q) = 1`, zero floats) of any convex
//!   rational polytope `C = { x in [0, 1]^d : A x >= b }` (`1 <= d <= 12`) via Cartesian block
//!   factorization, exact `O(k * 2^k)` bitmask order-polytope DP, unimodular order-polytope
//!   reduction (`l0/ehrhart_decomp.rs`), and exact Kuhn simplicial clipping (`k <= 5`).
//! - Exact Ehrhart lattice-point counting in `[0, B]^d` (`d <= 4`) and exact rational leaf
//!   densities for any `ConeBranchPlan` (including step-2 `TransientMatrix` refinement) plus a
//!   sound 1-pass delta-branch fallback for cyclic-feedback L0 PIDs.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use serde::Serialize;
use smallvec::SmallVec;

use crate::l0::cone_algebra::{
    split_core_and_sinks, step_symbolic_ops, Cone, LinExpr, Sign, MAX_CORE_VARS,
};
use crate::l0::cone_unroll::{compile_cone_branch_plan, CertifiedLeaf, ConeLeafKind};
use crate::l0::cvass_never::{try_prove_never_cvass_mod, NeverCertificate};
use crate::l0::ehrhart_decomp::{
    build_wide_cone_partition, polytope_volume_and_witness_decomp, rational_witness_to_nat,
    split_core_and_sinks_wide, step_wide_unbranched, WideCone, WideExpr, WideSign, MAX_DECOMP_DIM,
    MAX_KUHN_COMP_DIM,
};
use crate::l0::pass_polyhedron::{
    parse_signed_dec, try_prove_never_pass_linear, PassLinearInvariantCert,
};
use crate::l0::tropical_octagon::{try_prove_never_octagon, OctagonNeverCert};

const MAX_EHRHART_DIM: usize = 4;
const MAX_CYCLIC_DELTAS: usize = 6;
const MAX_CYCLIC_LEAVES: usize = 64;

pub(super) fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}

pub(super) fn abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref().to_nat().unwrap_or(Nat::ZERO)
    } else {
        x.to_nat().unwrap_or(Nat::ZERO)
    }
}

/// Exact reduced rational number `num / den` (`den > 0`, `gcd(|num|, den) = 1`, zero floats).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rat {
    pub num: SignedInt,
    pub den: Nat,
}

impl Rat {
    pub fn zero() -> Self { Self { num: SignedInt::ZERO, den: Nat::ONE } }
    pub fn one() -> Self { Self { num: SignedInt::ONE, den: Nat::ONE } }
    pub fn from_i64(v: i64) -> Self { Self { num: SignedInt::from_i64(v), den: Nat::ONE } }

    pub fn from_parts(num: SignedInt, den: Nat) -> Self {
        debug_assert!(!den.is_zero());
        if num.is_zero() {
            return Self::zero();
        }
        let g = gcd_nat(abs_nat(&num), den.clone());
        if g > Nat::ONE {
            let n_s = SignedInt::from_nat(&abs_nat(&num).div_rem(&g).0);
            Self { num: if num.is_negative() { n_s.neg_ref() } else { n_s }, den: den.div_rem(&g).0 }
        } else {
            Self { num, den }
        }
    }

    #[inline] pub fn is_zero(&self) -> bool { self.num.is_zero() }
    #[inline] pub fn is_pos(&self) -> bool { self.num.is_positive() }
    #[inline] pub fn is_neg(&self) -> bool { self.num.is_negative() }
    pub fn abs(&self) -> Self { if self.is_neg() { self.neg() } else { self.clone() } }
    pub fn neg(&self) -> Self { Self { num: self.num.neg_ref(), den: self.den.clone() } }
    pub fn sub(&self, rhs: &Self) -> Self { self.add(&rhs.neg()) }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() { return rhs.clone(); }
        if rhs.is_zero() { return self.clone(); }
        let n = self.num.mul_ref(&SignedInt::from_nat(&rhs.den))
            .add_ref(&rhs.num.mul_ref(&SignedInt::from_nat(&self.den)));
        Self::from_parts(n, self.den.mul_ref(&rhs.den))
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() { return Self::zero(); }
        Self::from_parts(self.num.mul_ref(&rhs.num), self.den.mul_ref(&rhs.den))
    }

    pub fn div(&self, rhs: &Self) -> Self {
        debug_assert!(!rhs.is_zero());
        if self.is_zero() { return Self::zero(); }
        let n_mag = self.num.mul_ref(&SignedInt::from_nat(&rhs.den));
        let n = if rhs.is_neg() { n_mag.neg_ref() } else { n_mag };
        Self::from_parts(n, self.den.mul_ref(&abs_nat(&rhs.num)))
    }
}

/// Serializable reduced non-negative rational density `num / den`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExactRatio {
    pub num: String,
    pub den: String,
}

impl ExactRatio {
    #[must_use]
    pub fn from_rat(r: &Rat) -> Self {
        Self {
            num: abs_nat(&r.num).to_decimal_string(),
            den: r.den.to_decimal_string(),
        }
    }
}

/// Homogeneous / affine linear inequality `sum_i a[i] * x_i >= rhs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearHalfspace {
    pub coeffs: Vec<i64>,
    pub rhs: i64,
}

type Point = Vec<Rat>;
type Simplex = Vec<Point>; // `k + 1` vertices in `Q^d`

fn eval_halfspace(h: &LinearHalfspace, pt: &[Rat]) -> Rat {
    let mut acc = Rat::from_i64(-h.rhs);
    for (&c, x) in h.coeffs.iter().zip(pt) {
        if c != 0 && !x.is_zero() {
            acc = acc.add(&Rat::from_i64(c).mul(x));
        }
    }
    acc
}

fn cut_edge(a: &[Rat], ha: &Rat, b: &[Rat], hb: &Rat) -> Point {
    // ha > 0, hb < 0 => t = ha / (ha - hb) in (0, 1); p = (1 - t)*a + t*b = (|hb|*a + ha*b) / (ha + |hb|)
    let abs_hb = hb.abs();
    let denom = ha.add(&abs_hb);
    a.iter()
        .zip(b)
        .map(|(ai, bi)| abs_hb.mul(ai).add(&ha.mul(bi)).div(&denom))
        .collect()
}

/// Generate all monotone lattice paths from `(0, 0)` to `(p - 1, q - 1)` on the `p x q` grid.
fn monotone_grid_paths(p: usize, q: usize) -> Vec<Vec<(usize, usize)>> {
    let mut out = Vec::new();
    let mut cur = vec![(0usize, 0usize)];
    fn dfs(
        i: usize,
        j: usize,
        p: usize,
        q: usize,
        cur: &mut Vec<(usize, usize)>,
        out: &mut Vec<Vec<(usize, usize)>>,
    ) {
        if i + 1 == p && j + 1 == q {
            out.push(cur.clone());
            return;
        }
        if i + 1 < p {
            cur.push((i + 1, j));
            dfs(i + 1, j, p, q, cur, out);
            cur.pop();
        }
        if j + 1 < q {
            cur.push((i, j + 1));
            dfs(i, j + 1, p, q, cur, out);
            cur.pop();
        }
    }
    dfs(0, 0, p, q, &mut cur, &mut out);
    out
}

/// Exact inductive simplicial clipping of a `k`-simplex (`k + 1` vertices in `Q^d`) by a
/// rational halfspace `h(x) >= 0`.
///
/// Theorem: for `|V_+| = p >= 1`, `|V_-| = q >= 1`:
/// - If `p == 1`: single simplex `V_0 ∪ {a_0} ∪ {cut(a_0, b_j)}`.
/// - If `p >= 2`: disjoint union of pyramids with apex `a_0` over:
///   1. the cut facet `V_0 * (Δ_{p-1} × Δ_{q-1})` triangulated by monotone grid paths, and
///   2. the opposite face `F_{a_0}` (`p - 1` positive vertices) recursively clipped by `h >= 0`!
fn clip_simplex_recursive(
    pos: &[(Point, Rat)],
    zero: &[Point],
    neg: &[(Point, Rat)],
) -> Vec<Simplex> {
    let p = pos.len();
    let q = neg.len();
    if p == 0 {
        return Vec::new();
    }
    if q == 0 {
        let mut s = Vec::with_capacity(p + zero.len());
        s.extend(zero.iter().cloned());
        s.extend(pos.iter().map(|(pt, _)| pt.clone()));
        return vec![s];
    }
    if p == 1 {
        let (a0, ha0) = &pos[0];
        let mut s = Vec::with_capacity(zero.len() + 1 + q);
        s.extend(zero.iter().cloned());
        s.push(a0.clone());
        for (bj, hbj) in neg {
            s.push(cut_edge(a0, ha0, bj, hbj));
        }
        return vec![s];
    }
    // General case `p >= 2`: apex `a0 = pos[0].0`.
    let a0 = &pos[0].0;
    let mut cuts: Vec<Vec<Point>> = Vec::with_capacity(p);
    for (ai, hai) in pos {
        let row: Vec<Point> = neg
            .iter()
            .map(|(bj, hbj)| cut_edge(ai, hai, bj, hbj))
            .collect();
        cuts.push(row);
    }
    let mut out = Vec::new();
    // 1. Pyramids from `a0` over the monotone-path triangulation of `h = 0` facet.
    for path in monotone_grid_paths(p, q) {
        let mut s = Vec::with_capacity(zero.len() + path.len() + 1);
        s.extend(zero.iter().cloned());
        s.push(a0.clone());
        for (i, j) in path {
            s.push(cuts[i][j].clone());
        }
        out.push(s);
    }
    // 2. Pyramids from `a0` over the clipped opposite face `F_{a0}` (with `pos[1..]`).
    for mut sub in clip_simplex_recursive(&pos[1..], zero, neg) {
        sub.push(a0.clone());
        out.push(sub);
    }
    out
}

fn clip_simplex_by_halfspace(simplex: &Simplex, h: &LinearHalfspace) -> Vec<Simplex> {
    let mut pos = Vec::new();
    let mut zero = Vec::new();
    let mut neg = Vec::new();
    for pt in simplex {
        let val = eval_halfspace(h, pt);
        if val.is_pos() {
            pos.push((pt.clone(), val));
        } else if val.is_neg() {
            neg.push((pt.clone(), val));
        } else {
            zero.push(pt.clone());
        }
    }
    if pos.is_empty() {
        return Vec::new();
    }
    if neg.is_empty() {
        return vec![simplex.clone()];
    }
    clip_simplex_recursive(&pos, &zero, &neg)
}

/// Kuhn (Freudenthal) exact triangulation of `[0, 1]^d` into `d!` congruent `d`-simplices.
fn kuhn_triangulate_unit_cube(d: usize) -> Vec<Simplex> {
    fn permute(cur: &mut Vec<usize>, used: &mut [bool], d: usize, out: &mut Vec<Simplex>) {
        if cur.len() == d {
            let mut verts = Vec::with_capacity(d + 1);
            let mut pt = vec![Rat::zero(); d];
            verts.push(pt.clone());
            for &axis in cur.iter() {
                pt[axis] = Rat::one();
                verts.push(pt.clone());
            }
            out.push(verts);
            return;
        }
        for i in 0..d {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                permute(cur, used, d, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(d);
    let mut used = vec![false; d];
    permute(&mut cur, &mut used, d, &mut out);
    out
}

/// Exact rational determinant of a `d x d` matrix via exact Gaussian elimination (`d <= 5`).
fn det_rat(mut mat: Vec<Vec<Rat>>) -> Rat {
    let d = mat.len();
    let mut sign_neg = false;
    let mut det = Rat::one();
    for col in 0..d {
        let Some(piv_row) = (col..d).find(|&r| !mat[r][col].is_zero()) else {
            return Rat::zero();
        };
        if piv_row != col {
            mat.swap(col, piv_row);
            sign_neg = !sign_neg;
        }
        let piv = mat[col][col].clone();
        det = det.mul(&piv);
        for r in (col + 1)..d {
            if mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].div(&piv);
            for c in (col + 1)..d {
                let sub = factor.mul(&mat[col][c]);
                mat[r][c] = mat[r][c].sub(&sub);
            }
        }
    }
    if sign_neg {
        det.neg()
    } else {
        det
    }
}

pub(super) fn factorial_nat(d: usize) -> Nat {
    let mut acc = 1u64;
    for k in 2..=(d as u64) {
        acc *= k;
    }
    Nat::from_u64(acc)
}

/// Exact volume of a `d`-simplex in `Q^d`: `|det([v_1 - v_0, ..., v_d - v_0])| / d!`.
fn simplex_volume_exact(s: &Simplex, d: usize) -> Rat {
    if s.len() != d + 1 {
        return Rat::zero();
    }
    let v0 = &s[0];
    let mut mat = vec![vec![Rat::zero(); d]; d];
    for col in 0..d {
        for row in 0..d {
            mat[row][col] = s[col + 1][row].sub(&v0[row]);
        }
    }
    let det_abs = det_rat(mat).abs();
    if det_abs.is_zero() {
        return Rat::zero();
    }
    Rat::from_parts(det_abs.num, det_abs.den.mul_ref(&factorial_nat(d)))
}

/// Exact Kuhn simplicial clipping volume (and optional barycenter interior witness) for an
/// irreducible component of dimension `1 <= d <= 5`.
pub(super) fn kuhn_volume_and_witness(
    d: usize,
    halfspaces: &[LinearHalfspace],
    need_witness: bool,
) -> Option<(Rat, Option<Vec<Rat>>)> {
    if d == 0 || d > MAX_KUHN_COMP_DIM {
        return None;
    }
    let mut mesh = kuhn_triangulate_unit_cube(d);
    for h in halfspaces {
        if h.coeffs.len() != d {
            return None;
        }
        let mut next = Vec::new();
        for s in &mesh {
            next.extend(clip_simplex_by_halfspace(s, h));
        }
        mesh = next;
        if mesh.is_empty() {
            return Some((Rat::zero(), None));
        }
        if mesh.len() > 4096 {
            return None;
        }
    }
    let mut total = Rat::zero();
    let mut first_pos: Option<&Simplex> = None;
    for s in &mesh {
        let v = simplex_volume_exact(s, d);
        if !v.is_zero() {
            if first_pos.is_none() {
                first_pos = Some(s);
            }
            total = total.add(&v);
        }
    }
    if total.is_zero() {
        return Some((Rat::zero(), None));
    }
    let wit = if need_witness {
        let simp = first_pos?;
        let mut b = vec![Rat::zero(); d];
        let inv_n = Rat::from_parts(SignedInt::ONE, Nat::from_u64((d + 1) as u64));
        for v in simp {
            for i in 0..d {
                b[i] = b[i].add(&v[i].mul(&inv_n));
            }
        }
        Some(b)
    } else {
        None
    };
    Some((total, wit))
}

/// Exact rational volume of `{ x in [0, 1]^d : forall h in halfspaces, h(x) >= 0 }` (`1 <= d <= 12`).
#[must_use]
pub fn polytope_unit_cube_volume_exact(d: usize, halfspaces: &[LinearHalfspace]) -> Option<Rat> {
    polytope_volume_and_witness_decomp(d, halfspaces, false).map(|(vol, _)| vol)
}

/// Exact integer lattice-point count in `{ x in {0..=bound}^d : forall h, h(x) >= 0 }` (`d <= 4`)
/// with strict inequality flags (`strict[i] == true` enforces `a . x >= rhs + 1`).
#[must_use]
pub fn count_lattice_points_in_box(
    d: usize,
    halfspaces: &[(LinearHalfspace, bool)],
    bound: u64,
) -> Option<u64> {
    if d == 0 || d > MAX_EHRHART_DIM {
        return None;
    }
    // Cap brute enumeration work at <= 250,000 points for instant exact evaluation.
    let side = bound.checked_add(1)?;
    let total_pts = side.checked_pow(d as u32)?;
    if total_pts > 250_000 {
        return None;
    }
    let mut count = 0u64;
    let mut pt = [0i64; MAX_EHRHART_DIM];
    fn rec(
        axis: usize,
        d: usize,
        bound: i64,
        pt: &mut [i64; MAX_EHRHART_DIM],
        halfspaces: &[(LinearHalfspace, bool)],
        count: &mut u64,
    ) {
        if axis == d {
            let ok = halfspaces.iter().all(|(h, strict)| {
                let mut sum = 0i128;
                for i in 0..d {
                    sum += i128::from(h.coeffs[i]) * i128::from(pt[i]);
                }
                let need = i128::from(h.rhs) + i128::from(*strict);
                sum >= need
            });
            if ok {
                *count += 1;
            }
            return;
        }
        for v in 0..=bound {
            pt[axis] = v;
            rec(axis + 1, d, bound, pt, halfspaces, count);
        }
    }
    rec(0, d, bound as i64, &mut pt, halfspaces, &mut count);
    Some(count)
}

/// Exact Ehrhart polynomial interpolation `E(t) = c_0 + c_1 t + ... + c_d t^d` (rational coeffs)
/// for a **lattice polytope** `P = C ∩ [0, 1]^d` whose vertices are all integer (period = 1),
/// verified at `t = 0, 1, ..., d` and cross-checked at `t = d + 1`!
#[must_use]
pub fn ehrhart_polynomial_lattice_cone(
    d: usize,
    halfspaces: &[(LinearHalfspace, bool)],
) -> Option<Vec<Rat>> {
    if d == 0 || d > MAX_EHRHART_DIM {
        return None;
    }
    // Evaluate exact lattice counts at t = 0..=d+1 (note: t = d+1 is an independent cross-check!).
    let mut ys = Vec::with_capacity(d + 2);
    for t in 0..=(d as u64 + 1) {
        ys.push(Rat::from_i64(
            count_lattice_points_in_box(d, halfspaces, t)? as i64,
        ));
    }
    // Exact Lagrange interpolation through `t = 0..=d`:
    let mut poly = vec![Rat::zero(); d + 1];
    for (i, yi) in ys.iter().enumerate().take(d + 1) {
        // Basis polynomial `L_i(t) = prod_{j != i} (t - j) / (i - j)`.
        let mut basis = vec![Rat::one()];
        let mut denom = Rat::one();
        for j in 0..=d {
            if j == i {
                continue;
            }
            denom = denom.mul(&Rat::from_i64(i as i64 - j as i64));
            let neg_j = Rat::from_i64(-(j as i64));
            let mut next = vec![Rat::zero(); basis.len() + 1];
            for (k, bk) in basis.iter().enumerate() {
                next[k] = next[k].add(&bk.mul(&neg_j));
                next[k + 1] = next[k + 1].add(bk);
            }
            basis = next;
        }
        let scale = yi.div(&denom);
        for (k, bk) in basis.iter().enumerate() {
            poly[k] = poly[k].add(&bk.mul(&scale));
        }
    }
    // Cross-check at `t = d + 1` (rejects non-lattice / quasiperiodic polytopes cleanly!).
    let eval_check = eval_ehrhart_poly(&poly, d as u64 + 1);
    if eval_check != ys[d + 1] {
        return None;
    }
    Some(poly)
}

/// Evaluate an exact Ehrhart polynomial `poly` at dilation factor `t` (zero floats).
#[must_use]
pub fn eval_ehrhart_poly(poly: &[Rat], t: u64) -> Rat {
    let mut acc = Rat::zero();
    let rt = Rat::from_i64(t as i64);
    for c in poly.iter().rev() {
        acc = acc.mul(&rt).add(c);
    }
    acc
}

/// Exact density breakdown across all leaves of a `ConeBranchPlan` (`d <= 5`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConeDensityReport {
    pub dim: usize,
    pub leaf_densities: Vec<(String, ExactRatio)>,
    pub total_density: ExactRatio,
    pub never_stop_density: Option<ExactRatio>,
}

fn leaf_kind_label(kind: &ConeLeafKind) -> &'static str {
    match kind {
        ConeLeafKind::Idempotent { .. } => "Idempotent",
        ConeLeafKind::Periodic { .. } => "Periodic",
        ConeLeafKind::LinearMatrix { .. } => "LinearMatrix",
        ConeLeafKind::EuclideanReflect { .. } => "EuclideanReflect",
        ConeLeafKind::TransientMatrix(_) => "TransientMatrix",
    }
}

#[inline]
fn all_pos_mask(k: usize) -> u8 { if k >= 8 { u8::MAX } else { (1u8 << k) - 1 } }

fn cone_halfspaces(cone: &Cone) -> Vec<LinearHalfspace> {
    cone.ineqs.iter().map(|(e, _)| LinearHalfspace { coeffs: e.c[..cone.k].to_vec(), rhs: 0 }).collect()
}

fn cone_open_interior(cone: &Cone) -> Cone {
    let mut c = cone.clone();
    c.pos_mask = all_pos_mask(c.k) & !c.zero_mask;
    for (_, strict) in &mut c.ineqs { *strict = true; }
    c
}

struct ConeCtx<'a> {
    ops: &'a [CompactOp],
    width: usize,
    core_vars: &'a [usize],
    core_idx: Vec<Option<usize>>,
    sink_idx: Vec<Option<usize>>,
    sink_len: usize,
    never_src_mask: u8,
}

impl<'a> ConeCtx<'a> {
    fn new(ops: &'a [CompactOp], width: usize, core_vars: &'a [usize], sink_vars: &[usize], never_src_mask: u8) -> Self {
        let mut core_idx = vec![None; width];
        for (ci, &gv) in core_vars.iter().enumerate() { core_idx[gv] = Some(ci); }
        let mut sink_idx = vec![None; width];
        for (si, &sv) in sink_vars.iter().enumerate() { sink_idx[sv] = Some(si); }
        Self { ops, width, core_vars, core_idx, sink_idx, sink_len: sink_vars.len(), never_src_mask }
    }

    fn step_unbranched(&self, int_cone: &Cone, steps: usize, sv_c: usize) -> Option<(SmallVec<[LinExpr; MAX_CORE_VARS]>, Vec<LinExpr>)> {
        let mut core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..int_cone.k).map(LinExpr::unit).collect();
        let mut sinks = vec![LinExpr::ZERO; self.sink_len];
        for _ in 0..steps {
            if !matches!(int_cone.classify_sign(&core[sv_c]), Sign::Pos) { return None; }
            let mut stepped = Vec::new();
            step_symbolic_ops(self.ops, 0, 0, &self.core_idx, &self.sink_idx, int_cone.clone(), core, sinks, &mut stepped, 2)?;
            if stepped.len() != 1 || stepped[0].cone.zero_mask != 0 || stepped[0].cone.has_eq { return None; }
            let out = stepped.pop().unwrap();
            (core, sinks) = (out.core, out.sinks);
        }
        matches!(int_cone.classify_sign(&core[sv_c]), Sign::Pos).then_some((core, sinks))
    }

    fn ineq_holds(&self, coeffs: &[i64], rhs_pos: bool, core_t: &[LinExpr], sinks_t: &[LinExpr], int_cone: &Cone) -> bool {
        let k = int_cone.k;
        let (mut acc, mut has_pos_nc) = ([0i64; MAX_CORE_VARS], false);
        for (v, &c) in coeffs.iter().enumerate() {
            if c == 0 { continue; }
            let row = if let Some(ci) = self.core_idx[v] {
                Some(&core_t[ci].c[..k])
            } else {
                if c < 0 { return false; }
                has_pos_nc = true;
                self.sink_idx[v].map(|si| &sinks_t[si].c[..k])
            };
            if let Some(r) = row {
                for (slot, &sv) in acc[..k].iter_mut().zip(r) {
                    let Some(sum) = c.checked_mul(sv).and_then(|p| slot.checked_add(p)) else { return false };
                    *slot = sum;
                }
            }
        }
        let s = int_cone.classify_sign(&LinExpr { c: acc });
        if rhs_pos { matches!(s, Sign::Pos) || (has_pos_nc && matches!(s, Sign::Zero | Sign::NonNeg)) }
        else { matches!(s, Sign::Zero | Sign::NonNeg | Sign::Pos) }
    }

    fn octagon_valid(&self, cert: &OctagonNeverCert, int_cone: &Cone, sv_c: usize) -> bool {
        let Some((ct, st)) = self.step_unbranched(int_cone, cert.transient_steps as usize, sv_c) else { return false };
        let mut coeffs = vec![0i64; self.width];
        cert.invariants.iter().all(|b| {
            if b.lhs_var >= self.width || b.rhs_var >= self.width { return false; }
            coeffs.fill(0);
            coeffs[b.lhs_var] += if b.lhs_neg { 1 } else { -1 };
            coeffs[b.rhs_var] += if b.rhs_neg { 1 } else { -1 };
            self.ineq_holds(&coeffs, b.rhs_const < 0, &ct, &st, int_cone)
        })
    }

    fn pass_linear_valid(&self, cert: &PassLinearInvariantCert, int_cone: &Cone, sv_c: usize) -> bool {
        let Some((ct, st)) = self.step_unbranched(int_cone, cert.prefix_steps, sv_c) else { return false };
        cert.inequalities.iter().all(|iq| {
            iq.coeffs.len() == self.width
                && parse_signed_dec(&iq.rhs)
                    .is_some_and(|rhs| self.ineq_holds(&iq.coeffs, rhs.is_positive(), &ct, &st, int_cone))
        })
    }

    /// Sound cone-level certification that `x[sv] > 0` for all `t >= 0` across 100% asymptotic
    /// density of `cone`'s open interior (NEVER promotes a point-specific modular witness).
    fn is_parametrically_never(&self, cone: &Cone, hist: &[SmallVec<[LinExpr; MAX_CORE_VARS]>], witness: Option<&[Nat]>, sv: usize) -> bool {
        let Some(sv_c) = self.core_idx[sv] else { return true };
        let int_cone = cone_open_interior(cone);
        if !hist.iter().all(|st| matches!(int_cone.classify_sign(&st[sv_c]), Sign::Pos)) { return false; }
        if let Some(last) = hist.last() {
            let (k, mut orbit, mut cur) = (int_cone.k, hist.to_vec(), last.clone());
            for _ in 0..3 {
                let mut stepped = Vec::new();
                let ok = step_symbolic_ops(self.ops, 0, 0, &self.core_idx, &self.sink_idx, int_cone.clone(), cur, vec![LinExpr::ZERO; self.sink_len], &mut stepped, 2);
                if ok.is_none() || stepped.len() != 1 || stepped[0].cone.zero_mask != 0 || stepped[0].cone.has_eq { break; }
                let nxt = stepped.pop().unwrap().core;
                if !matches!(int_cone.classify_sign(&nxt[sv_c]), Sign::Pos) { return false; }
                let matched = orbit.iter().any(|prev| {
                    let latched = (0..k).fold(0u8, |acc, i| {
                        if ((self.never_src_mask >> i) & 1 != 0) && matches!(int_cone.classify_sign(&prev[i]), Sign::Pos) && matches!(int_cone.classify_sign(&nxt[i]), Sign::Pos) {
                            acc | (1 << i)
                        } else { acc }
                    });
                    int_cone.states_equal_masked(&nxt, prev, latched)
                });
                if matched { return true; }
                orbit.push(nxt.clone());
                cur = nxt;
            }
        }
        let Some(w) = witness else { return false };
        let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..int_cone.k).map(LinExpr::unit).collect();
        let zero_sinks = vec![LinExpr::ZERO; self.sink_len];
        if let Some(cert) = try_prove_never_cvass_mod(self.ops, self.width, w, sv) {
            match cert {
                NeverCertificate::NoReachableConsumer => return true,
                NeverCertificate::FarkasDual(y) if self.ineq_holds(&y, true, &id_core, &zero_sinks, &int_cone) => return true,
                _ => {}
            }
        }
        try_prove_never_octagon(self.ops, self.width, w, sv).is_some_and(|c| self.octagon_valid(&c, &int_cone, sv_c))
            || try_prove_never_pass_linear(self.ops, self.width, w, sv).is_some_and(|c| self.pass_linear_valid(&c, &int_cone, sv_c))
    }

    fn refine_transient_leaf(&self, leaf: &CertifiedLeaf, parent_vol: &Rat, steps: usize, stop_var: Option<usize>) -> Option<(Vec<(String, ExactRatio)>, Rat)> {
        let k = self.core_vars.len();
        let mut start = leaf.cone.clone();
        start.pos_mask |= all_pos_mask(k) & !start.zero_mask;
        let mut frontier = vec![(start, vec![(0..k).map(LinExpr::unit).collect::<SmallVec<[LinExpr; MAX_CORE_VARS]>>()])];
        for _ in 0..steps {
            let mut next = Vec::new();
            for (cone, hist) in frontier {
                let mut stepped = Vec::new();
                step_symbolic_ops(self.ops, 0, 0, &self.core_idx, &self.sink_idx, cone, hist.last().unwrap().clone(), vec![LinExpr::ZERO; self.sink_len], &mut stepped, 16)?;
                for out in stepped {
                    if out.cone.zero_mask != 0 || out.cone.has_eq { continue; }
                    let mut h2 = hist.clone();
                    h2.push(out.core);
                    next.push((out.cone, h2));
                    if next.len() > 24 { return None; }
                }
            }
            frontier = next;
        }
        let (mut entries, mut sub_total, mut sub_never) = (Vec::new(), Rat::zero(), Rat::zero());
        for (sub_cone, hist) in &frontier {
            let (vol, opt_wit) = polytope_volume_and_witness_decomp(k, &cone_halfspaces(sub_cone), stop_var.is_some())?;
            if vol.is_zero() { continue; }
            sub_total = sub_total.add(&vol);
            entries.push(("TransientSubCone".to_string(), ExactRatio::from_rat(&vol)));
            if let Some(sv) = stop_var {
                let wit = opt_wit.as_deref().and_then(|wr| rational_witness_to_nat(wr, self.width, self.core_vars));
                if self.is_parametrically_never(sub_cone, hist, wit.as_deref(), sv) {
                    sub_never = sub_never.add(&vol);
                }
            }
        }
        (&sub_total == parent_vol).then_some((entries, sub_never))
    }
}

/// 1-pass delta-branch cone partition fallback for cyclic-feedback L0 PIDs (`d <= 8`, `<= 6` deltas).
fn compute_cyclic_fallback_densities(ops: &[CompactOp], width: usize, stop_var: Option<usize>) -> Option<ConeDensityReport> {
    if ops.is_empty() || width == 0 || ops.iter().filter(|op| op.is_delta()).count() > MAX_CYCLIC_DELTAS {
        return None;
    }
    let (core_vars, sink_vars, never_src_mask) = split_core_and_sinks(ops, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_CORE_VARS { return None; }
    let ctx = ConeCtx::new(ops, width, &core_vars, &sink_vars, never_src_mask);
    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut stepped = Vec::new();
    step_symbolic_ops(
        ops, 0, 0, &ctx.core_idx, &ctx.sink_idx, Cone::from_masks(k, 0, all_pos_mask(k)),
        init_core.clone(), vec![LinExpr::ZERO; ctx.sink_len], &mut stepped, MAX_CYCLIC_LEAVES * 2,
    )?;
    let (mut leaf_densities, mut total, mut never_total) = (Vec::new(), Rat::zero(), Rat::zero());
    for out in &stepped {
        if out.cone.zero_mask != 0 || out.cone.has_eq { continue; }
        let (vol, opt_wit) = polytope_volume_and_witness_decomp(k, &cone_halfspaces(&out.cone), stop_var.is_some())?;
        if vol.is_zero() { continue; }
        if leaf_densities.len() >= MAX_CYCLIC_LEAVES { return None; }
        total = total.add(&vol);
        leaf_densities.push(("CyclicCone".to_string(), ExactRatio::from_rat(&vol)));
        if let Some(sv) = stop_var {
            let wit = opt_wit.as_deref().and_then(|wr| rational_witness_to_nat(wr, width, &core_vars));
            let hist = [init_core.clone(), out.core.clone()];
            if ctx.is_parametrically_never(&out.cone, &hist, wit.as_deref(), sv) {
                never_total = never_total.add(&vol);
            }
        }
    }
    (total == Rat::one()).then(|| ConeDensityReport {
        dim: k,
        leaf_densities,
        total_density: ExactRatio::from_rat(&total),
        never_stop_density: stop_var.map(|_| ExactRatio::from_rat(&never_total)),
    })
}

fn ineq_holds_wide(
    coeffs: &[i64], rhs_pos: bool, core_t: &[WideExpr], sinks_t: &[WideExpr],
    core_idx: &[Option<usize>], sink_idx: &[Option<usize>], cone: &WideCone,
) -> bool {
    let (k, mut acc, mut has_pos_nc) = (cone.k, [0i64; MAX_DECOMP_DIM], false);
    for (v, &c) in coeffs.iter().enumerate() {
        if c == 0 { continue; }
        let row = if let Some(ci) = core_idx[v] { Some(&core_t[ci].c[..k]) } else {
            if c < 0 { return false; }
            has_pos_nc = true;
            sink_idx[v].map(|si| &sinks_t[si].c[..k])
        };
        if let Some(r) = row {
            for (slot, &sv) in acc[..k].iter_mut().zip(r) {
                let Some(sum) = c.checked_mul(sv).and_then(|p| slot.checked_add(p)) else { return false };
                *slot = sum;
            }
        }
    }
    let s = cone.classify_sign(&WideExpr { c: acc });
    if rhs_pos { matches!(s, WideSign::Pos) || (has_pos_nc && matches!(s, WideSign::Zero)) }
    else { matches!(s, WideSign::Zero | WideSign::Pos) }
}

/// Exact 1-pass open-cone density partition for `1 <= core_vars <= 12` (unlocks `d = 9..12`).
fn compute_wide_cone_densities(ops: &[CompactOp], width: usize, stop_var: Option<usize>) -> Option<ConeDensityReport> {
    if ops.is_empty() || width == 0 || stop_var.is_some_and(|sv| sv >= width) { return None; }
    let (core_vars, sink_vars, _) = split_core_and_sinks_wide(ops, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_DECOMP_DIM { return None; }
    let stepped = build_wide_cone_partition(ops, width, &core_vars, &sink_vars)?;
    let (mut core_idx, mut sink_idx) = (vec![None; width], vec![None; width]);
    for (ci, &gv) in core_vars.iter().enumerate() { core_idx[gv] = Some(ci); }
    for (si, &sv) in sink_vars.iter().enumerate() { sink_idx[sv] = Some(si); }
    let (id_core, zero_sinks) = ((0..k).map(WideExpr::unit).collect::<Vec<_>>(), vec![WideExpr::ZERO; sink_vars.len()]);
    let (mut leaf_densities, mut total, mut never_total) = (Vec::with_capacity(stepped.len()), Rat::zero(), Rat::zero());
    let mut farkas_cache: Vec<Vec<i64>> = Vec::new();
    for out in &stepped {
        let sv_c_opt = stop_var.and_then(|sv| core_idx[sv]);
        let cached = sv_c_opt.is_some_and(|c| !out.core[c].is_zero(k) && farkas_cache.iter().any(|y| ineq_holds_wide(y, true, &id_core, &zero_sinks, &core_idx, &sink_idx, &out.cone)));
        let need_wit = sv_c_opt.is_some_and(|c| !out.core[c].is_zero(k) && !cached);
        let (vol, opt_wit) = polytope_volume_and_witness_decomp(k, &out.cone.halfspaces(), need_wit)?;
        if vol.is_zero() { continue; }
        total = total.add(&vol);
        leaf_densities.push(("OrderCone".to_string(), ExactRatio::from_rat(&vol)));
        let Some(sv) = stop_var else { continue };
        let Some(sv_c) = sv_c_opt else { never_total = never_total.add(&vol); continue; };
        if out.core[sv_c].is_zero(k) { continue; }
        if cached { never_total = never_total.add(&vol); continue; }
        let Some(w) = opt_wit.as_deref().and_then(|wr| rational_witness_to_nat(wr, width, &core_vars)) else { continue };
        let proved = match try_prove_never_cvass_mod(ops, width, &w, sv) {
            Some(NeverCertificate::NoReachableConsumer) => true,
            Some(NeverCertificate::FarkasDual(y)) if ineq_holds_wide(&y, true, &id_core, &zero_sinks, &core_idx, &sink_idx, &out.cone) => {
                farkas_cache.push(y);
                true
            }
            _ => try_prove_never_octagon(ops, width, &w, sv).is_some_and(|c| {
                step_wide_unbranched(ops, &core_idx, &sink_idx, sink_vars.len(), &out.cone, c.transient_steps as usize, sv_c).is_some_and(|(ct, st)| {
                    let mut coeffs = vec![0i64; width];
                    c.invariants.iter().all(|b| {
                        if b.lhs_var >= width || b.rhs_var >= width { return false; }
                        coeffs.fill(0);
                        coeffs[b.lhs_var] += if b.lhs_neg { 1 } else { -1 };
                        coeffs[b.rhs_var] += if b.rhs_neg { 1 } else { -1 };
                        ineq_holds_wide(&coeffs, b.rhs_const < 0, &ct, &st, &core_idx, &sink_idx, &out.cone)
                    })
                })
            }) || try_prove_never_pass_linear(ops, width, &w, sv).is_some_and(|c| {
                step_wide_unbranched(ops, &core_idx, &sink_idx, sink_vars.len(), &out.cone, c.prefix_steps, sv_c).is_some_and(|(ct, st)| {
                    c.inequalities.iter().all(|iq| {
                        iq.coeffs.len() == width && parse_signed_dec(&iq.rhs).is_some_and(|r| ineq_holds_wide(&iq.coeffs, r.is_positive(), &ct, &st, &core_idx, &sink_idx, &out.cone))
                    })
                })
            }),
        };
        if proved { never_total = never_total.add(&vol); }
    }
    (total == Rat::one()).then(|| ConeDensityReport {
        dim: k,
        leaf_densities,
        total_density: ExactRatio::from_rat(&total),
        never_stop_density: stop_var.map(|_| ExactRatio::from_rat(&never_total)),
    })
}

/// Compute exact rational asymptotic leaf densities for any flat L0 program covered by
/// `ConeUnroll` (`d <= 12` via Cartesian/order-polytope decomposition, with step-2 `TransientMatrix`
/// refinement) or via sound 1-pass delta-branch fallback (`d <= 12`, `<= 512` feasible cones).
#[must_use]
pub fn compute_cone_densities(ops: &[CompactOp], width: usize, stop_var: Option<usize>) -> Option<ConeDensityReport> {
    let Some(plan) = compile_cone_branch_plan(ops, width) else {
        return compute_cyclic_fallback_densities(ops, width, stop_var)
            .or_else(|| compute_wide_cone_densities(ops, width, stop_var));
    };
    let d = plan.core_vars.len();
    if d == 0 || d > MAX_DECOMP_DIM { return None; }
    let (_, _, never_src_mask) = split_core_and_sinks(ops, width);
    let ctx = ConeCtx::new(ops, width, &plan.core_vars, &plan.sink_vars, never_src_mask);
    let (mut leaf_densities, mut total, mut never_total) = (Vec::new(), Rat::zero(), Rat::zero());
    for leaf in &plan.leaves {
        if leaf.cone.zero_mask != 0 { continue; }
        let (vol, opt_wit) = polytope_volume_and_witness_decomp(d, &cone_halfspaces(&leaf.cone), stop_var.is_some())?;
        if vol.is_zero() { continue; }
        total = total.add(&vol);
        if let ConeLeafKind::TransientMatrix(ref tp) = leaf.kind {
            if let Some((sub_entries, sub_never)) = ctx.refine_transient_leaf(leaf, &vol, (tp.transient + 1).min(3), stop_var) {
                leaf_densities.extend(sub_entries);
                never_total = never_total.add(&sub_never);
                continue;
            }
        }
        leaf_densities.push((leaf_kind_label(&leaf.kind).to_string(), ExactRatio::from_rat(&vol)));
        if let Some(sv) = stop_var {
            if let Some(w) = opt_wit.as_deref().and_then(|wr| rational_witness_to_nat(wr, width, &plan.core_vars)) {
                if try_prove_never_cvass_mod(ops, width, &w, sv).is_some()
                    || try_prove_never_octagon(ops, width, &w, sv).is_some()
                {
                    never_total = never_total.add(&vol);
                }
            }
        }
    }
    Some(ConeDensityReport {
        dim: d,
        leaf_densities,
        total_density: ExactRatio::from_rat(&total),
        never_stop_density: stop_var.map(|_| ExactRatio::from_rat(&never_total)),
    })
}
