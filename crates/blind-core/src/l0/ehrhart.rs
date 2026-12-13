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
use blind_ir::past::{PastCone, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS};
use blind_ir::CompactOp;
use serde::Serialize;
use smallvec::SmallVec;

use crate::l0::cone_algebra::{
    split_core_and_sinks, step_symbolic_ops, Cone, LinExpr, Sign, MAX_CORE_VARS,
};
use crate::l0::cone_unroll::{compile_cone_branch_plan, CertifiedLeaf, ConeLeafKind};
use crate::l0::cvass_never::{try_prove_never_cvass_mod, NeverCertificate};
use crate::l0::ehrhart_decomp::{
    build_wide_cone_partition, cone_interior_witness_nat, polytope_volume_and_witness_decomp,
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
    pub fn zero() -> Self {
        Self {
            num: SignedInt::ZERO,
            den: Nat::ONE,
        }
    }
    pub fn one() -> Self {
        Self {
            num: SignedInt::ONE,
            den: Nat::ONE,
        }
    }
    pub fn from_i64(v: i64) -> Self {
        Self {
            num: SignedInt::from_i64(v),
            den: Nat::ONE,
        }
    }

    pub fn from_parts(num: SignedInt, den: Nat) -> Self {
        debug_assert!(!den.is_zero());
        if num.is_zero() {
            return Self::zero();
        }
        let g = gcd_nat(abs_nat(&num), den.clone());
        if g > Nat::ONE {
            let n_s = SignedInt::from_nat(&abs_nat(&num).div_rem(&g).0);
            Self {
                num: if num.is_negative() {
                    n_s.neg_ref()
                } else {
                    n_s
                },
                den: den.div_rem(&g).0,
            }
        } else {
            Self { num, den }
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
    #[inline]
    pub fn is_pos(&self) -> bool {
        self.num.is_positive()
    }
    #[inline]
    pub fn is_neg(&self) -> bool {
        self.num.is_negative()
    }
    pub fn abs(&self) -> Self {
        if self.is_neg() {
            self.neg()
        } else {
            self.clone()
        }
    }
    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg_ref(),
            den: self.den.clone(),
        }
    }
    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        let n = self
            .num
            .mul_ref(&SignedInt::from_nat(&rhs.den))
            .add_ref(&rhs.num.mul_ref(&SignedInt::from_nat(&self.den)));
        Self::from_parts(n, self.den.mul_ref(&rhs.den))
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        Self::from_parts(self.num.mul_ref(&rhs.num), self.den.mul_ref(&rhs.den))
    }

    pub fn div(&self, rhs: &Self) -> Self {
        debug_assert!(!rhs.is_zero());
        if self.is_zero() {
            return Self::zero();
        }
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

mod density;
pub use density::{compute_cone_densities, ConeDensityReport};

use density::{
    all_pos_mask, cone_halfspaces, cone_open_interior, extract_cyclic_phase_leaves,
    extract_wide_phase_leaves, ConeCtx,
};

/// Structural origin & symbolic metadata of an extracted homogeneous cone leaf.
#[derive(Clone, Debug)]
#[allow(clippy::large_enum_variant)]
pub(super) enum ConePhaseLeafKind {
    PlanLeaf {
        kind: ConeLeafKind,
    },
    TransientSubCone {
        hist: Vec<SmallVec<[LinExpr; MAX_CORE_VARS]>>,
        sink_hist: Vec<Vec<LinExpr>>,
        parametric_never: bool,
    },
    CyclicCone {
        core_after_1: SmallVec<[LinExpr; MAX_CORE_VARS]>,
        sinks_after_1: Vec<LinExpr>,
        parametric_never: bool,
    },
    WideOrderCone {
        sv_zero_after_1: bool,
        parametric_never: bool,
    },
}

/// Exact homogeneous cone leaf extracted from `ConeBranchPlan` / cyclic fallback / wide partition.
#[derive(Clone, Debug)]
pub(super) struct ConePhaseLeaf {
    pub past_cone: PastCone,
    pub core_cone: Option<Cone>,
    pub density: Rat,
    pub kind: ConePhaseLeafKind,
}

/// Exact homogeneous cone partition of `N^width` returned to `PhaseAtlas`.
#[derive(Clone, Debug)]
pub(super) struct ConePhasePartition {
    pub core_vars: Vec<usize>,
    pub sink_vars: Vec<usize>,
    pub never_src_mask: u16,
    pub leaves: Vec<ConePhaseLeaf>,
    pub total_density: Rat,
}

/// Lift a core-coordinate `Cone` (`k <= 8`) into a full-width `PastCone` in `N^width` (`width <= 12`).
pub(super) fn core_cone_to_past_cone(
    cone: &Cone,
    width: usize,
    core_vars: &[usize],
    open_interior: bool,
) -> Option<PastCone> {
    if width == 0
        || width > MAX_PAST_VARS
        || core_vars.len() != cone.k
        || cone.ineqs.len() > MAX_PAST_INEQS
    {
        return None;
    }
    let (mut zm, mut pm) = (0u16, 0u16);
    for (ci, &gv) in core_vars.iter().enumerate() {
        if gv >= width {
            return None;
        }
        if (cone.zero_mask >> ci) & 1 != 0 {
            zm |= 1u16 << gv;
        } else if open_interior || ((cone.pos_mask >> ci) & 1 != 0) {
            pm |= 1u16 << gv;
        }
    }
    let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
    for &(e, strict) in &cone.ineqs {
        let mut c = [0i64; MAX_PAST_VARS];
        for (ci, &gv) in core_vars.iter().enumerate() {
            c[gv] = e.c[ci];
        }
        ineqs.push((PastExpr { c }, open_interior || strict));
    }
    Some(PastCone {
        k: width,
        zero_mask: zm,
        pos_mask: pm,
        ineqs,
    })
}

fn wide_cone_to_past_cone(cone: &WideCone, width: usize, core_vars: &[usize]) -> Option<PastCone> {
    if width == 0
        || width > MAX_PAST_VARS
        || core_vars.len() != cone.k
        || cone.ineqs.len() > MAX_PAST_INEQS
    {
        return None;
    }
    let mut pm = 0u16;
    for &gv in core_vars {
        if gv >= width {
            return None;
        }
        pm |= 1u16 << gv;
    }
    let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
    for e in &cone.ineqs {
        let mut c = [0i64; MAX_PAST_VARS];
        for (ci, &gv) in core_vars.iter().enumerate() {
            c[gv] = e.c[ci];
        }
        ineqs.push((PastExpr { c }, true));
    }
    Some(PastCone {
        k: width,
        zero_mask: 0,
        pos_mask: pm,
        ineqs,
    })
}

fn refine_transient_phase_leaves(
    ctx: &ConeCtx<'_>,
    leaf: &CertifiedLeaf,
    parent_vol: &Rat,
    steps: usize,
    sv: usize,
) -> Option<Vec<ConePhaseLeaf>> {
    let k = ctx.core_vars.len();
    let mut start = leaf.cone.clone();
    start.pos_mask |= all_pos_mask(k) & !start.zero_mask;
    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut frontier = vec![(
        start,
        vec![init_core],
        vec![vec![LinExpr::ZERO; ctx.sink_len]],
    )];
    for _ in 0..steps {
        let mut next = Vec::new();
        for (cone, hist, shist) in frontier {
            let mut stepped = Vec::new();
            step_symbolic_ops(
                ctx.ops,
                0,
                0,
                &ctx.core_idx,
                &ctx.sink_idx,
                cone,
                hist.last().unwrap().clone(),
                shist.last().unwrap().clone(),
                &mut stepped,
                16,
            )?;
            for out in stepped {
                if out.cone.zero_mask != 0 || out.cone.has_eq {
                    continue;
                }
                let (mut h2, mut sh2) = (hist.clone(), shist.clone());
                h2.push(out.core);
                sh2.push(out.sinks);
                next.push((out.cone, h2, sh2));
                if next.len() > 24 {
                    return None;
                }
            }
        }
        frontier = next;
    }
    let (mut out_leaves, mut sub_total) = (Vec::new(), Rat::zero());
    for (sub_cone, hist, sink_hist) in frontier {
        let hs = cone_halfspaces(&sub_cone);
        let (vol, _) = polytope_volume_and_witness_decomp(k, &hs, false)?;
        if vol.is_zero() {
            continue;
        }
        sub_total = sub_total.add(&vol);
        let wit = cone_interior_witness_nat(k, &hs, ctx.width, ctx.core_vars);
        let parametric_never = ctx.is_parametrically_never(&sub_cone, &hist, wit.as_deref(), sv);
        let past_cone = core_cone_to_past_cone(&sub_cone, ctx.width, ctx.core_vars, true)?;
        out_leaves.push(ConePhaseLeaf {
            past_cone,
            core_cone: Some(cone_open_interior(&sub_cone)),
            density: vol,
            kind: ConePhaseLeafKind::TransientSubCone {
                hist,
                sink_hist,
                parametric_never,
            },
        });
    }
    (&sub_total == parent_vol).then_some(out_leaves)
}

/// Extract exact homogeneous cones + leaf kinds + densities for `PhaseAtlas` (leaves `compute_cone_densities` untouched).
#[must_use]
pub(super) fn extract_cone_phase_leaves(
    ops: &[CompactOp],
    width: usize,
    stop_var: usize,
) -> Option<ConePhasePartition> {
    if width == 0 || width > MAX_PAST_VARS || stop_var >= width {
        return None;
    }
    let Some(plan) = compile_cone_branch_plan(ops, width) else {
        return extract_cyclic_phase_leaves(ops, width, stop_var)
            .or_else(|| extract_wide_phase_leaves(ops, width, stop_var));
    };
    let d = plan.core_vars.len();
    if d == 0 || d > MAX_DECOMP_DIM {
        return None;
    }
    let (_, _, never_src_mask) = split_core_and_sinks(ops, width);
    let ctx = ConeCtx::new(ops, width, &plan.core_vars, &plan.sink_vars, never_src_mask);
    let (mut full_leaves, mut face_leaves, mut total) = (Vec::new(), Vec::new(), Rat::zero());
    for leaf in &plan.leaves {
        let vol = if leaf.cone.zero_mask != 0 {
            Rat::zero()
        } else {
            let hs = cone_halfspaces(&leaf.cone);
            polytope_volume_and_witness_decomp(d, &hs, false)?.0
        };
        if vol.is_zero() {
            if let Some(past_cone) =
                core_cone_to_past_cone(&leaf.cone, width, &plan.core_vars, false)
            {
                face_leaves.push(ConePhaseLeaf {
                    past_cone,
                    core_cone: Some(leaf.cone.clone()),
                    density: Rat::zero(),
                    kind: ConePhaseLeafKind::PlanLeaf {
                        kind: leaf.kind.clone(),
                    },
                });
            }
            continue;
        }
        total = total.add(&vol);
        if let ConeLeafKind::TransientMatrix(ref tp) = leaf.kind {
            if let Some(subs) =
                refine_transient_phase_leaves(&ctx, leaf, &vol, (tp.transient + 1).min(3), stop_var)
            {
                full_leaves.extend(subs);
                continue;
            }
        }
        let past_cone = core_cone_to_past_cone(&leaf.cone, width, &plan.core_vars, false)?;
        full_leaves.push(ConePhaseLeaf {
            past_cone,
            core_cone: Some(leaf.cone.clone()),
            density: vol,
            kind: ConePhaseLeafKind::PlanLeaf {
                kind: leaf.kind.clone(),
            },
        });
    }
    full_leaves.extend(face_leaves);
    Some(ConePhasePartition {
        core_vars: plan.core_vars.to_vec(),
        sink_vars: plan.sink_vars,
        never_src_mask: u16::from(never_src_mask),
        leaves: full_leaves,
        total_density: total,
    })
}
