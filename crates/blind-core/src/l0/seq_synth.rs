//! Multi-step inverse program synthesis from integer sequences (`Program-from-Sequence`).
//!
//! Given an observed integer sequence `(a_0, a_1, ..., a_m)`:
//! 1. Infers the minimal exact C-finite recurrence (order `d <= 5`, zero floats) via fraction-free
//!    Hankel Gaussian elimination.
//! 2. Compiles non-negative companion matrices (Fibonacci, Lucas, Tribonacci, Pell, geometric,
//!    periodic) and non-negative finite-difference Pascal/unipotent matrices (`n`, `n^2`, `n^3`,
//!    triangular numbers, ...) directly into compact canonical D0 PIDs using `synthesize_matrix_dag`.
//! 3. Strictly verifies bit-for-bit that the synthesized PID reproduces EVERY term `a_0..=a_m`
//!    under exact literal evaluation before returning.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, RegionIr};
use serde::Serialize;
use std::sync::{Arc, OnceLock};

use crate::d0::{synthesize_matrix_dag, NatMatrix};
use crate::l0::seq_hankel::{hankel_fast_screen_nat, HankelScreen};
use crate::l0::seq_synth_hier::{
    try_synthesize_prec_call_loop, try_synthesize_prec_rational_call,
    try_synthesize_stern_diatomic_call,
};
use crate::l0::seq_synth_quasi::try_synthesize_quasi_polynomial_pascal;
use crate::literal::{eval_region_literal, step_ops_nat};

/// Synthesis strategy that produced a verified program for a target integer sequence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum SeqSynthMethod {
    /// Non-negative C-finite companion matrix compiled via `synthesize_matrix_dag`.
    CompanionDag { order: usize },
    /// Non-negative affine C-finite companion matrix (`a_{t+d} = sum w_k a_{t+d-k} + c_0`)
    /// compiled via `synthesize_matrix_dag` with a constant register.
    AffineCompanionDag { order: usize },
    /// Signed order-2 C-finite (`a_{t+2} = c_1 a_{t+1} - c_2 a_t`, `c_1^2 >= 4 c_2`)
    /// realized via an exact nonnegative `2x2` trace/determinant matrix.
    SignedOrder2MatrixDag,
    /// Non-negative forward finite-difference Pascal/unipotent matrix compiled via `synthesize_matrix_dag`.
    PolynomialPascalDag { degree: usize },
    /// Degree `>= 2` periodic Ehrhart quasi-polynomial compiled into a non-negative `D0`
    /// block-permutation cyclotomic-Pascal matrix (`M^period` unipotent).
    QuasiPolynomialPascal { degree: usize, period: usize },
    /// Pure periodic rotation matrix compiled via `synthesize_matrix_dag`.
    PeriodicCycleDag { period: usize },
    /// Super-exponential P-recursive linear-ratio recurrence (`a_{t+1} = (c*t + d) * a_t`)
    /// compiled into a verified `depth=1` zero-delta `CALL` multiplication loop.
    PRecursiveCallLoop,
    /// General order-1 rational P-recursive recurrence `(q1*n + q0)*a_{n+1} = (p1*n + p0)*a_n`
    /// compiled into a verified canonical `depth=1` `CALL` multiply + divmod program.
    PRecursiveRationalCall { p1: u64, p0: u64, q1: u64, q0: u64 },
    /// 2-regular Stern diatomic sequence (`s(2k)=s(k), s(2k+1)=s(k)+s(k+1)`) compiled into a
    /// verified canonical `depth=1` `CALL` Dijkstra binary algorithm.
    BinaryDiatomicCall,
}

/// Verified synthesized Blind program reproducing a target integer sequence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SynthesizedSequenceProgram {
    pub pid: String,
    pub width: usize,
    pub ops_count: usize,
    pub output_var: usize,
    pub initial_state: Vec<String>,
    pub recurrence_coeffs: Option<Vec<String>>,
    pub method: SeqSynthMethod,
    pub verified_prefix_len: usize,
    pub limits_mode: String,
    pub depth: usize,
}

fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}

#[inline]
fn abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref().to_nat().unwrap_or(Nat::ZERO)
    } else {
        x.to_nat().unwrap_or(Nat::ZERO)
    }
}

#[inline]
fn signed_from_parts(neg: bool, mag: Nat) -> SignedInt {
    let s = SignedInt::from_nat(&mag);
    if neg {
        s.neg_ref()
    } else {
        s
    }
}

fn normalize_row(row: &mut [SignedInt]) {
    let mut g = Nat::ZERO;
    for x in row.iter() {
        if !x.is_zero() {
            let ax = abs_nat(x);
            g = if g.is_zero() { ax } else { gcd_nat(g, ax) };
            if g.is_one() {
                break;
            }
        }
    }
    if g > Nat::ONE {
        for x in row.iter_mut() {
            if !x.is_zero() {
                let q = abs_nat(x).div_rem(&g).0;
                *x = signed_from_parts(x.is_negative(), q);
            }
        }
    }
    if let Some(first) = row.iter().find(|x| !x.is_zero()) {
        if first.is_negative() {
            for x in row.iter_mut() {
                *x = x.neg_ref();
            }
        }
    }
}

/// Infer the minimal exact C-finite linear recurrence of order `1 <= d <= max_order`:
/// `c[0] * a_{t+d} + c[1] * a_{t+d-1} + ... + c[d] * a_t = 0` with `c[0] > 0` and `gcd = 1`.
///
/// Requires `seq.len() >= 2 * d + 1` so the recurrence is genuinely overdetermined and verified
/// on at least `d + 1` consecutive equations (zero floats).
#[must_use]
pub fn infer_minimal_cfinite_recurrence(
    seq: &[Nat],
    max_order: usize,
) -> Option<(usize, Vec<SignedInt>)> {
    infer_minimal_cfinite_recurrence_from(seq, 1, max_order)
}

fn infer_minimal_cfinite_recurrence_from(
    seq: &[Nat],
    min_order: usize,
    max_order: usize,
) -> Option<(usize, Vec<SignedInt>)> {
    let cap = max_order.min(5);
    let start = min_order.max(1);
    if seq.len() < 3 || cap == 0 || start > cap {
        return None;
    }
    for d in start..=cap {
        if seq.len() < 2 * d + 1 {
            break;
        }
        let ncols = d + 1;
        // Build reduced row basis on columns `[1..ncols, 0]` so `c[0]` is the last (free) column!
        let mut basis: Vec<(usize, Vec<SignedInt>)> = Vec::with_capacity(ncols);
        for t in 0..(seq.len() - d) {
            let mut row = Vec::with_capacity(ncols);
            for j in 1..=d {
                row.push(SignedInt::from_nat(&seq[t + d - j]));
            }
            row.push(SignedInt::from_nat(&seq[t + d]));
            if row.iter().all(SignedInt::is_zero) {
                continue;
            }
            for (pcol, prow) in &basis {
                if row[*pcol].is_zero() {
                    continue;
                }
                let a = prow[*pcol].clone();
                let b = row[*pcol].clone();
                let g = gcd_nat(abs_nat(&a), abs_nat(&b));
                let a_s = if g > Nat::ONE {
                    signed_from_parts(a.is_negative(), abs_nat(&a).div_rem(&g).0)
                } else {
                    a
                };
                let b_s = if g > Nat::ONE {
                    signed_from_parts(b.is_negative(), abs_nat(&b).div_rem(&g).0)
                } else {
                    b
                };
                for c in 0..ncols {
                    row[c] = a_s.mul_ref(&row[c]).sub_ref(&b_s.mul_ref(&prow[c]));
                }
            }
            if let Some(pcol) = row.iter().position(|x| !x.is_zero()) {
                normalize_row(&mut row);
                basis.push((pcol, row));
                if basis.len() == ncols {
                    break;
                }
            }
        }
        // If column `ncols - 1` (`c[0]`) is NOT a pivot, a monic recurrence of order `d` exists!
        if basis.iter().any(|(pc, _)| *pc == ncols - 1) {
            continue;
        }
        basis.sort_by_key(|(pc, _)| *pc);
        let mut num = vec![SignedInt::ZERO; ncols];
        num[ncols - 1] = SignedInt::ONE;
        for (pcol, row) in basis.iter().rev() {
            let mut acc = SignedInt::ZERO;
            for j in (*pcol + 1)..ncols {
                if !row[j].is_zero() && !num[j].is_zero() {
                    acc = acc.add_ref(&row[j].mul_ref(&num[j]));
                }
            }
            let piv = &row[*pcol];
            let piv_abs = abs_nat(piv);
            if !piv_abs.is_one() {
                let ps = SignedInt::from_nat(&piv_abs);
                for slot in &mut num {
                    if !slot.is_zero() {
                        *slot = slot.mul_ref(&ps);
                    }
                }
            }
            num[*pcol] = if piv.is_negative() {
                acc
            } else {
                acc.neg_ref()
            };
        }
        // Unpermute `[1..=d, 0]` -> `[0, 1..=d]`.
        let mut coeffs = Vec::with_capacity(ncols);
        coeffs.push(num[ncols - 1].clone());
        coeffs.extend_from_slice(&num[..d]);
        normalize_row(&mut coeffs);
        if coeffs[0].is_zero() {
            continue;
        }
        // Verify exact satisfaction on EVERY equation `t = 0..seq.len() - d`.
        let mut ok = true;
        for t in 0..(seq.len() - d) {
            let mut acc = SignedInt::ZERO;
            for (j, cj) in coeffs.iter().enumerate() {
                if !cj.is_zero() {
                    acc = acc.add_ref(&cj.mul_ref(&SignedInt::from_nat(&seq[t + d - j])));
                }
            }
            if !acc.is_zero() {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((d, coeffs));
        }
    }
    None
}

/// Compile a target square `NatMatrix` + principal initial state `init_p` + principal output coord
/// `out_p` into a verified `SynthesizedSequenceProgram` using `synthesize_matrix_dag` and checking
/// exact literal reproduction of `seq[0..seq.len()]`!
fn compile_and_verify_matrix(
    mat: &NatMatrix,
    init_p: &[Nat],
    out_p: usize,
    seq: &[Nat],
    method: SeqSynthMethod,
    recurrence_coeffs: Option<Vec<String>>,
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    let syn = synthesize_matrix_dag(mat, max_ops).ok()?;
    let lim = Limits::d0();
    let nodes = decode(&syn.pid, &lim, None).ok()?;
    let ir = lower_tree(&nodes).ok()?;
    let mut init_encoded = vec![Nat::ZERO; ir.width];
    for (p_idx, val) in init_p.iter().enumerate() {
        let enc_idx = *syn.indexmap.get(p_idx)? as usize;
        if enc_idx >= ir.width {
            return None;
        }
        init_encoded[enc_idx] = val.clone();
    }
    let out_enc = *syn.indexmap.get(out_p)? as usize;
    if init_encoded[out_enc] != seq[0] {
        return None;
    }

    // Strictly verify every single step `t = 1..seq.len()` via exact literal evaluation!
    let bgt = BitBudget::default();
    let mut cur = init_encoded.clone();
    for expected in seq.iter().skip(1) {
        let step_res = eval_region_literal(&ir, &cur, &Nat::ONE, None, &bgt).ok()?;
        cur = step_res.values;
        if &cur[out_enc] != expected {
            return None;
        }
    }

    Some(SynthesizedSequenceProgram {
        pid: syn.pid.to_decimal_string(),
        width: ir.width,
        ops_count: syn.ops.len(),
        output_var: out_enc,
        initial_state: init_encoded.iter().map(Nat::to_decimal_string).collect(),
        recurrence_coeffs,
        method,
        verified_prefix_len: seq.len(),
        limits_mode: "d0".to_string(),
        depth: 0,
    })
}

/// Try exact periodic cycle synthesis (`a_{t+p} = a_t`, `1 <= p <= 6`).
fn try_synthesize_periodic(
    seq: &[Nat],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    for p in 1..=6usize {
        if seq.len() < 2 * p {
            continue;
        }
        if (p..seq.len()).all(|i| seq[i] == seq[i - p]) {
            // Rotation matrix `P`: `x_0' = x_1, ..., x_{p-1}' = x_0`!
            let mut data = vec![Nat::ZERO; p * p];
            for i in 0..p {
                data[i * p + ((i + 1) % p)] = Nat::ONE;
            }
            let mat = NatMatrix::from_dense(p, p, data);
            let init_p: Vec<Nat> = seq[..p].to_vec();
            if let Some(res) = compile_and_verify_matrix(
                &mat,
                &init_p,
                0,
                seq,
                SeqSynthMethod::PeriodicCycleDag { period: p },
                None,
                max_ops,
            ) {
                return Some(res);
            }
        }
    }
    None
}

struct CachedPascalTemplate {
    pid: String,
    ir: Arc<RegionIr>,
    ops_count: usize,
    indexmap: Vec<u32>,
    out_enc: usize,
}

/// Maximum polynomial degree synthesized via exact Pascal forward-difference TIPL construction.
pub const MAX_PASCAL_DEGREE: usize = 10;

static PASCAL_TEMPLATES: [OnceLock<Option<CachedPascalTemplate>>; MAX_PASCAL_DEGREE] = [
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
];

fn get_pascal_template(deg: usize) -> Option<&'static CachedPascalTemplate> {
    let slot = PASCAL_TEMPLATES.get(deg.checked_sub(1)?)?;
    slot.get_or_init(|| {
        let dim = deg + 1;
        let mut data = vec![Nat::ZERO; dim * dim];
        for i in 0..dim {
            data[i * dim + i] = Nat::ONE;
            if i + 1 < dim {
                data[i * dim + (i + 1)] = Nat::ONE;
            }
        }
        let mat = NatMatrix::from_dense(dim, dim, data);
        let syn = synthesize_matrix_dag(&mat, None).ok()?;
        let lim = Limits::d0();
        let nodes = decode(&syn.pid, &lim, None).ok()?;
        let ir = lower_tree(&nodes).ok()?;
        let out_enc = *syn.indexmap.first()? as usize;
        if out_enc >= ir.width {
            return None;
        }
        Some(CachedPascalTemplate {
            pid: syn.pid.to_decimal_string(),
            ir,
            ops_count: syn.ops.len(),
            indexmap: syn.indexmap,
            out_enc,
        })
    })
    .as_ref()
}

fn verify_cached_pascal(
    tpl: &CachedPascalTemplate,
    init_p: &[Nat],
    seq: &[Nat],
    deg: usize,
) -> Option<SynthesizedSequenceProgram> {
    let mut init_encoded = vec![Nat::ZERO; tpl.ir.width];
    for (p_idx, val) in init_p.iter().enumerate() {
        let enc_idx = *tpl.indexmap.get(p_idx)? as usize;
        if enc_idx >= tpl.ir.width {
            return None;
        }
        init_encoded[enc_idx] = val.clone();
    }
    if init_encoded[tpl.out_enc] != seq[0] {
        return None;
    }
    let mut cur = init_encoded.clone();
    if let Some(ops) = tpl.ir.flat_ops() {
        for expected in seq.iter().skip(1) {
            step_ops_nat(ops, &mut cur);
            if &cur[tpl.out_enc] != expected {
                return None;
            }
        }
    } else {
        let bgt = BitBudget::default();
        for expected in seq.iter().skip(1) {
            let step_res = eval_region_literal(&tpl.ir, &cur, &Nat::ONE, None, &bgt).ok()?;
            cur = step_res.values;
            if &cur[tpl.out_enc] != expected {
                return None;
            }
        }
    }
    Some(SynthesizedSequenceProgram {
        pid: tpl.pid.clone(),
        width: tpl.ir.width,
        ops_count: tpl.ops_count,
        output_var: tpl.out_enc,
        initial_state: init_encoded.iter().map(Nat::to_decimal_string).collect(),
        recurrence_coeffs: None,
        method: SeqSynthMethod::PolynomialPascalDag { degree: deg },
        verified_prefix_len: seq.len(),
        limits_mode: "d0".to_string(),
        depth: 0,
    })
}

/// Build an exact `(shift + deg + 1) x (shift + deg + 1)` non-negative shift+Pascal matrix:
/// - rows `0..shift` shift `seq[0] <- seq[1] <- ... <- seq[shift]`,
/// - rows `shift..=shift+deg` apply the upper-bidiagonal Pascal forward-difference matrix `U_{deg+1}`.
fn build_shifted_pascal_matrix(shift: usize, deg: usize) -> NatMatrix {
    let dim = shift + deg + 1;
    let mut data = vec![Nat::ZERO; dim * dim];
    for i in 0..shift {
        data[i * dim + (i + 1)] = Nat::ONE;
    }
    for k in 0..=deg {
        let r = shift + k;
        data[r * dim + r] = Nat::ONE;
        if k < deg {
            data[r * dim + (r + 1)] = Nat::ONE;
        }
    }
    NatMatrix::from_dense(dim, dim, data)
}

/// Try exact Pascal forward-difference polynomial synthesis (`deg 1..=10`, zero floats).
///
/// Uses `screen` (`hankel_fast_screen_nat`) to reject impossible non-polynomials in `< 1 us`
/// before allocating any `SignedInt` differences. For `deg <= 8` requires `seq.len() >= deg + 3`
/// (at least two vanishing `(deg + 1)`-th differences); for high-degree lattice Ehrhart
/// polynomials `deg 9..=10` (such as Birkhoff `B_4` `OEIS A002817`, degree 9) allows
/// `seq.len() >= deg + 2` (exact overdetermined vanishing `(deg + 1)`-th difference with Stanley
/// non-negative initial differences).
fn try_synthesize_polynomial_pascal(
    seq: &[Nat],
    screen: &HankelScreen,
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    if seq.len() < 4 {
        return None;
    }
    // Sound modular pre-screen: any degree <= MAX_PASCAL_DEGREE integer polynomial must vanish
    // modulo P at some degree dp <= deg <= MAX_PASCAL_DEGREE.
    if screen
        .poly_degree_mod_p
        .is_none_or(|dp| dp > MAX_PASCAL_DEGREE)
    {
        return None;
    }
    let mut rows: Vec<Vec<SignedInt>> = Vec::with_capacity(MAX_PASCAL_DEGREE + 1);
    rows.push(seq.iter().map(SignedInt::from_nat).collect());

    for deg in 1..=MAX_PASCAL_DEGREE {
        let min_len = if deg >= 9 { deg + 2 } else { deg + 3 };
        if seq.len() < min_len {
            break;
        }
        let prev = rows.last().unwrap();
        let mut cur: Vec<SignedInt> = Vec::with_capacity(prev.len() - 1);
        for w in prev.windows(2) {
            cur.push(w[1].sub_ref(&w[0]));
        }
        rows.push(cur);

        // Check whether `Delta^{deg+1} == 0` identically across all `seq.len() - deg - 1 >= 2` terms.
        let top = rows.last().unwrap();
        let all_zero = top.windows(2).all(|w| w[0] == w[1]);
        if !all_zero {
            continue;
        }
        // Leading forward difference `Delta^deg` is constant; if non-positive, it cannot stay
        // non-negative as a degree-`deg` polynomial (or has strictly smaller degree already handled).
        if !top[0].is_positive() {
            return None;
        }

        // Case 1: Zero-shift direct Pascal `U_{deg+1}` (all `Delta^k seq[0] >= 0`).
        let dim = deg + 1;
        if rows.iter().all(|r| !r[0].is_negative()) {
            let init_diffs: Vec<Nat> = rows
                .iter()
                .map(|r| r[0].to_nat().unwrap_or(Nat::ZERO))
                .collect();
            if let Some(tpl) = get_pascal_template(deg) {
                if max_ops.is_none_or(|cap| tpl.ops_count <= cap) {
                    if let Some(res) = verify_cached_pascal(tpl, &init_diffs[..dim], seq, deg) {
                        return Some(res);
                    }
                } else {
                    let mat = build_shifted_pascal_matrix(0, deg);
                    if let Some(res) = compile_and_verify_matrix(
                        &mat,
                        &init_diffs[..dim],
                        0,
                        seq,
                        SeqSynthMethod::PolynomialPascalDag { degree: deg },
                        None,
                        max_ops,
                    ) {
                        return Some(res);
                    }
                }
            }
            return None;
        }

        // Case 2: Signed initial differences at `n = 0` that stabilize to all non-negative at
        // a small prefix shift `1 <= shift <= 4` (with strictly overdetermined tail).
        for shift in 1..=4usize {
            if seq.len() < shift + deg + 3 {
                break;
            }
            if rows
                .iter()
                .all(|r| r.len() > shift && !r[shift].is_negative())
            {
                let mut init_p: Vec<Nat> = seq[..shift].to_vec();
                for r in &rows {
                    init_p.push(r[shift].to_nat().unwrap_or(Nat::ZERO));
                }
                let mat = build_shifted_pascal_matrix(shift, deg);
                if let Some(res) = compile_and_verify_matrix(
                    &mat,
                    &init_p,
                    0,
                    seq,
                    SeqSynthMethod::PolynomialPascalDag { degree: deg },
                    None,
                    max_ops,
                ) {
                    return Some(res);
                }
            }
        }
        return None;
    }
    None
}

/// Exact integer square root `floor(sqrt(n))` using Newton iteration (zero floats).
fn isqrt_nat(n: &Nat) -> Nat {
    if n.is_zero() || n.is_one() {
        return n.clone();
    }
    if let Some(v) = n.to_u128() {
        let shift = (128 - v.leading_zeros()).div_ceil(2);
        let mut x = if shift >= 128 {
            u128::MAX
        } else {
            1u128 << shift
        };
        loop {
            let next = (x + v / x) >> 1;
            if next >= x {
                return Nat::from_u128(x);
            }
            x = next;
        }
    }
    let shift = n.bit_len().div_ceil(2);
    let mut x = Nat::from_u64(2)
        .pow_u64_budget(shift, &BitBudget::unbounded())
        .unwrap_or_else(|_| n.clone());
    loop {
        let q = n.div_rem(&x).0;
        let next = x.add_ref(&q).div_rem_u64(2).0;
        if next >= x {
            return x;
        }
        x = next;
    }
}

/// Try exact affine D0 realization `a_{t+d_aff} = sum_{k=1}^{d_aff} w_k a_{t+d_aff-k} + c_0`
/// (`w_k >= 0`, `c_0 >= 1`) by factoring `(x - 1)` out of a minimal C-finite recurrence with
/// `P(1) == 0`.
fn try_synthesize_affine_from_cfinite(
    seq: &[Nat],
    d: usize,
    coeffs: &[SignedInt],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    if d < 2 || coeffs.len() != d + 1 || coeffs[0] != SignedInt::ONE {
        return None;
    }
    let sum = coeffs.iter().fold(SignedInt::ZERO, |acc, c| acc.add_ref(c));
    if !sum.is_zero() {
        return None;
    }
    // Synthetic division by (x - 1): q[0] = 1, q[j] = q[j - 1] + coeffs[j].
    let d_aff = d - 1;
    let mut q = Vec::with_capacity(d_aff + 1);
    q.push(SignedInt::ONE);
    for c in coeffs.iter().skip(1).take(d_aff) {
        let next = q.last().unwrap().add_ref(c);
        q.push(next);
    }
    if !q.last().unwrap().add_ref(&coeffs[d]).is_zero() {
        return None;
    }
    if !q[1..].iter().all(|c| !c.is_positive()) {
        return None;
    }
    let weights: Vec<Nat> = q[1..]
        .iter()
        .map(|c| c.neg_ref().to_nat().unwrap_or(Nat::ZERO))
        .collect();
    let lin_at = |t: usize| -> Nat {
        let mut acc = Nat::ZERO;
        for k in 1..=d_aff {
            if !weights[k - 1].is_zero() {
                acc = acc.add_ref(&weights[k - 1].mul_ref(&seq[t + d_aff - k]));
            }
        }
        acc
    };
    let c0 = seq[d_aff].sub_checked(&lin_at(0))?;
    if c0.is_zero() {
        return None;
    }
    for t in 1..(seq.len() - d_aff) {
        if lin_at(t).add_ref(&c0) != seq[t + d_aff] {
            return None;
        }
    }
    // Compile (d_aff + 1) x (d_aff + 1) companion matrix with constant register holding `c0`.
    let dim = d_aff + 1;
    let mut data = vec![Nat::ZERO; dim * dim];
    for i in 0..(d_aff - 1) {
        data[i * dim + (i + 1)] = Nat::ONE;
    }
    for k in 0..d_aff {
        data[(d_aff - 1) * dim + k] = weights[d_aff - 1 - k].clone();
    }
    data[(d_aff - 1) * dim + d_aff] = Nat::ONE;
    data[d_aff * dim + d_aff] = Nat::ONE;
    let mat = NatMatrix::from_dense(dim, dim, data);
    let mut init_p: Vec<Nat> = seq[..d_aff].to_vec();
    init_p.push(c0);
    let rec_strs: Vec<String> = coeffs.iter().map(ToString::to_string).collect();
    compile_and_verify_matrix(
        &mat,
        &init_p,
        0,
        seq,
        SeqSynthMethod::AffineCompanionDag { order: d_aff },
        Some(rec_strs),
        max_ops,
    )
}

/// Direct order-1 affine fallback `a_{t+1} = w * a_t + c_0` for short prefixes (`len >= 4`)
/// or when `max_order == 1` prevents order-2 homogeneous Hankel inference.
fn try_synthesize_affine_order1(
    seq: &[Nat],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    if seq.len() < 4 {
        return None;
    }
    let d0 = seq[1].sub_checked(&seq[0])?;
    let d1 = seq[2].sub_checked(&seq[1])?;
    if d0.is_zero() {
        return None;
    }
    let (w, rem) = d1.div_rem(&d0);
    if !rem.is_zero() || w.is_zero() {
        return None;
    }
    let c0 = seq[1].sub_checked(&w.mul_ref(&seq[0]))?;
    if c0.is_zero() {
        return None;
    }
    for win in seq.windows(2) {
        if w.mul_ref(&win[0]).add_ref(&c0) != win[1] {
            return None;
        }
    }
    let mat = NatMatrix::from_dense(2, 2, vec![w.clone(), Nat::ONE, Nat::ZERO, Nat::ONE]);
    let init_p = vec![seq[0].clone(), c0];
    let c1_neg = SignedInt::from_nat(&w.add_u64(1)).neg_ref();
    let rec_strs = vec![
        SignedInt::ONE.to_string(),
        c1_neg.to_string(),
        SignedInt::from_nat(&w).to_string(),
    ];
    compile_and_verify_matrix(
        &mat,
        &init_p,
        0,
        seq,
        SeqSynthMethod::AffineCompanionDag { order: 1 },
        Some(rec_strs),
        max_ops,
    )
}

/// Try exact nonnegative `2x2` trace/determinant realization for signed order-2 C-finite
/// recurrences `a_{t+2} = c_1 * a_{t+1} - c_2 * a_t` with `c_1 >= 2`, `c_2 >= 1`, `c_1^2 >= 4*c_2`.
fn try_synthesize_signed_order2(
    seq: &[Nat],
    coeffs: &[SignedInt],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    if coeffs.len() != 3
        || coeffs[0] != SignedInt::ONE
        || !coeffs[1].is_negative()
        || !coeffs[2].is_positive()
    {
        return None;
    }
    let c1 = coeffs[1].neg_ref().to_nat()?;
    let c2 = coeffs[2].to_nat()?;
    if c1 < Nat::from_u64(2) || c2.is_zero() {
        return None;
    }
    let disc = c1
        .mul_ref(&c1)
        .sub_checked(&c2.mul_ref(&Nat::from_u64(4)))?;
    let s = isqrt_nat(&disc);
    let a_lo = c1.sub_checked(&s)?.add_u64(1).div_rem_u64(2).0;
    let a_hi = c1.add_ref(&s).div_rem_u64(2).0;

    let mut best: Option<(Nat, [Nat; 4], Nat)> = None;
    let mut consider = |a: &Nat, b: &Nat, c: &Nat, d: &Nat, v0: &Nat| {
        let score = a.add_ref(b).add_ref(c).add_ref(d);
        let replace = match &best {
            None => true,
            Some((best_score, _, _)) => score < *best_score,
        };
        if replace {
            best = Some((
                score,
                [a.clone(), b.clone(), c.clone(), d.clone()],
                v0.clone(),
            ));
        }
    };

    let mut a = a_lo;
    for _ in 0..64 {
        if a > a_hi {
            break;
        }
        let Some(rhs) = seq[1].sub_checked(&a.mul_ref(&seq[0])) else {
            break;
        };
        let d = c1.sub_checked(&a)?;
        if let Some(p) = a.mul_ref(&d).sub_checked(&c2) {
            if p.is_zero() {
                if rhs.is_zero() {
                    consider(&a, &Nat::ZERO, &Nat::ZERO, &d, &Nat::ZERO);
                } else {
                    consider(&a, &Nat::ONE, &Nat::ZERO, &d, &rhs);
                }
            } else {
                consider(&a, &Nat::ONE, &p, &d, &rhs);
                for b_u64 in 2u64..=64 {
                    let b = Nat::from_u64(b_u64);
                    if b > p {
                        break;
                    }
                    let (c_div, p_rem) = p.div_rem(&b);
                    if !p_rem.is_zero() {
                        continue;
                    }
                    let (v0_q, rhs_rem) = rhs.div_rem(&b);
                    if rhs_rem.is_zero() {
                        consider(&a, &b, &c_div, &d, &v0_q);
                    }
                    if c_div > b {
                        let (v0_q2, rhs_rem2) = rhs.div_rem(&c_div);
                        if rhs_rem2.is_zero() {
                            consider(&a, &c_div, &b, &d, &v0_q2);
                        }
                    }
                }
            }
        }
        a = a.add_u64(1);
    }

    let (_, [ma, mb, mc, md], v0) = best?;
    let mat = NatMatrix::from_dense(2, 2, vec![ma, mb, mc, md]);
    let init_p = vec![seq[0].clone(), v0];
    let rec_strs: Vec<String> = coeffs.iter().map(ToString::to_string).collect();
    compile_and_verify_matrix(
        &mat,
        &init_p,
        0,
        seq,
        SeqSynthMethod::SignedOrder2MatrixDag,
        Some(rec_strs),
        max_ops,
    )
}

/// Synthesize a verified compact Blind PID reproducing `seq = [a_0, a_1, ..., a_m]` from step 0.
#[must_use]
pub fn synthesize_program_for_sequence(
    seq: &[Nat],
    max_order: usize,
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    if seq.len() < 3 {
        return None;
    }
    // 1. Periodic cycles (constant, period 2..=6).
    if let Some(res) = try_synthesize_periodic(seq, max_ops) {
        return Some(res);
    }
    // Fast < 1 us modular Hankel + finite-difference pre-screen over F_P (zero BigInt allocs).
    let screen = hankel_fast_screen_nat(seq);
    // 2. Non-negative forward finite-difference Pascal/unipotent synthesis (`deg 1..=10`)
    //    in O(N) before Hankel Gaussian elimination!
    if let Some(res) = try_synthesize_polynomial_pascal(seq, &screen, max_ops) {
        return Some(res);
    }
    // 3. C-finite synthesis (positive companion, affine D0 companion, signed order-2 2x2 realization).
    //    Sound lower bound: any monic C-finite recurrence has order d >= min_lrs_order_mod_p!
    let cfinite_cap = max_order.min(5);
    let cfinite_res = if screen.min_lrs_order_mod_p <= cfinite_cap {
        infer_minimal_cfinite_recurrence_from(seq, screen.min_lrs_order_mod_p.max(1), max_order)
    } else {
        None
    };
    if let Some((d, coeffs)) = cfinite_res {
        if coeffs[0] == SignedInt::ONE && coeffs[1..].iter().all(|c| !c.is_positive()) {
            let weights: Vec<Nat> = coeffs[1..]
                .iter()
                .map(|c| c.neg_ref().to_nat().unwrap_or(Nat::ZERO))
                .collect();
            // Companion matrix in ascending lag order `[a_t, a_{t+1}, ..., a_{t+d-1}]`:
            // row i < d-1: e_{i+1}; row d-1: [w_d, w_{d-1}, ..., w_1]!
            let mut data = vec![Nat::ZERO; d * d];
            for i in 0..(d - 1) {
                data[i * d + (i + 1)] = Nat::ONE;
            }
            for k in 0..d {
                data[(d - 1) * d + k] = weights[d - 1 - k].clone();
            }
            let mat = NatMatrix::from_dense(d, d, data);
            let init_p: Vec<Nat> = seq[..d].to_vec();
            let rec_strs: Vec<String> = coeffs.iter().map(ToString::to_string).collect();
            if let Some(res) = compile_and_verify_matrix(
                &mat,
                &init_p,
                0,
                seq,
                SeqSynthMethod::CompanionDag { order: d },
                Some(rec_strs),
                max_ops,
            ) {
                return Some(res);
            }
        }
        // 3b. Affine D0 companion recurrence (`P(1) == 0`, e.g. Mersenne `a_{n+1} = 2*a_n + 1`).
        if let Some(res) = try_synthesize_affine_from_cfinite(seq, d, &coeffs, max_ops) {
            return Some(res);
        }
        // 3c. Signed order-2 trace/det nonnegative 2x2 realization (e.g. EvenFibonacci).
        if d == 2 {
            if let Some(res) = try_synthesize_signed_order2(seq, &coeffs, max_ops) {
                return Some(res);
            }
        }
    } else if screen.min_lrs_order_mod_p <= 2 {
        if let Some(res) = try_synthesize_affine_order1(seq, max_ops) {
            return Some(res);
        }
    }
    // 4. Degree >= 2 periodic Ehrhart quasi-polynomials via cyclotomic-Pascal D0 matrices.
    if let Some(res) = try_synthesize_quasi_polynomial_pascal(seq, max_ops) {
        return Some(res);
    }
    // 5. Super-exponential P-recursive `depth=1` `CALL` multiplication loop (`a_{t+1} = (c*t+d)*a_t`).
    if let Some(res) = try_synthesize_prec_call_loop(seq, max_ops) {
        return Some(res);
    }
    // 6. General rational-factor order-1 P-recursive `CALL` (`A000108` Catalan, `A000984` CentralBinomial).
    if let Some(res) = try_synthesize_prec_rational_call(seq, max_ops) {
        return Some(res);
    }
    // 7. 2-regular Stern diatomic `CALL` (`A002487`).
    try_synthesize_stern_diatomic_call(seq, max_ops)
}
