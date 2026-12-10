//! Exact degree `>= 2` Ehrhart quasi-polynomial synthesis via cyclotomic-Pascal `D0` matrices.
//!
//! For candidate periods `p in [2, 3, 4, 5, 6]` and degrees `2 <= d <= 6`, partitions an observed
//! sequence `seq` into `p` residue slices `s^{(r)}_k = seq[p * k + r]` (`r = 0..p`).
//! When every residue slice has non-negative forward finite differences up to degree `<= d`
//! (with `Delta^{d+1} s^{(r)} == 0` and at least one slice of exact degree `d >= 2`), compiles
//! the sequence into a single non-negative `D0` block-permutation Pascal matrix `M` of size
//! `p * (d + 1)` such that:
//! - `(M^t x_0)[0] == seq[t]` for all `t >= 0`,
//! - `M^p = block_diag(U_{d+1}, ..., U_{d+1})` is strictly unipotent, so `try_eval_cyclotomic_power`
//!   (and `O(log T)` D0 powering) evaluates huge horizons (`r = 10^12`) with zero floats.

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, RegionIr};
use std::sync::{Arc, OnceLock};

use crate::d0::{synthesize_matrix_dag, NatMatrix};
use crate::l0::seq_synth::{SeqSynthMethod, SynthesizedSequenceProgram};
use crate::literal::{eval_region_literal, step_ops_nat};

/// Supported quasi-polynomial periods (ordered smallest-first to guarantee minimal period).
pub const QUASI_PERIODS: [usize; 5] = [2, 3, 4, 5, 6];
/// Minimum quasi-polynomial degree handled by this synthesizer (`deg 0, 1` use simpler D0 forms).
pub const MIN_QUASI_DEGREE: usize = 2;
/// Maximum quasi-polynomial degree handled by this synthesizer.
pub const MAX_QUASI_DEGREE: usize = 6;
const NUM_QUASI_DEGREES: usize = MAX_QUASI_DEGREE - MIN_QUASI_DEGREE + 1;

struct CachedQuasiTemplate {
    pid: String,
    ir: Arc<RegionIr>,
    ops_count: usize,
    indexmap: Vec<u32>,
    out_enc: usize,
}

static QUASI_TEMPLATES: [[OnceLock<Option<CachedQuasiTemplate>>; NUM_QUASI_DEGREES]; 5] = [
    [
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
    ],
    [
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
    ],
    [
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
    ],
    [
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
    ],
    [
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
        OnceLock::new(),
    ],
];

/// Compute minimal non-negative forward-difference polynomial degree `deg <= max_deg` for a single
/// residue slice, returning `(deg, [Delta^0 s_0, ..., Delta^deg s_0])` iff all forward differences
/// up to `Delta^{deg+1}` are non-negative and `Delta^{deg+1}` vanishes identically across `slice`.
fn infer_nonneg_slice_diffs(slice: &[Nat], max_deg: usize) -> Option<(usize, Vec<Nat>)> {
    if slice.len() < 2 {
        return None;
    }
    let mut init_diffs = Vec::with_capacity(max_deg + 1);
    init_diffs.push(slice[0].clone());
    let mut cur: Vec<Nat> = slice.to_vec();

    for deg in 0..=max_deg {
        if cur.len() < 2 {
            return None;
        }
        let mut next = Vec::with_capacity(cur.len() - 1);
        let mut all_zero = true;
        for w in cur.windows(2) {
            let diff = w[1].sub_checked(&w[0])?;
            if !diff.is_zero() {
                all_zero = false;
            }
            next.push(diff);
        }
        if all_zero {
            return Some((deg, init_diffs));
        }
        if deg == max_deg {
            return None;
        }
        init_diffs.push(next[0].clone());
        cur = next;
    }
    None
}

/// Infer the minimal `(period, degree, padded_slice_init_diffs)` for a non-negative Ehrhart
/// quasi-polynomial (`period in [2, 3, 4, 5, 6]`, `2 <= degree <= 6`), requiring
/// `seq.len() >= period * (degree + 2)` to prevent overfitting short prefixes.
#[must_use]
pub fn infer_quasi_polynomial_diffs(seq: &[Nat]) -> Option<(usize, usize, Vec<Vec<Nat>>)> {
    for &p in &QUASI_PERIODS {
        // Need at least `p * (MIN_QUASI_DEGREE + 2) = 4 * p` terms even for degree 2.
        if seq.len() < p * (MIN_QUASI_DEGREE + 2) {
            continue;
        }
        let mut raw_slices: Vec<(usize, Vec<Nat>)> = Vec::with_capacity(p);
        let mut max_deg = 0usize;
        let mut ok = true;
        for r in 0..p {
            let slice: Vec<Nat> = seq.iter().skip(r).step_by(p).cloned().collect();
            let Some((deg_r, diffs_r)) = infer_nonneg_slice_diffs(&slice, MAX_QUASI_DEGREE) else {
                ok = false;
                break;
            };
            if deg_r > max_deg {
                max_deg = deg_r;
            }
            raw_slices.push((deg_r, diffs_r));
        }
        if !ok || !(MIN_QUASI_DEGREE..=MAX_QUASI_DEGREE).contains(&max_deg) {
            continue;
        }
        // Strictly enforce `seq.len() >= p * (d + 2)` so every residue slice has `>= d + 2` terms.
        if seq.len() < p * (max_deg + 2) {
            continue;
        }
        let h = max_deg + 1;
        let padded: Vec<Vec<Nat>> = raw_slices
            .into_iter()
            .map(|(_, mut diffs)| {
                diffs.resize(h, Nat::ZERO);
                diffs
            })
            .collect();
        return Some((p, max_deg, padded));
    }
    None
}

/// Construct the exact non-negative `p * (d + 1)` cyclotomic-Pascal block-permutation matrix `M`:
/// - Block `r < p - 1` receives block `r + 1`,
/// - Block `p - 1` receives `U_{d+1} * (block 0)` where `U_{d+1}` is the upper-bidiagonal Pascal
///   forward-difference shift (`(U v)_j = v_j + v_{j+1}`, `(U v)_d = v_d`).
///
/// Then `M^p = block_diag(U_{d+1}, ..., U_{d+1})` is strictly unipotent and `(M^t x_0)[0] == seq[t]`.
#[must_use]
pub fn build_quasi_pascal_matrix(period: usize, degree: usize) -> NatMatrix {
    let h = degree + 1;
    let dim = period * h;
    let mut data = vec![Nat::ZERO; dim * dim];
    for r in 0..(period - 1) {
        for j in 0..h {
            let row = r * h + j;
            let col = (r + 1) * h + j;
            data[row * dim + col] = Nat::ONE;
        }
    }
    let last_base = (period - 1) * h;
    for j in 0..h {
        let row = last_base + j;
        data[row * dim + j] = Nat::ONE;
        if j + 1 < h {
            data[row * dim + (j + 1)] = Nat::ONE;
        }
    }
    NatMatrix::from_dense(dim, dim, data)
}

fn get_quasi_template(period: usize, degree: usize) -> Option<&'static CachedQuasiTemplate> {
    let p_idx = QUASI_PERIODS.iter().position(|&p| p == period)?;
    let d_idx = degree.checked_sub(MIN_QUASI_DEGREE)?;
    let slot = QUASI_TEMPLATES.get(p_idx)?.get(d_idx)?;
    slot.get_or_init(|| {
        let mat = build_quasi_pascal_matrix(period, degree);
        let syn = synthesize_matrix_dag(&mat, None).ok()?;
        let lim = Limits::d0();
        let nodes = decode(&syn.pid, &lim, None).ok()?;
        let ir = lower_tree(&nodes).ok()?;
        let out_enc = *syn.indexmap.first()? as usize;
        if out_enc >= ir.width {
            return None;
        }
        Some(CachedQuasiTemplate {
            pid: syn.pid.to_decimal_string(),
            ir,
            ops_count: syn.ops.len(),
            indexmap: syn.indexmap,
            out_enc,
        })
    })
    .as_ref()
}

/// Synthesize a verified `D0` cyclotomic-Pascal PID for a degree `2..=6`, period `p in [2,3,4,5,6]`
/// non-negative Ehrhart quasi-polynomial sequence.
#[must_use]
pub fn try_synthesize_quasi_polynomial_pascal(
    seq: &[Nat],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    let (period, degree, padded_diffs) = infer_quasi_polynomial_diffs(seq)?;
    let tpl = get_quasi_template(period, degree)?;
    if max_ops.is_some_and(|cap| tpl.ops_count > cap) {
        return None;
    }

    let h = degree + 1;
    let mut init_encoded = vec![Nat::ZERO; tpl.ir.width];
    for (r, diffs) in padded_diffs.iter().enumerate() {
        for (j, val) in diffs.iter().enumerate() {
            let p_idx = r * h + j;
            let enc_idx = *tpl.indexmap.get(p_idx)? as usize;
            if enc_idx >= tpl.ir.width {
                return None;
            }
            init_encoded[enc_idx] = val.clone();
        }
    }
    if init_encoded[tpl.out_enc] != seq[0] {
        return None;
    }

    // Strictly verify exact bit-for-bit reproduction of EVERY observed term `seq[0..]`.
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
        method: SeqSynthMethod::QuasiPolynomialPascal { degree, period },
        verified_prefix_len: seq.len(),
        limits_mode: "d0".to_string(),
        depth: 0,
    })
}
