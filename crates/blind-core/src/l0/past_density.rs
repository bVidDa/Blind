//! Exact zero-float asymptotic Garden-of-Eden density and Forest-of-the-Past profile (`d <= 12`).
//!
//! Partitions `(0, ∞)^d` into full-dimensional linear pieces `(C_j, M_j)`, pushes invertible
//! pieces into exact homogeneous image cones `Y_j = M_j(C_j)` with lattice index `|det(M_j)|`,
//! and computes the exact rational complement density via `ehrhart_decomp` + inclusion-exclusion.

use blind_bigint::{Nat, SignedInt};
use blind_cone::mixed::MixedSign;
use blind_ir::past::{
    box_goe_permille, compute_backward_basin, cone_subsumes, PastCone, PastExpr, MAX_PAST_VARS,
};
use blind_ir::CompactOp;
use serde::Serialize;
use smallvec::SmallVec;

use crate::l0::ehrhart::{abs_nat, gcd_nat, ExactRatio, LinearHalfspace, Rat};
use crate::l0::ehrhart_decomp::{polytope_volume_and_witness_decomp, MAX_DECOMP_DIM};
use crate::l0::past_basin::{BACKWARD_BASIN_MAX_CONES, BACKWARD_BASIN_MAX_DEPTH};

const MAX_DENSITY_LEAVES: usize = 64;
const MAX_IE_EVALS: usize = 256;
const DEFAULT_BOX_BOUND: u64 = 5;

/// Complete Forest-of-the-Past profile for a flat L0 program and `stop_var`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PastForestProfile {
    pub is_conservative: bool,
    pub box_goe_permille: u32,
    pub exact_goe_density: Option<ExactRatio>,
    pub basin_saturated: bool,
    pub basin_layers: usize,
    pub basin_cones: usize,
}

struct OpenLeaf {
    cone: PastCone,
    vals: [PastExpr; MAX_PAST_VARS],
}

fn open_orthant(d: usize) -> PastCone {
    PastCone {
        k: d,
        zero_mask: 0,
        pos_mask: (1u16 << d) - 1,
        ineqs: SmallVec::new(),
    }
}

fn apply_transfer(
    op: &CompactOp,
    s_min: usize,
    rem: Option<(usize, PastExpr)>,
    d: usize,
    vals: &mut [PastExpr; MAX_PAST_VARS],
) -> Option<()> {
    let amt = vals[s_min];
    vals[s_min] = PastExpr::ZERO;
    if let Some((s_rem, expr)) = rem {
        vals[s_rem] = expr;
    }
    if !amt.is_zero(d) {
        for &t in op.target_slice() {
            vals[t as usize] = vals[t as usize].add(&amt, d)?;
        }
    }
    Some(())
}

fn enumerate_open_leaves(
    ops: &[CompactOp],
    d: usize,
    pc: usize,
    mut cone: PastCone,
    mut vals: [PastExpr; MAX_PAST_VARS],
    out: &mut Vec<OpenLeaf>,
) -> Option<()> {
    if out.len() >= MAX_DENSITY_LEAVES {
        return None;
    }
    for i in pc..ops.len() {
        let op = ops[i];
        if op.nsrc == 0 {
            continue;
        }
        let mut dead = false;
        for &gv in op.guard_slice() {
            match cone.classify_sign(&vals[gv as usize]) {
                MixedSign::Zero => {
                    dead = true;
                    break;
                }
                MixedSign::Pos => {}
                MixedSign::NonNeg => {
                    let Some(next) = cone.with_ineq(vals[gv as usize], true).ok()? else {
                        return Some(());
                    };
                    cone = next;
                }
                _ => return None,
            }
        }
        if dead {
            continue;
        }
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            apply_transfer(&op, op.sources[0] as usize, None, d, &mut vals)?;
            continue;
        }
        let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
        let diff = vals[s1].sub(&vals[s0], d)?;
        match cone.classify_sign(&diff) {
            MixedSign::Zero | MixedSign::Pos | MixedSign::NonNeg => {
                apply_transfer(&op, s0, Some((s1, diff)), d, &mut vals)?;
            }
            MixedSign::Neg | MixedSign::NonPos => {
                apply_transfer(&op, s1, Some((s0, diff.neg(d)?)), d, &mut vals)?;
            }
            MixedSign::Unknown => {
                if let Some(c_lt) = cone.with_ineq(diff, true).ok()? {
                    let mut v_lt = vals;
                    apply_transfer(&op, s0, Some((s1, diff)), d, &mut v_lt)?;
                    enumerate_open_leaves(ops, d, i + 1, c_lt, v_lt, out)?;
                }
                let nd = diff.neg(d)?;
                if let Some(c_gt) = cone.with_ineq(nd, true).ok()? {
                    apply_transfer(&op, s1, Some((s0, nd)), d, &mut vals)?;
                    return enumerate_open_leaves(ops, d, i + 1, c_gt, vals, out);
                }
                return Some(());
            }
        }
    }
    (out.len() < MAX_DENSITY_LEAVES).then(|| out.push(OpenLeaf { cone, vals }))
}

/// Exact `d × d` integer matrix inversion via `Rat` Gauss-Jordan on `[M | I]`.
fn invert_integer_matrix(
    vals: &[PastExpr; MAX_PAST_VARS],
    d: usize,
) -> Option<(Nat, Vec<Vec<SignedInt>>)> {
    let mut aug: Vec<Vec<Rat>> = (0..d)
        .map(|r| {
            let mut row: Vec<Rat> = (0..d).map(|c| Rat::from_i64(vals[r].c[c])).collect();
            row.extend((0..d).map(|c| if c == r { Rat::one() } else { Rat::zero() }));
            row
        })
        .collect();
    let mut det = Rat::one();
    for col in 0..d {
        let piv_row = (col..d).find(|&r| !aug[r][col].is_zero())?;
        if piv_row != col {
            aug.swap(col, piv_row);
            det = det.neg();
        }
        let piv = aug[col][col].clone();
        det = det.mul(&piv);
        for slot in aug[col].iter_mut().skip(col) {
            *slot = slot.div(&piv);
        }
        for r in 0..d {
            if r == col || aug[r][col].is_zero() {
                continue;
            }
            let factor = aug[r][col].clone();
            for c in col..2 * d {
                let sub = factor.mul(&aug[col][c]);
                aug[r][c] = aug[r][c].sub(&sub);
            }
        }
    }
    let abs_det = abs_nat(&det.num);
    if abs_det.is_zero() {
        return None;
    }
    let scale = Rat::from_parts(SignedInt::from_nat(&abs_det), Nat::ONE);
    let adj = aug
        .iter()
        .map(|row| row[d..].iter().map(|v| v.mul(&scale).num).collect())
        .collect();
    Some((abs_det, adj))
}

fn push_signed_ineq(cone: &mut PastCone, row: &[SignedInt], d: usize) -> Result<bool, ()> {
    let g = row.iter().take(d).fold(Nat::ZERO, |acc, v| {
        let av = abs_nat(v);
        if av.is_zero() {
            acc
        } else if acc.is_zero() {
            av
        } else {
            gcd_nat(acc, av)
        }
    });
    let mut expr = PastExpr::ZERO;
    for (i, v) in row.iter().enumerate().take(d) {
        if v.is_zero() {
            continue;
        }
        let av = abs_nat(v);
        let q = if g > Nat::ONE { av.div_rem(&g).0 } else { av }
            .to_u64()
            .ok_or(())?;
        expr.c[i] = if v.is_negative() {
            (q <= i64::MAX as u64).then_some(-(q as i64)).ok_or(())?
        } else {
            i64::try_from(q).map_err(|_| ())?
        };
    }
    match cone.with_ineq(expr, true).map_err(|_| ())? {
        Some(next) => {
            *cone = next;
            Ok(true)
        }
        None => Ok(false),
    }
}

fn leaf_image_cone(leaf: &OpenLeaf, d: usize) -> Result<Option<(PastCone, Nat)>, ()> {
    let Some((abs_det, b_mat)) = invert_integer_matrix(&leaf.vals, d) else {
        return Ok(None);
    };
    let mut y_cone = open_orthant(d);
    for row in b_mat.iter().take(d) {
        if !push_signed_ineq(&mut y_cone, row, d)? {
            return Ok(None);
        }
    }
    for &(u, _) in &leaf.cone.ineqs {
        let mut row = vec![SignedInt::ZERO; d];
        for (i, b_row) in b_mat.iter().enumerate().take(d) {
            if u.c[i] != 0 {
                let cu = SignedInt::from_i64(u.c[i]);
                for (slot, bij) in row.iter_mut().zip(b_row.iter()).take(d) {
                    *slot = slot.add_ref(&cu.mul_ref(bij));
                }
            }
        }
        if !push_signed_ineq(&mut y_cone, &row, d)? {
            return Ok(None);
        }
    }
    Ok(y_cone.is_feasible().then_some((y_cone, abs_det)))
}

fn intersect_open_cones(a: &PastCone, b: &PastCone) -> Result<Option<PastCone>, ()> {
    let mut acc = a.clone();
    for &(u, _) in &b.ineqs {
        let Some(next) = acc.with_ineq(u, true).map_err(|_| ())? else {
            return Ok(None);
        };
        acc = next;
    }
    Ok(acc.is_feasible().then_some(acc))
}

fn cone_vol(cone: &PastCone) -> Option<Rat> {
    let hs: Vec<LinearHalfspace> = cone
        .ineqs
        .iter()
        .map(|&(u, _)| LinearHalfspace {
            coeffs: u.c[..cone.k].to_vec(),
            rhs: 0,
        })
        .collect();
    polytope_volume_and_witness_decomp(cone.k, &hs, false).map(|(vol, _)| vol)
}

fn ie_volume(
    cones: &[PastCone],
    start: usize,
    depth: usize,
    cur: Option<&PastCone>,
    evals: &mut usize,
    total: &mut Rat,
) -> Option<()> {
    for idx in start..cones.len() {
        let inter = match cur {
            None => cones[idx].clone(),
            Some(c) => match intersect_open_cones(c, &cones[idx]).ok()? {
                Some(ic) => ic,
                None => continue,
            },
        };
        *evals += 1;
        if *evals > MAX_IE_EVALS {
            return None;
        }
        let vol = cone_vol(&inter)?;
        if !vol.is_zero() {
            *total = if depth % 2 == 1 {
                total.add(&vol)
            } else {
                total.sub(&vol)
            };
            ie_volume(cones, idx + 1, depth + 1, Some(&inter), evals, total)?;
        }
    }
    Some(())
}

/// Exact rational asymptotic Garden-of-Eden density `p / q` (`gcd(p, q) = 1`, zero floats)
/// of a flat L0 program `ops` on `N^width` (`1 <= width <= 12`).
#[must_use]
pub fn exact_goe_density(ops: &[CompactOp], width: usize) -> Option<ExactRatio> {
    if width == 0 || width > MAX_DECOMP_DIM {
        return None;
    }
    if !ops.iter().all(|op| {
        op.src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
            .all(|&v| (v as usize) < width)
    }) {
        return None;
    }

    let mut id_vals = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in id_vals.iter_mut().enumerate().take(width) {
        *slot = PastExpr::unit(i);
    }
    let mut leaves = Vec::new();
    enumerate_open_leaves(ops, width, 0, open_orthant(width), id_vals, &mut leaves)?;

    let mut img_cones: Vec<(PastCone, Nat)> = Vec::new();
    for leaf in &leaves {
        if let Some((yc, det)) = leaf_image_cone(leaf, width).ok()? {
            if img_cones
                .iter()
                .any(|(e, ed)| *ed == Nat::ONE && cone_subsumes(e, &yc))
            {
                continue;
            }
            if det == Nat::ONE {
                img_cones.retain(|(e, _)| !cone_subsumes(&yc, e));
            }
            img_cones.push((yc, det));
        }
    }
    if img_cones.is_empty() {
        return Some(ExactRatio::from_rat(&Rat::one()));
    }

    let img_density = if img_cones.iter().all(|(_, det)| *det == Nat::ONE) {
        let raw: Vec<PastCone> = img_cones.into_iter().map(|(c, _)| c).collect();
        let (mut total, mut evals) = (Rat::zero(), 0usize);
        ie_volume(&raw, 0, 1, None, &mut evals, &mut total)?;
        total
    } else {
        for i in 0..img_cones.len() {
            for j in (i + 1)..img_cones.len() {
                if intersect_open_cones(&img_cones[i].0, &img_cones[j].0)
                    .ok()?
                    .is_some()
                {
                    return None;
                }
            }
        }
        let mut total = Rat::zero();
        for (c, det) in &img_cones {
            let scale = Rat::from_parts(SignedInt::from_nat(det), Nat::ONE);
            total = total.add(&cone_vol(c)?.div(&scale));
        }
        total
    };

    let goe = Rat::one().sub(&img_density);
    (!goe.is_neg()).then(|| ExactRatio::from_rat(&goe))
}

/// Combined Forest-of-the-Past profile for a flat L0 program and `stop_var`.
#[must_use]
pub fn past_forest_profile(ops: &[CompactOp], width: usize, stop_var: usize) -> PastForestProfile {
    let (box_goe_permille, is_conservative) = box_goe_permille(ops, width, DEFAULT_BOX_BOUND);
    let exact_goe_density = exact_goe_density(ops, width);
    let basin = compute_backward_basin(
        ops,
        width,
        stop_var,
        BACKWARD_BASIN_MAX_DEPTH,
        BACKWARD_BASIN_MAX_CONES,
    );
    PastForestProfile {
        is_conservative,
        box_goe_permille,
        exact_goe_density,
        basin_saturated: basin.saturated,
        basin_layers: basin.layers,
        basin_cones: basin.cones.len(),
    }
}
