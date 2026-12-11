use super::*;

/// Exact integer Feasibility-Based Bound Tightening for `sum_i a_i * x_i + c <= rhs`.
pub(super) fn fbbt_tighten_le(
    coeffs: &[i128],
    constant: i128,
    rhs: i128,
    box_bounds: &mut [(i128, i128)],
) -> bool {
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
    if min_all > rhs {
        return false;
    }
    for (&a, bnd) in coeffs.iter().zip(box_bounds.iter_mut()) {
        if a == 0 {
            continue;
        }
        let Some(self_min) = a.checked_mul(if a > 0 { bnd.0 } else { bnd.1 }) else {
            continue;
        };
        let Some(slack) = min_all
            .checked_sub(self_min)
            .and_then(|r| rhs.checked_sub(r))
        else {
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

pub(super) fn find_override(
    overrides: &[(usize, usize, i128, i128)],
    layer: usize,
    neuron: usize,
) -> Option<(i128, i128)> {
    overrides
        .iter()
        .find(|&&(l, n, _, _)| l == layer && n == neuron)
        .map(|&(_, _, lo, hi)| (lo, hi))
}

pub(super) fn merge_override(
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
        let (lo, hi) = (
            add_lo.unwrap_or(i128::MIN / 4),
            add_hi.unwrap_or(i128::MAX / 4),
        );
        if lo > hi {
            return None;
        }
        out.push((layer, neuron, lo, hi));
    }
    Some(out)
}
