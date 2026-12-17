//! Deep single-cell inspection (`inspect_table_cell`) for La Gran Tabla.

use std::sync::Arc;

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode, Node, Row};
use blind_core::literal::step_ops_nat;
use blind_core::Pool;
use blind_ir::past::{
    box_goe_permille, compute_backward_basin, inv_region_concrete, partition_region_static_wccs,
    InDegreeKind, PreparedL1H1D0Past, PreparedPastOps, MAX_PAST_NESTING_DEPTH, MAX_PAST_VARS,
};
use blind_ir::{lower_tree, prime_factorize_l0, prime_factorize_region, RegionIr, RegionItem};

use crate::fate::RowFateCtx;
use crate::godel::{compute_godel_delta_and_multiplier, first_primes, godel_decode_single};
use crate::morton::{morton_deinterleave, morton_reinterleave};
use crate::window::{TableCellDetail, TableCellQuery, TableCoord, TableMode};

/// Exact deep inspection of a single cell `(pid, s)`.
pub fn inspect_table_cell(query: &TableCellQuery) -> Result<TableCellDetail, String> {
    let pid = Nat::from_decimal_str(&query.pid)?;
    let s = Nat::from_decimal_str(&query.s)?;
    let limits = query.limits.to_limits();
    let nodes = decode(&pid, &limits, None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
    let width = ir.width;
    let ops_count = count_region_ops(&ir);
    let tree_repr = format_nodes_compact(&nodes);

    let (is_prime, prime_factors) = if let Some(ops) = ir.flat_ops() {
        if ops.is_empty() {
            (false, 0)
        } else {
            let fact = prime_factorize_l0(ops, width);
            (fact.is_irreducible_prime, fact.factors.len())
        }
    } else {
        let fact = prime_factorize_region(&ir);
        (fact.is_irreducible_prime, fact.factors.len())
    };

    let state_in: Vec<Nat> = match query.coord {
        TableCoord::Godel => godel_decode_single(&s, width)
            .into_iter()
            .map(Nat::from_u64)
            .collect(),
        TableCoord::Morton => morton_deinterleave(&s, width),
    };

    let mut pool = Pool::default();
    let steps = match query.mode {
        TableMode::OneStep | TableMode::Fate | TableMode::Past | TableMode::Age => 1,
        TableMode::Horizon(k) => k,
    };
    let state_out = if let (Some(ops), 1) = (ir.flat_ops(), steps) {
        let mut y = state_in.clone();
        step_ops_nat(ops, &mut y);
        y
    } else {
        // A single outer pass may have an arbitrary-precision CALL timer.
        pool.evaluate(&ir, &state_in, &Nat::from_u64(steps), None)
            .map_err(|e| e.to_string())?
            .values
    };

    let (delta_strs, multiplier_num, multiplier_den, is_identity, next_s_preview) =
        match query.coord {
            TableCoord::Godel => {
                let primes = first_primes(width);
                let (dv, mult) =
                    compute_godel_delta_and_multiplier(&state_in, &state_out, &primes, 16_384);
                let d_strs: Vec<String> = dv.deltas.iter().map(ToString::to_string).collect();
                let (m_num, m_den, preview) = if dv.is_identity {
                    ("1".to_string(), "1".to_string(), format_nat_preview(&s))
                } else if mult.exceeded_budget {
                    (
                        "<budget>".to_string(),
                        "<budget>".to_string(),
                        "s * <multiplier exceeds 16384 bits>".to_string(),
                    )
                } else {
                    let ns = mult.num.to_decimal_string();
                    let ds = mult.den.to_decimal_string();
                    let preview = if s.bit_len() + mult.num.bit_len() <= 8192 {
                        let (q, r) = s.div_rem(&mult.den);
                        if r.is_zero() {
                            format_nat_preview(&q.mul_ref(&mult.num))
                        } else {
                            format!("s * {ns}/{ds}")
                        }
                    } else {
                        format!("s * {ns}/{ds}")
                    };
                    (ns, ds, preview)
                };
                (d_strs, m_num, m_den, dv.is_identity, preview)
            }
            TableCoord::Morton => {
                let mut is_id = true;
                let mut d_strs = Vec::with_capacity(width);
                for (xi, yi) in state_in.iter().zip(state_out.iter()) {
                    if xi != yi {
                        is_id = false;
                    }
                    let d = if yi >= xi {
                        SignedInt::from_nat(&yi.sub_checked(xi).unwrap())
                    } else {
                        SignedInt::from_nat(&xi.sub_checked(yi).unwrap()).neg_ref()
                    };
                    d_strs.push(d.to_string());
                }
                let max_bits = state_out.iter().map(Nat::bit_len).max().unwrap_or(0);
                if is_id {
                    (
                        d_strs,
                        "1".to_string(),
                        "1".to_string(),
                        true,
                        format_nat_preview(&s),
                    )
                } else if max_bits.saturating_mul(width as u64) <= 16_384 {
                    let next_s = morton_reinterleave(&state_out);
                    let preview = format_nat_preview(&next_s);
                    let (m_num, m_den) = if s.is_zero() {
                        (next_s.to_decimal_string(), "0".to_string())
                    } else {
                        let g = s.gcd(&next_s);
                        let (num, _) = next_s.div_rem(&g);
                        let (den, _) = s.div_rem(&g);
                        (num.to_decimal_string(), den.to_decimal_string())
                    };
                    (d_strs, m_num, m_den, false, preview)
                } else {
                    (
                        d_strs,
                        "<budget>".to_string(),
                        "<budget>".to_string(),
                        false,
                        "<next_s exceeds 16384 bits>".to_string(),
                    )
                }
            }
        };

    let mut fate_ctx = RowFateCtx::from_region(&ir);
    let fate_out = if ir.has_calls && steps == 1 {
        fate_ctx.classify_region(&state_in, query.fate_max_steps, &mut pool, Some(&state_out))
    } else {
        fate_ctx.classify_nat(&state_in, query.fate_max_steps, &mut pool)
    };

    let past = inv_region_concrete(&ir, &state_in, 6);
    let in_degree_kind = match past.kind {
        InDegreeKind::GardenOfEden => "GardenOfEden",
        InDegreeKind::Finite => "Finite",
        InDegreeKind::InfiniteRay => "InfiniteRay",
        InDegreeKind::Unknown => "Unknown",
    }
    .to_string();
    let in_degree_count = past.exact_count;
    let predecessors_sample: Vec<Vec<String>> = past
        .predecessors
        .into_iter()
        .take(6)
        .map(|p| p.iter().map(Nat::to_decimal_string).collect())
        .collect();
    let (row_goe_permille, backward_basin_depth) = if let Some(ops) = ir.flat_ops() {
        let goe_pm =
            box_goe_permille_region(&ir, 3).unwrap_or_else(|| box_goe_permille(ops, width, 3).0);
        let basin_depth = if width > 0 && width <= MAX_PAST_VARS {
            let basin = compute_backward_basin(ops, width, 0, 4, 16);
            basin.saturated.then_some(basin.layers as u32)
        } else {
            None
        };
        (Some(goe_pm), basin_depth)
    } else {
        (box_goe_permille_region(&ir, 3), None)
    };

    Ok(TableCellDetail {
        pid: pid.to_decimal_string(),
        s: s.to_decimal_string(),
        coord: query.coord,
        tree_repr,
        width,
        ops_count,
        is_prime,
        prime_factors,
        state_in: state_in.iter().map(Nat::to_decimal_string).collect(),
        state_out: state_out.iter().map(Nat::to_decimal_string).collect(),
        delta: delta_strs,
        multiplier_num,
        multiplier_den,
        is_identity,
        fate: fate_out.kind,
        fate_detail: fate_out.detail,
        next_s_preview,
        in_degree_kind,
        in_degree_count,
        predecessors_sample,
        row_goe_permille,
        backward_basin_depth,
    })
}

/// JSON convenience wrapper around [`inspect_table_cell`] (handy for WASM/FFI bridges).
pub fn inspect_table_cell_json(query_json: &str) -> Result<String, String> {
    let query: TableCellQuery =
        serde_json::from_str(query_json).map_err(|e| format!("invalid cell query JSON: {e}"))?;
    let res = inspect_table_cell(&query)?;
    serde_json::to_string(&res).map_err(|e| format!("failed to serialize cell detail: {e}"))
}

fn count_region_ops(region: &RegionIr) -> usize {
    region
        .items
        .iter()
        .map(|it| match it {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + count_region_ops(child),
        })
        .sum()
}

fn format_row(r: &Row) -> String {
    let fmt = |xs: &[u32]| xs.iter().map(u32::to_string).collect::<Vec<_>>().join(",");
    let (s, g, t) = (fmt(&r.sources), fmt(&r.guards), fmt(&r.targets));
    if !t.is_empty() {
        format!("{s}|{g}|{t}")
    } else if !g.is_empty() {
        format!("{s}|{g}")
    } else {
        s
    }
}

fn format_nodes_compact(nodes: &[Node]) -> String {
    nodes
        .iter()
        .map(|node| match node {
            Node::Ordinary(r) => format!("({})", format_row(r)),
            Node::Call { header, body } => {
                format!("[{} {}]", format_row(header), format_nodes_compact(body))
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[inline]
fn splitmix64_box(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Exact zero-float `Nat` box-GoE density in permille (`0..=1000`) via WCC product formula
/// `1 - rho = Prod_c (1 - rho_c)` across flat, multi-WCC, and hierarchical `RegionIr`.
/// Soundness: `Unknown` is NEVER counted as Garden of Eden.
fn box_goe_permille_region(ir: &RegionIr, bound: u64) -> Option<u32> {
    const BOX_EXACT_MAX: u64 = 4_096;
    const BOX_SAMPLES: u64 = 512;

    if ir.depth > MAX_PAST_NESTING_DEPTH {
        return None;
    }
    if ir.width == 0 || ir.items.is_empty() {
        return Some(0);
    }
    let comps = partition_region_static_wccs(ir);
    if comps.is_empty() {
        return Some(0);
    }
    if comps.len() == 1 {
        if let Some(ops) = ir.flat_ops() {
            return Some(box_goe_permille(ops, ir.width, bound).0);
        }
    }

    let side = bound.saturating_add(1);
    let mut prod_num = Nat::ONE;
    let mut prod_den = Nat::ONE;

    for comp in &comps {
        let w = comp.region.width;
        if w == 0 {
            continue;
        }
        let exact_total = if w <= 4 {
            side.checked_pow(w as u32).filter(|&n| n <= BOX_EXACT_MAX)
        } else {
            None
        };

        let (goe_c, total_c) = if let Some(ops) = comp.region.flat_ops() {
            let prep = PreparedPastOps::new(ops, w);
            let mut st = vec![0u64; w];
            if let Some(total) = exact_total {
                let mut goe = 0u64;
                for idx in 0..total {
                    let mut rem = idx;
                    for slot in &mut st {
                        *slot = rem % side;
                        rem /= side;
                    }
                    if !prep.has_concrete_predecessor_u64(&st) {
                        goe += 1;
                    }
                }
                (goe, total)
            } else {
                let mut rng = 0x51A7_E9C3_B04D_2211u64 ^ ((w as u64) << 32) ^ bound;
                let mut goe = 0u64;
                for s in 0..BOX_SAMPLES {
                    match s {
                        0 => st.fill(0),
                        1 => st.fill(1.min(bound)),
                        2 => st.fill(bound),
                        _ => {
                            for slot in &mut st {
                                *slot = splitmix64_box(&mut rng) % side;
                            }
                        }
                    }
                    if !prep.has_concrete_predecessor_u64(&st) {
                        goe += 1;
                    }
                }
                (goe, BOX_SAMPLES)
            }
        } else {
            let prep = PreparedL1H1D0Past::new(Arc::clone(&comp.region));
            let mut st_u64 = vec![0u64; w];
            let mut st_nat = vec![Nat::ZERO; w];
            let mut is_goe = |vals: &[u64]| -> bool {
                if prep.is_state_guaranteed_goe_u64(vals) {
                    return true;
                }
                for (slot, &v) in st_nat.iter_mut().zip(vals.iter()) {
                    *slot = Nat::from_u64(v);
                }
                prep.inv_concrete(&st_nat, 1).kind == InDegreeKind::GardenOfEden
            };
            if let Some(total) = exact_total {
                let mut goe = 0u64;
                for idx in 0..total {
                    let mut rem = idx;
                    for slot in &mut st_u64 {
                        *slot = rem % side;
                        rem /= side;
                    }
                    if is_goe(&st_u64) {
                        goe += 1;
                    }
                }
                (goe, total)
            } else {
                let mut rng = 0x51A7_E9C3_B04D_2211u64 ^ ((w as u64) << 32) ^ bound;
                let mut goe = 0u64;
                for s in 0..BOX_SAMPLES {
                    match s {
                        0 => st_u64.fill(0),
                        1 => st_u64.fill(1.min(bound)),
                        2 => st_u64.fill(bound),
                        _ => {
                            for slot in &mut st_u64 {
                                *slot = splitmix64_box(&mut rng) % side;
                            }
                        }
                    }
                    if is_goe(&st_u64) {
                        goe += 1;
                    }
                }
                (goe, BOX_SAMPLES)
            }
        };

        prod_num = prod_num.mul_ref(&Nat::from_u64(total_c.saturating_sub(goe_c)));
        prod_den = prod_den.mul_ref(&Nat::from_u64(total_c));
    }

    if prod_den.is_zero() {
        return Some(0);
    }
    let goe_num = prod_den.sub_checked(&prod_num).unwrap_or(Nat::ZERO);
    let (pm, _) = goe_num.mul_ref(&Nat::from_u64(1_000)).div_rem(&prod_den);
    Some(pm.to_u64().unwrap_or(1_000).min(1_000) as u32)
}

fn format_nat_preview(n: &Nat) -> String {
    let s = n.to_decimal_string();
    if s.len() <= 96 {
        s
    } else {
        format!("{}...{} ({} digits)", &s[..24], &s[s.len() - 16..], s.len())
    }
}
