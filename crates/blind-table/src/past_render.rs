//! `TableMode::Past` (`mode = "past"`) 2D window renderer backed by `blind_ir::past`.
//!
//! Classifies every cell `(p, s)` by its exact 1-step in-degree `|P^{-1}(state)|`:
//! - `code 0`: `GardenOfEden` (`mag = 0`)
//! - `code 1`: `Finite` with `exact_count == Some(1)` (`mag = 64`)
//! - `code 2`: `Finite` with `count >= 2` (or truncated `> budget`) (`mag = min(255, 80 + 16 * ilog2(count))`)
//! - `code 3`: `InfiniteRay` (`mag = 255`)
//! - `code 4`: `Unknown` (`mag = 0`, e.g. nesting `depth >= 2` or budget-exceeded `CALL`)

use std::sync::Arc;

use blind_bigint::Nat;
use blind_ir::past::{
    inv_prog_concrete, inv_region_concrete, InDegreeKind, PastCellInfo, PreparedL1H1D0Past,
    MAX_PAST_NESTING_DEPTH,
};
use blind_ir::{CompactOp, RegionIr};

use crate::classify::FastHashMap;
use crate::godel::GodelSieveWindow;
use crate::morton::{MortonChunk, MortonWidthPlan};
use crate::suffix_dag::SuffixDag;
use crate::window::TableWindowStats;

/// Convert a [`PastCellInfo`] into the canonical `(code, magnitude)` pair for `TableMode::Past`.
#[inline]
#[must_use]
pub fn encode_past_cell(info: &PastCellInfo) -> (u8, u8) {
    match info.kind {
        InDegreeKind::GardenOfEden => (0, 0),
        InDegreeKind::Finite => match info.exact_count {
            Some(0) => (0, 0),
            Some(1) => (1, 64),
            Some(c) => {
                let ilog2 = 63 - c.leading_zeros();
                let mag = 80u32.saturating_add(16u32.saturating_mul(ilog2)).min(255) as u8;
                (2, mag)
            }
            None if info.predecessors.len() >= 2 => (2, 255),
            // A finiteness proof with only one witness cannot distinguish
            // a unique input from multiple inputs after budget exhaustion.
            None => (4, 0),
        },
        InDegreeKind::InfiniteRay => (3, 255),
        InDegreeKind::Unknown => (4, 0),
    }
}

/// Fast O(1) Garden-of-Eden pre-check from the final instruction in `ops`:
/// if the final op has `nsrc > 0` and all its sources and guards are nonzero in `y`,
/// then `y` cannot be produced by that op (every firing wipes at least one source to 0).
#[inline]
fn is_last_op_goe_u64(ops: &[CompactOp], y: &[u64]) -> bool {
    let Some(last) = ops.last() else {
        return false;
    };
    if last.nsrc == 0 {
        return false;
    }
    last.guard_slice().iter().all(|&g| y[g as usize] > 0)
        && last.src_slice().iter().all(|&s| y[s as usize] > 0)
}

#[inline]
fn is_last_op_goe_nat(ops: &[CompactOp], y: &[Nat]) -> bool {
    let Some(last) = ops.last() else {
        return false;
    };
    if last.nsrc == 0 {
        return false;
    }
    last.guard_slice().iter().all(|&g| !y[g as usize].is_zero())
        && last.src_slice().iter().all(|&s| !y[s as usize].is_zero())
}

#[inline]
fn is_last_op_goe_chunk(ops: &[CompactOp], chunk: &MortonChunk) -> bool {
    let Some(last) = ops.last() else {
        return false;
    };
    if last.nsrc == 0 {
        return false;
    }
    last.guard_slice()
        .iter()
        .all(|&g| !chunk.base[g as usize].is_zero())
        && last
            .src_slice()
            .iter()
            .all(|&s| !chunk.base[s as usize].is_zero())
}

fn collect_touched_vars(ops: &[CompactOp], width: usize) -> Vec<u32> {
    let mut seen = vec![false; width];
    for op in ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            if (v as usize) < width {
                seen[v as usize] = true;
            }
        }
    }
    seen.iter()
        .enumerate()
        .filter_map(|(i, &used)| used.then_some(i as u32))
        .collect()
}

fn collect_touched_vars_region(region: &RegionIr, width: usize) -> Vec<u32> {
    let mut seen = vec![false; width];
    for v in region.ports.reads().chain(region.ports.writes()) {
        if (v as usize) < width {
            seen[v as usize] = true;
        }
    }
    seen.iter()
        .enumerate()
        .filter_map(|(i, &used)| used.then_some(i as u32))
        .collect()
}

#[inline]
fn try_pack_u8_key_nat(vals: &[Nat], vars: &[u32]) -> Option<u64> {
    if vars.len() > 8 {
        return None;
    }
    let mut key = 0u64;
    for (idx, &v) in vars.iter().enumerate() {
        let val = vals[v as usize].to_u64()?;
        if val > 255 {
            return None;
        }
        key |= val << (idx * 8);
    }
    Some(key)
}

#[inline]
fn try_pack_u8_key(vals: &[u64], vars: &[u32]) -> Option<u64> {
    if vars.len() > 8 {
        return None;
    }
    let mut key = 0u64;
    for (idx, &v) in vars.iter().enumerate() {
        let val = vals[v as usize];
        if val > 255 {
            return None;
        }
        key |= val << (idx * 8);
    }
    Some(key)
}

#[derive(Clone, Copy)]
struct CompPastSummary {
    kind: InDegreeKind,
    exact_count: Option<u64>,
    witness_cap2: u8,
}

impl CompPastSummary {
    fn from_info(info: &PastCellInfo) -> Self {
        Self {
            kind: info.kind,
            exact_count: info.exact_count,
            witness_cap2: info.predecessors.len().min(2) as u8,
        }
    }
}

fn combine_comp_past_summaries(summaries: &[CompPastSummary]) -> (u8, u8) {
    let mut any_inf = false;
    let mut any_unk = false;
    let mut all_have_witness = true;
    let mut prod_count: Option<u64> = Some(1);
    let mut prod_wit: u8 = 1;

    for s in summaries {
        match s.kind {
            InDegreeKind::GardenOfEden => return (0, 0),
            InDegreeKind::InfiniteRay => any_inf = true,
            InDegreeKind::Unknown => any_unk = true,
            InDegreeKind::Finite => {}
        }
        if s.witness_cap2 == 0 {
            all_have_witness = false;
        }
        prod_wit = prod_wit.saturating_mul(s.witness_cap2).min(2);
        prod_count = prod_count
            .zip(s.exact_count)
            .and_then(|(a, b)| a.checked_mul(b));
    }
    if any_inf && all_have_witness {
        return (3, 255);
    }
    if any_unk {
        return (4, 0);
    }
    match prod_count {
        Some(0) => (0, 0),
        Some(1) => (1, 64),
        Some(c) => {
            let ilog2 = 63 - c.leading_zeros();
            let mag = 80u32.saturating_add(16u32.saturating_mul(ilog2)).min(255) as u8;
            (2, mag)
        }
        None if prod_wit >= 2 => (2, 255),
        None => (4, 0),
    }
}

/// Render `TableMode::Past` in Gödel coordinates with per-row active-variable deduplication.
pub fn render_godel_past(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) {
    let sieve = GodelSieveWindow::build(s0, cols, dag.max_width);
    let mut total_slots = 0u64;
    let mut unique_evals = 0u64;

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        let width = row.width;

        let Some(ops) = row.ops.as_deref() else {
            // Hierarchical CALL region: `PreparedL1H1D0Past` row cache + per-WCC memoization.
            let Some(region_arc) = row.region.as_ref() else {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.past_counts[4] += cols as u64;
                continue;
            };
            if region_arc.depth > MAX_PAST_NESTING_DEPTH {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.past_counts[4] += cols as u64;
                total_slots += cols as u64;
                unique_evals += 1;
                continue;
            }
            let prep = PreparedL1H1D0Past::new(Arc::clone(region_arc));
            let wccs = prep.static_wccs();
            if wccs.len() >= 2 {
                let mut wcc_memos: Vec<FastHashMap<Vec<u64>, CompPastSummary>> =
                    (0..wccs.len()).map(|_| FastHashMap::default()).collect();
                let mut key_buf = Vec::new();
                let mut comp_y = Vec::new();
                let mut summaries = Vec::with_capacity(wccs.len());
                for j in 0..cols {
                    let col_vals = &sieve.col_slice(j)[..width];
                    if prep.is_state_guaranteed_goe_u64(col_vals) {
                        row_codes[j] = 0;
                        row_mags[j] = 0;
                        stats.past_counts[0] += 1;
                        continue;
                    }
                    total_slots += 1;
                    summaries.clear();
                    let mut early_goe = false;
                    for (ci, comp) in wccs.iter().enumerate() {
                        key_buf.clear();
                        for &ov in &comp.orig_vars {
                            key_buf.push(col_vals[ov as usize]);
                        }
                        let sum = if let Some(&hit) = wcc_memos[ci].get(&key_buf) {
                            hit
                        } else {
                            unique_evals += 1;
                            comp_y.clear();
                            for &v in &key_buf {
                                comp_y.push(Nat::from_u64(v));
                            }
                            let info = inv_region_concrete(&comp.region, &comp_y, 2);
                            let s = CompPastSummary::from_info(&info);
                            wcc_memos[ci].insert(key_buf.clone(), s);
                            s
                        };
                        if sum.kind == InDegreeKind::GardenOfEden {
                            early_goe = true;
                            break;
                        }
                        summaries.push(sum);
                    }
                    let (c, m) = if early_goe {
                        (0, 0)
                    } else {
                        combine_comp_past_summaries(&summaries)
                    };
                    row_codes[j] = c;
                    row_mags[j] = m;
                    stats.past_counts[c as usize] += 1;
                }
                continue;
            }
            let touched = collect_touched_vars_region(region_arc, width);
            let mut memo_fast: FastHashMap<u64, (u8, u8)> = FastHashMap::default();
            let mut memo_slow: FastHashMap<Vec<u64>, (u8, u8)> = FastHashMap::default();
            let mut key_vec = Vec::with_capacity(touched.len());
            let mut y_nat = vec![Nat::ZERO; width];

            for j in 0..cols {
                let col_vals = &sieve.col_slice(j)[..width];
                if prep.is_state_guaranteed_goe_u64(col_vals) {
                    row_codes[j] = 0;
                    row_mags[j] = 0;
                    stats.past_counts[0] += 1;
                    continue;
                }
                total_slots += 1;
                let (c, m) = if let Some(fk) = try_pack_u8_key(col_vals, &touched) {
                    if let Some(&hit) = memo_fast.get(&fk) {
                        hit
                    } else {
                        unique_evals += 1;
                        for &v in &touched {
                            y_nat[v as usize] = Nat::from_u64(col_vals[v as usize]);
                        }
                        let pair = encode_past_cell(&prep.inv_concrete(&y_nat, 2));
                        memo_fast.insert(fk, pair);
                        pair
                    }
                } else {
                    key_vec.clear();
                    for &v in &touched {
                        key_vec.push(col_vals[v as usize]);
                    }
                    if let Some(&hit) = memo_slow.get(&key_vec) {
                        hit
                    } else {
                        unique_evals += 1;
                        for &v in &touched {
                            y_nat[v as usize] = Nat::from_u64(col_vals[v as usize]);
                        }
                        let pair = encode_past_cell(&prep.inv_concrete(&y_nat, 2));
                        memo_slow.insert(key_vec.clone(), pair);
                        pair
                    }
                };
                row_codes[j] = c;
                row_mags[j] = m;
                stats.past_counts[c as usize] += 1;
            }
            continue;
        };

        if width == 0 || ops.is_empty() {
            row_codes.fill(1);
            row_mags.fill(64);
            stats.past_counts[1] += cols as u64;
            total_slots += cols as u64;
            unique_evals += 1;
            continue;
        }

        let touched = collect_touched_vars(ops, width);
        let mut memo_fast: FastHashMap<u64, (u8, u8)> = FastHashMap::default();
        let mut memo_slow: FastHashMap<Vec<u64>, (u8, u8)> = FastHashMap::default();
        let mut key_vec = Vec::with_capacity(touched.len());
        let mut y_nat = vec![Nat::ZERO; width];

        for j in 0..cols {
            let col_vals = &sieve.col_slice(j)[..width];
            if is_last_op_goe_u64(ops, col_vals) {
                row_codes[j] = 0;
                row_mags[j] = 0;
                stats.past_counts[0] += 1;
                continue;
            }
            total_slots += 1;
            let (c, m) = if let Some(fk) = try_pack_u8_key(col_vals, &touched) {
                if let Some(&hit) = memo_fast.get(&fk) {
                    hit
                } else {
                    unique_evals += 1;
                    for &v in &touched {
                        y_nat[v as usize] = Nat::from_u64(col_vals[v as usize]);
                    }
                    let info = inv_prog_concrete(ops, width, &y_nat, 2);
                    let pair = encode_past_cell(&info);
                    memo_fast.insert(fk, pair);
                    pair
                }
            } else {
                key_vec.clear();
                for &v in &touched {
                    key_vec.push(col_vals[v as usize]);
                }
                if let Some(&hit) = memo_slow.get(&key_vec) {
                    hit
                } else {
                    unique_evals += 1;
                    for &v in &touched {
                        y_nat[v as usize] = Nat::from_u64(col_vals[v as usize]);
                    }
                    let info = inv_prog_concrete(ops, width, &y_nat, 2);
                    let pair = encode_past_cell(&info);
                    memo_slow.insert(key_vec.clone(), pair);
                    pair
                }
            };
            row_codes[j] = c;
            row_mags[j] = m;
            stats.past_counts[c as usize] += 1;
        }
    }

    stats.horizontal_collapse_x100 = if unique_evals > 0 && total_slots > 0 {
        ((total_slots as u128 * 100) / unique_evals as u128).min(u32::MAX as u128) as u32
    } else if !sieve.unique_cols.is_empty() && cols > 0 {
        ((cols as u128 * 100) / sieve.unique_cols.len() as u128).min(u32::MAX as u128) as u32
    } else {
        100
    };
    stats.noop_permille = if stats.cells == 0 {
        0
    } else {
        ((stats.past_counts[0] as u128 * 1000) / stats.cells as u128).min(1000) as u32
    };
}

/// Render `TableMode::Past` in Morton coordinates with hypercube GoE short-circuit.
pub fn render_morton_past(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) {
    let mut width_plans: FastHashMap<usize, MortonWidthPlan> = FastHashMap::default();

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        let width = row.width;

        let Some(ops) = row.ops.as_deref() else {
            let Some(region_arc) = row.region.as_ref() else {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.past_counts[4] += cols as u64;
                continue;
            };
            if region_arc.depth > MAX_PAST_NESTING_DEPTH {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.past_counts[4] += cols as u64;
                continue;
            }
            let prep = PreparedL1H1D0Past::new(Arc::clone(region_arc));
            let plan = width_plans
                .entry(width)
                .or_insert_with(|| MortonWidthPlan::build(s0, cols, width));
            let wccs = prep.static_wccs();
            let touched = collect_touched_vars_region(region_arc, width);
            let mut memo_fast: FastHashMap<u64, (u8, u8)> = FastHashMap::default();
            let mut memo_slow: FastHashMap<Vec<Nat>, (u8, u8)> = FastHashMap::default();
            let mut wcc_memos: Vec<FastHashMap<Vec<Nat>, CompPastSummary>> = if wccs.len() >= 2 {
                (0..wccs.len()).map(|_| FastHashMap::default()).collect()
            } else {
                Vec::new()
            };
            let mut key_vec = Vec::with_capacity(touched.len());
            let mut y_nat = vec![Nat::ZERO; width];
            let mut summaries = Vec::with_capacity(wccs.len());

            for chunk in &plan.chunks {
                let c_start = chunk.col_start;
                let c_end = c_start + chunk.len;
                let sub_codes = &mut row_codes[c_start..c_end];
                let sub_mags = &mut row_mags[c_start..c_end];

                // O(1) Morton hypercube GoE short-circuit via `RegionImageConstraints`.
                if prep.is_chunk_guaranteed_goe(&chunk.base) {
                    sub_codes.fill(0);
                    sub_mags.fill(0);
                    stats.past_counts[0] += chunk.len as u64;
                    continue;
                }

                for local in 0..chunk.len {
                    let dx = &chunk.dx[local * width..(local + 1) * width];
                    for &v in &touched {
                        let vi = v as usize;
                        y_nat[vi] = chunk.base[vi].add_u64(dx[vi]);
                    }
                    let (c, m) = if prep.is_state_guaranteed_goe_nat(&y_nat) {
                        (0, 0)
                    } else if wccs.len() >= 2 {
                        summaries.clear();
                        let mut early_goe = false;
                        for (ci, comp) in wccs.iter().enumerate() {
                            key_vec.clear();
                            for &ov in &comp.orig_vars {
                                key_vec.push(y_nat[ov as usize].clone());
                            }
                            let sum = if let Some(&hit) = wcc_memos[ci].get(&key_vec) {
                                hit
                            } else {
                                let info = inv_region_concrete(&comp.region, &key_vec, 2);
                                let s = CompPastSummary::from_info(&info);
                                wcc_memos[ci].insert(key_vec.clone(), s);
                                s
                            };
                            if sum.kind == InDegreeKind::GardenOfEden {
                                early_goe = true;
                                break;
                            }
                            summaries.push(sum);
                        }
                        if early_goe {
                            (0, 0)
                        } else {
                            combine_comp_past_summaries(&summaries)
                        }
                    } else if let Some(fk) = try_pack_u8_key_nat(&y_nat, &touched) {
                        if let Some(&hit) = memo_fast.get(&fk) {
                            hit
                        } else {
                            let pair = encode_past_cell(&prep.inv_concrete(&y_nat, 2));
                            memo_fast.insert(fk, pair);
                            pair
                        }
                    } else {
                        key_vec.clear();
                        for &v in &touched {
                            key_vec.push(y_nat[v as usize].clone());
                        }
                        if let Some(&hit) = memo_slow.get(&key_vec) {
                            hit
                        } else {
                            let pair = encode_past_cell(&prep.inv_concrete(&y_nat, 2));
                            memo_slow.insert(key_vec.clone(), pair);
                            pair
                        }
                    };
                    sub_codes[local] = c;
                    sub_mags[local] = m;
                    stats.past_counts[c as usize] += 1;
                }
            }
            continue;
        };

        if width == 0 || ops.is_empty() {
            row_codes.fill(1);
            row_mags.fill(64);
            stats.past_counts[1] += cols as u64;
            continue;
        }

        let plan = width_plans
            .entry(width)
            .or_insert_with(|| MortonWidthPlan::build(s0, cols, width));

        let mut y_nat = vec![Nat::ZERO; width];
        for chunk in &plan.chunks {
            let c_start = chunk.col_start;
            let c_end = c_start + chunk.len;
            let sub_codes = &mut row_codes[c_start..c_end];
            let sub_mags = &mut row_mags[c_start..c_end];

            if is_last_op_goe_chunk(ops, chunk) {
                sub_codes.fill(0);
                sub_mags.fill(0);
                stats.past_counts[0] += chunk.len as u64;
                continue;
            }

            for local in 0..chunk.len {
                let dx = &chunk.dx[local * width..(local + 1) * width];
                for v in 0..width {
                    y_nat[v] = chunk.base[v].add_u64(dx[v]);
                }
                let (c, m) = if is_last_op_goe_nat(ops, &y_nat) {
                    (0, 0)
                } else {
                    let info = inv_prog_concrete(ops, width, &y_nat, 2);
                    encode_past_cell(&info)
                };
                sub_codes[local] = c;
                sub_mags[local] = m;
                stats.past_counts[c as usize] += 1;
            }
        }
    }

    stats.noop_permille = if stats.cells == 0 {
        0
    } else {
        ((stats.past_counts[0] as u128 * 1000) / stats.cells as u128).min(1000) as u32
    };
}
