//! `TableMode::Age` (`mode = "age"`) 2D window renderer backed by `blind_ir::past::age`.
//!
//! Classifies every cell `(p, s)` by its exact backward age `sup { k >= 0 : exists x, P^k(x) = y }`:
//! - `code 0`: `GardenOfEden` (`mag = 0`)
//! - `code 1`: `ExactFinite` (`mag = min(255, 16 + 16 * ilog2(age))`)
//! - `code 2`: `InfiniteCycle` (`mag = 200`)
//! - `code 3`: `InfiniteRay` (`mag = 255`)
//! - `code 4`: `Unknown` (`mag = 0`)
//!
//! Zero floating-point arithmetic, `wasm32`-clean.

use std::sync::Arc;

use blind_bigint::Nat;
use blind_ir::past::{
    compute_past_age, compute_past_age_region, AgeKind, AgeResult, PreparedL1H1D0Past,
    MAX_PAST_NESTING_DEPTH,
};
use blind_ir::{CompactOp, RegionIr};

use crate::classify::FastHashMap;
use crate::godel::GodelSieveWindow;
use crate::morton::{MortonChunk, MortonWidthPlan};
use crate::suffix_dag::SuffixDag;
use crate::window::TableWindowStats;

/// Per-cell step budget for `TableMode::Age` window rendering.
pub const AGE_RENDER_MAX_STEPS: usize = 64;

/// Convert an [`AgeResult`] into the canonical `(code, magnitude)` pair for `TableMode::Age`.
#[inline]
#[must_use]
pub fn encode_age_cell(res: &AgeResult) -> (u8, u8) {
    match res.kind {
        AgeKind::GardenOfEden => (0, 0),
        AgeKind::ExactFinite => {
            let ilog2 = res
                .age
                .as_ref()
                .map_or(0u64, |a| a.bit_len().saturating_sub(1));
            let mag = 16u64.saturating_add(16u64.saturating_mul(ilog2)).min(255) as u8;
            (1, mag)
        }
        AgeKind::InfiniteCycle => (2, 200),
        AgeKind::InfiniteRay => (3, 255),
        AgeKind::Unknown => (4, 0),
    }
}

#[inline]
fn is_last_op_goe_u64(ops: &[CompactOp], y: &[u64]) -> bool {
    let Some(last) = ops.last() else {
        return false;
    };
    last.nsrc > 0
        && last.guard_slice().iter().all(|&g| y[g as usize] > 0)
        && last.src_slice().iter().all(|&s| y[s as usize] > 0)
}

#[inline]
fn is_last_op_goe_nat(ops: &[CompactOp], y: &[Nat]) -> bool {
    let Some(last) = ops.last() else {
        return false;
    };
    last.nsrc > 0
        && last.guard_slice().iter().all(|&g| !y[g as usize].is_zero())
        && last.src_slice().iter().all(|&s| !y[s as usize].is_zero())
}

#[inline]
fn is_last_op_goe_chunk(ops: &[CompactOp], chunk: &MortonChunk) -> bool {
    let Some(last) = ops.last() else {
        return false;
    };
    last.nsrc > 0
        && last
            .guard_slice()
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

type AgeSummary = (AgeKind, Option<Nat>);

fn combine_comp_age_summaries(summaries: &[AgeSummary]) -> Option<(u8, u8)> {
    let mut min_finite: Option<&Nat> = None;
    let mut any_ray = false;
    let mut any_unk = false;
    for (kind, age) in summaries {
        match kind {
            AgeKind::GardenOfEden => return Some((0, 0)),
            AgeKind::ExactFinite => {
                if let Some(a) = age.as_ref() {
                    if min_finite.is_none_or(|ba| a < ba) {
                        min_finite = Some(a);
                    }
                }
            }
            AgeKind::InfiniteCycle => {}
            AgeKind::InfiniteRay => any_ray = true,
            AgeKind::Unknown => any_unk = true,
        }
    }
    if let Some(a) = min_finite {
        if any_unk {
            // Defer ExactFinite x Unknown to exact depth-capped existential check.
            return None;
        }
        if any_ray && a.to_u64().is_none_or(|v| v > 256) {
            return None;
        }
        let ilog2 = a.bit_len().saturating_sub(1);
        let mag = 16u64.saturating_add(16u64.saturating_mul(ilog2)).min(255) as u8;
        return Some((1, mag));
    }
    if any_unk {
        Some((4, 0))
    } else if any_ray {
        Some((3, 255))
    } else {
        Some((2, 200))
    }
}

/// Render `TableMode::Age` in Gödel coordinates with per-row active-variable deduplication.
pub fn render_godel_age(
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
            let Some(region_arc) = row.region.as_ref() else {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.age_counts[4] += cols as u64;
                continue;
            };
            if region_arc.depth > MAX_PAST_NESTING_DEPTH {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.age_counts[4] += cols as u64;
                total_slots += cols as u64;
                unique_evals += 1;
                continue;
            }
            let prep = PreparedL1H1D0Past::new(Arc::clone(region_arc));
            let wccs = prep.static_wccs();
            if wccs.len() >= 2 {
                let mut wcc_memos: Vec<FastHashMap<Vec<u64>, AgeSummary>> =
                    (0..wccs.len()).map(|_| FastHashMap::default()).collect();
                let mut key_buf = Vec::new();
                let mut comp_y = Vec::new();
                let mut full_y = vec![Nat::ZERO; width];
                let mut summaries = Vec::with_capacity(wccs.len());
                for j in 0..cols {
                    let col_vals = &sieve.col_slice(j)[..width];
                    if prep.is_state_guaranteed_goe_u64(col_vals) {
                        row_codes[j] = 0;
                        row_mags[j] = 0;
                        stats.age_counts[0] += 1;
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
                        let sum = if let Some(hit) = wcc_memos[ci].get(&key_buf) {
                            hit.clone()
                        } else {
                            unique_evals += 1;
                            comp_y.clear();
                            for &v in &key_buf {
                                comp_y.push(Nat::from_u64(v));
                            }
                            let res = compute_past_age_region(
                                &comp.region,
                                &comp_y,
                                AGE_RENDER_MAX_STEPS,
                            );
                            let pair = (res.kind, res.age);
                            wcc_memos[ci].insert(key_buf.clone(), pair.clone());
                            pair
                        };
                        if sum.0 == AgeKind::GardenOfEden {
                            early_goe = true;
                            break;
                        }
                        summaries.push(sum);
                    }
                    let (c, m) = if early_goe {
                        (0, 0)
                    } else if let Some(pair) = combine_comp_age_summaries(&summaries) {
                        pair
                    } else {
                        for (slot, &v) in full_y.iter_mut().zip(col_vals.iter()) {
                            *slot = Nat::from_u64(v);
                        }
                        encode_age_cell(&prep.compute_age(&full_y, AGE_RENDER_MAX_STEPS))
                    };
                    row_codes[j] = c;
                    row_mags[j] = m;
                    stats.age_counts[c as usize] += 1;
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
                    stats.age_counts[0] += 1;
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
                        let pair = encode_age_cell(&prep.compute_age(&y_nat, AGE_RENDER_MAX_STEPS));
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
                        let pair = encode_age_cell(&prep.compute_age(&y_nat, AGE_RENDER_MAX_STEPS));
                        memo_slow.insert(key_vec.clone(), pair);
                        pair
                    }
                };
                row_codes[j] = c;
                row_mags[j] = m;
                stats.age_counts[c as usize] += 1;
            }
            continue;
        };

        if width == 0 || ops.is_empty() {
            row_codes.fill(2);
            row_mags.fill(200);
            stats.age_counts[2] += cols as u64;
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
                stats.age_counts[0] += 1;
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
                    let pair = encode_age_cell(&compute_past_age(
                        ops,
                        width,
                        &y_nat,
                        AGE_RENDER_MAX_STEPS,
                    ));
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
                    let pair = encode_age_cell(&compute_past_age(
                        ops,
                        width,
                        &y_nat,
                        AGE_RENDER_MAX_STEPS,
                    ));
                    memo_slow.insert(key_vec.clone(), pair);
                    pair
                }
            };
            row_codes[j] = c;
            row_mags[j] = m;
            stats.age_counts[c as usize] += 1;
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
        ((stats.age_counts[0] as u128 * 1000) / stats.cells as u128).min(1000) as u32
    };
}

/// Render `TableMode::Age` in Morton coordinates with hypercube GoE short-circuit.
pub fn render_morton_age(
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
                stats.age_counts[4] += cols as u64;
                continue;
            };
            if region_arc.depth > MAX_PAST_NESTING_DEPTH {
                row_codes.fill(4);
                row_mags.fill(0);
                stats.age_counts[4] += cols as u64;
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
            let mut wcc_memos: Vec<FastHashMap<Vec<Nat>, AgeSummary>> = if wccs.len() >= 2 {
                (0..wccs.len()).map(|_| FastHashMap::default()).collect()
            } else {
                Vec::new()
            };
            let mut key_vec = Vec::with_capacity(touched.len());
            let mut y_nat = vec![Nat::ZERO; width];
            let mut summaries = Vec::with_capacity(wccs.len());

            for chunk in &plan.chunks {
                let sub_codes = &mut row_codes[chunk.col_start..chunk.col_start + chunk.len];
                let sub_mags = &mut row_mags[chunk.col_start..chunk.col_start + chunk.len];

                if prep.is_chunk_guaranteed_goe(&chunk.base) {
                    sub_codes.fill(0);
                    sub_mags.fill(0);
                    stats.age_counts[0] += chunk.len as u64;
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
                            let sum = if let Some(hit) = wcc_memos[ci].get(&key_vec) {
                                hit.clone()
                            } else {
                                let res = compute_past_age_region(
                                    &comp.region,
                                    &key_vec,
                                    AGE_RENDER_MAX_STEPS,
                                );
                                let pair = (res.kind, res.age);
                                wcc_memos[ci].insert(key_vec.clone(), pair.clone());
                                pair
                            };
                            if sum.0 == AgeKind::GardenOfEden {
                                early_goe = true;
                                break;
                            }
                            summaries.push(sum);
                        }
                        if early_goe {
                            (0, 0)
                        } else if let Some(pair) = combine_comp_age_summaries(&summaries) {
                            pair
                        } else {
                            encode_age_cell(&prep.compute_age(&y_nat, AGE_RENDER_MAX_STEPS))
                        }
                    } else if let Some(fk) = try_pack_u8_key_nat(&y_nat, &touched) {
                        if let Some(&hit) = memo_fast.get(&fk) {
                            hit
                        } else {
                            let pair =
                                encode_age_cell(&prep.compute_age(&y_nat, AGE_RENDER_MAX_STEPS));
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
                            let pair =
                                encode_age_cell(&prep.compute_age(&y_nat, AGE_RENDER_MAX_STEPS));
                            memo_slow.insert(key_vec.clone(), pair);
                            pair
                        }
                    };
                    sub_codes[local] = c;
                    sub_mags[local] = m;
                    stats.age_counts[c as usize] += 1;
                }
            }
            continue;
        };

        if width == 0 || ops.is_empty() {
            row_codes.fill(2);
            row_mags.fill(200);
            stats.age_counts[2] += cols as u64;
            continue;
        }

        let plan = width_plans
            .entry(width)
            .or_insert_with(|| MortonWidthPlan::build(s0, cols, width));
        let mut y_nat = vec![Nat::ZERO; width];

        for chunk in &plan.chunks {
            let sub_codes = &mut row_codes[chunk.col_start..chunk.col_start + chunk.len];
            let sub_mags = &mut row_mags[chunk.col_start..chunk.col_start + chunk.len];

            if is_last_op_goe_chunk(ops, chunk) {
                sub_codes.fill(0);
                sub_mags.fill(0);
                stats.age_counts[0] += chunk.len as u64;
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
                    encode_age_cell(&compute_past_age(ops, width, &y_nat, AGE_RENDER_MAX_STEPS))
                };
                sub_codes[local] = c;
                sub_mags[local] = m;
                stats.age_counts[c as usize] += 1;
            }
        }
    }

    stats.noop_permille = if stats.cells == 0 {
        0
    } else {
        ((stats.age_counts[0] as u128 * 1000) / stats.cells as u128).min(1000) as u32
    };
}
