//! Public 2D window renderer and single-cell inspector for "La Gran Tabla".

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::literal::{try_step_ops_u128, try_step_ops_u64};
use blind_core::Pool;
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

use crate::age_render::{render_godel_age, render_morton_age};
use crate::classify::{
    classify_transition_nat, classify_transition_u128, classify_transition_u64, CellCode,
    FastHashMap,
};
use crate::fate::{eval_godel_row_fate, FateKind, RowFateCtx};
use crate::fate_morton::eval_morton_row_fate;
use crate::godel::{GodelSieveWindow, OpNoOpFilter};
use crate::morton::{eval_morton_row_onestep, MortonWidthPlan};
use crate::past_render::{render_godel_past, render_morton_past};
use crate::suffix_dag::{eval_godel_suffix_dag_onestep, DecodedRow, SuffixDag};

/// Horizontal coordinate encoding `s <-> (x_0, ..., x_{W-1})`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TableCoord {
    Godel,
    Morton,
}

/// Evaluation mode for each cell `(p, s)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TableMode {
    OneStep,
    Horizon(u64),
    Fate,
    Past,
    Age,
}

/// Program sublanguage space for `pid-tree-v1` decoding.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TableLimitsKind {
    #[default]
    L0,
    D0,
    L1H1D0,
    Canonical,
}

impl TableLimitsKind {
    #[inline]
    #[must_use]
    pub const fn to_limits(self) -> Limits {
        match self {
            Self::L0 => Limits::l0(),
            Self::D0 => Limits::d0(),
            Self::L1H1D0 => Limits::l1h1_d0(),
            Self::Canonical => Limits {
                max_depth: None,
                max_deltas: None,
                max_variables: None,
                max_children: None,
            },
        }
    }
}

/// Query describing a 2D window `[p0, p0 + rows) x [s0, s0 + cols)` of La Gran Tabla.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableWindowQuery {
    pub p0: String,
    pub rows: usize,
    pub s0: String,
    pub cols: usize,
    pub coord: TableCoord,
    pub mode: TableMode,
    pub limits: TableLimitsKind,
    #[serde(default)]
    pub prime_only: bool,
    #[serde(default)]
    pub fate_max_steps: Option<u32>,
}

/// Pure-integer performance & algebraic compression metrics (zero floating point).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableWindowStats {
    pub elapsed_us: u64,
    pub cells: u64,
    pub cells_per_sec: u64,
    /// Horizontal state collapse ratio * 100 (e.g. 250 == 2.50x deduplication).
    pub horizontal_collapse_x100: u32,
    /// Vertical Suffix-DAG sharing ratio * 100 (e.g. 300 == 3.00x suffix sharing).
    pub suffix_sharing_x100: u32,
    /// Rows collapsed to exact 1- or 2-branch affine maps in Morton mode.
    pub morton_affine_rows: u64,
    /// Fraction of cells that were exact no-ops / identity, in permille (`0..=1000`).
    pub noop_permille: u32,
    /// Number of rendered rows that are irreducible primes under `prime_factorize_l0`.
    pub primes_rendered: u64,
    /// Per-fate counts `[Fixed, Periodic, Halts, ProvedNever, Diverges, Open]`.
    pub fate_counts: [u64; 6],
    /// Per-past counts `[GardenOfEden, InDeg1, FiniteFunnel, InfiniteRay, Unknown]`.
    #[serde(default)]
    pub past_counts: [u64; 5],
    /// Per-age counts `[GardenOfEden, ExactFinite, InfiniteCycle, InfiniteRay, Unknown]`.
    #[serde(default)]
    pub age_counts: [u64; 5],
}

/// Rendered 2D window result ready for visualization or serialization.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableWindowResult {
    pub rows: usize,
    pub cols: usize,
    pub coord: TableCoord,
    pub mode: TableMode,
    pub limits: TableLimitsKind,
    pub pids: Vec<String>,
    pub codes: Vec<u8>,
    pub magnitudes: Vec<u8>,
    pub stats: TableWindowStats,
}

/// Query for exact deep inspection of a single cell `(pid, s)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableCellQuery {
    pub pid: String,
    pub s: String,
    pub coord: TableCoord,
    pub mode: TableMode,
    pub limits: TableLimitsKind,
    #[serde(default)]
    pub fate_max_steps: Option<u32>,
}

/// Detailed exact mathematical report for a single `(pid, s)` cell.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableCellDetail {
    pub pid: String,
    pub s: String,
    pub coord: TableCoord,
    pub tree_repr: String,
    pub width: usize,
    pub ops_count: usize,
    pub is_prime: bool,
    pub prime_factors: usize,
    pub state_in: Vec<String>,
    pub state_out: Vec<String>,
    pub delta: Vec<String>,
    pub multiplier_num: String,
    pub multiplier_den: String,
    pub is_identity: bool,
    pub fate: FateKind,
    pub fate_detail: String,
    pub next_s_preview: String,
    #[serde(default)]
    pub in_degree_kind: String,
    #[serde(default)]
    pub in_degree_count: Option<u64>,
    #[serde(default)]
    pub predecessors_sample: Vec<Vec<String>>,
    #[serde(default)]
    pub row_goe_permille: Option<u32>,
    #[serde(default)]
    pub backward_basin_depth: Option<u32>,
}

/// Render a 2D window `[p0, p0 + rows) x [s0, s0 + cols)` of La Gran Tabla.
pub fn render_table_window(query: &TableWindowQuery) -> Result<TableWindowResult, String> {
    #[cfg(not(target_arch = "wasm32"))]
    let t0 = std::time::Instant::now();

    let p0 = Nat::from_decimal_str(&query.p0)?;
    let s0 = Nat::from_decimal_str(&query.s0)?;
    let limits = query.limits.to_limits();

    let dag = SuffixDag::build(&p0, query.rows, limits, query.prime_only)?;
    let rendered_rows = dag.rows.len();
    let cols = query.cols;
    let total_cells = (rendered_rows as u64).saturating_mul(cols as u64);

    let pids: Vec<String> = dag.rows.iter().map(|r| r.pid_str.clone()).collect();
    let mut codes = vec![0u8; rendered_rows.saturating_mul(cols)];
    let mut magnitudes = vec![0u8; rendered_rows.saturating_mul(cols)];

    let mut stats = TableWindowStats {
        cells: total_cells,
        suffix_sharing_x100: dag.suffix_sharing_x100,
        primes_rendered: dag.primes_rendered,
        horizontal_collapse_x100: 100,
        ..TableWindowStats::default()
    };

    if rendered_rows > 0 && cols > 0 {
        match (query.coord, query.mode) {
            (TableCoord::Godel, TableMode::OneStep) => {
                render_godel_onestep(&dag, &s0, cols, &mut codes, &mut magnitudes, &mut stats)?;
            }
            (TableCoord::Godel, TableMode::Horizon(steps)) => {
                render_godel_horizon(
                    &dag,
                    &s0,
                    cols,
                    steps,
                    &mut codes,
                    &mut magnitudes,
                    &mut stats,
                )?;
            }
            (TableCoord::Godel, TableMode::Fate) => {
                render_godel_fate(
                    &dag,
                    &s0,
                    cols,
                    query.fate_max_steps,
                    &mut codes,
                    &mut magnitudes,
                    &mut stats,
                );
            }
            (TableCoord::Godel, TableMode::Past) => {
                render_godel_past(&dag, &s0, cols, &mut codes, &mut magnitudes, &mut stats);
            }
            (TableCoord::Godel, TableMode::Age) => {
                render_godel_age(&dag, &s0, cols, &mut codes, &mut magnitudes, &mut stats);
            }
            (TableCoord::Morton, TableMode::OneStep) => {
                render_morton_onestep(&dag, &s0, cols, &mut codes, &mut magnitudes, &mut stats)?;
            }
            (TableCoord::Morton, TableMode::Horizon(steps)) => {
                render_morton_horizon(
                    &dag,
                    &s0,
                    cols,
                    steps,
                    &mut codes,
                    &mut magnitudes,
                    &mut stats,
                )?;
            }
            (TableCoord::Morton, TableMode::Fate) => {
                render_morton_fate(
                    &dag,
                    &s0,
                    cols,
                    query.fate_max_steps,
                    &mut codes,
                    &mut magnitudes,
                    &mut stats,
                );
            }
            (TableCoord::Morton, TableMode::Past) => {
                render_morton_past(&dag, &s0, cols, &mut codes, &mut magnitudes, &mut stats);
            }
            (TableCoord::Morton, TableMode::Age) => {
                render_morton_age(&dag, &s0, cols, &mut codes, &mut magnitudes, &mut stats);
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_us = t0.elapsed().as_micros().min(u64::MAX as u128) as u64;
    #[cfg(target_arch = "wasm32")]
    let elapsed_us = 0u64;

    stats.elapsed_us = elapsed_us;
    stats.cells_per_sec = if elapsed_us > 0 {
        ((total_cells as u128 * 1_000_000) / elapsed_us as u128).min(u64::MAX as u128) as u64
    } else {
        0
    };

    Ok(TableWindowResult {
        rows: rendered_rows,
        cols,
        coord: query.coord,
        mode: query.mode,
        limits: query.limits,
        pids,
        codes,
        magnitudes,
        stats,
    })
}

fn render_godel_onestep(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) -> Result<(), String> {
    let sieve = GodelSieveWindow::build(s0, cols, dag.max_width);
    let dag_stats = eval_godel_suffix_dag_onestep(dag, &sieve, codes, mags);

    let mut total_eval_slots = dag_stats.total_eval_slots;
    let mut unique_evals = dag_stats.unique_evals;
    let mut noop_cells = dag_stats.noop_cells;

    if !dag.hierarchical_rows.is_empty() {
        let mut pool = Pool::default();
        for &row_idx in &dag.hierarchical_rows {
            let row = &dag.rows[row_idx];
            let Some(region) = &row.region else {
                continue;
            };
            let (slots, uniq, noops) = eval_godel_region_row(
                region,
                &sieve,
                1,
                &mut pool,
                &mut codes[row_idx * cols..(row_idx + 1) * cols],
                &mut mags[row_idx * cols..(row_idx + 1) * cols],
            )?;
            total_eval_slots += slots;
            unique_evals += uniq;
            noop_cells += noops;
        }
    }

    stats.horizontal_collapse_x100 = compute_collapse_x100(
        total_eval_slots,
        unique_evals,
        cols as u64,
        sieve.unique_cols.len() as u64,
    );
    stats.noop_permille = compute_permille(noop_cells, stats.cells);
    Ok(())
}

fn render_godel_horizon(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    steps: u64,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) -> Result<(), String> {
    if steps == 0 {
        codes.fill(CellCode::Identity.as_u8());
        mags.fill(0);
        stats.noop_permille = 1000;
        return Ok(());
    }
    if steps == 1 {
        return render_godel_onestep(dag, s0, cols, codes, mags, stats);
    }

    let sieve = GodelSieveWindow::build(s0, cols, dag.max_width);
    let mut pool = Pool::default();
    let mut total_slots = 0u64;
    let mut unique_evals = 0u64;
    let mut noop_cells = 0u64;

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        if let Some(ops) = &row.ops {
            let (sl, uq, np) = eval_godel_flat_horizon(
                ops, row.width, &sieve, steps, &mut pool, row_codes, row_mags,
            )?;
            total_slots += sl;
            unique_evals += uq;
            noop_cells += np;
        } else if let Some(region) = &row.region {
            let (sl, uq, np) =
                eval_godel_region_row(region, &sieve, steps, &mut pool, row_codes, row_mags)?;
            total_slots += sl;
            unique_evals += uq;
            noop_cells += np;
        }
    }

    stats.horizontal_collapse_x100 = compute_collapse_x100(
        total_slots,
        unique_evals,
        cols as u64,
        sieve.unique_cols.len() as u64,
    );
    stats.noop_permille = compute_permille(noop_cells, stats.cells);
    Ok(())
}

fn render_godel_fate(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    max_steps: Option<u32>,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) {
    let sieve = GodelSieveWindow::build(s0, cols, dag.max_width);
    let mut pool = Pool::default();
    let mut total_slots = 0u64;
    let mut unique_evals = 0u64;
    let mut noop_cells = 0u64;

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        let mut ctx = make_fate_ctx(row);
        let (sl, uq) = eval_godel_row_fate(
            &mut ctx,
            &sieve,
            max_steps,
            &mut pool,
            row_codes,
            row_mags,
            &mut stats.fate_counts,
        );
        total_slots += sl;
        unique_evals += uq;
        noop_cells += row_codes
            .iter()
            .zip(row_mags.iter())
            .filter(|&(&code, &mag)| code == FateKind::Fixed.code() && mag == 0)
            .count() as u64;
    }

    stats.horizontal_collapse_x100 = compute_collapse_x100(
        total_slots,
        unique_evals,
        cols as u64,
        sieve.unique_cols.len() as u64,
    );
    stats.noop_permille = compute_permille(noop_cells, stats.cells);
}

fn render_morton_onestep(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) -> Result<(), String> {
    let mut width_plans: FastHashMap<usize, MortonWidthPlan> = FastHashMap::default();
    let mut pool: Option<Pool> = None;
    let mut affine_rows = 0u64;
    let mut noop_cells = 0u64;

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        let plan = width_plans
            .entry(row.width)
            .or_insert_with(|| MortonWidthPlan::build(s0, cols, row.width));

        if let Some(ops) = &row.ops {
            let (used_affine, noops) = eval_morton_row_onestep(ops, plan, row_codes, row_mags);
            if used_affine {
                affine_rows += 1;
            }
            noop_cells += noops;
        } else if let Some(region) = &row.region {
            let p = pool.get_or_insert_with(Pool::default);
            noop_cells += eval_morton_region_row(region, plan, 1, p, row_codes, row_mags)?;
        }
    }

    stats.morton_affine_rows = affine_rows;
    stats.noop_permille = compute_permille(noop_cells, stats.cells);
    Ok(())
}

fn render_morton_horizon(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    steps: u64,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) -> Result<(), String> {
    if steps == 0 {
        codes.fill(CellCode::Identity.as_u8());
        mags.fill(0);
        stats.noop_permille = 1000;
        return Ok(());
    }
    if steps == 1 {
        return render_morton_onestep(dag, s0, cols, codes, mags, stats);
    }

    let mut width_plans: FastHashMap<usize, MortonWidthPlan> = FastHashMap::default();
    let mut pool = Pool::default();
    let mut noop_cells = 0u64;

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        let plan = width_plans
            .entry(row.width)
            .or_insert_with(|| MortonWidthPlan::build(s0, cols, row.width));

        if let Some(ops) = &row.ops {
            noop_cells +=
                eval_morton_flat_horizon(ops, plan, steps, &mut pool, row_codes, row_mags)?;
        } else if let Some(region) = &row.region {
            noop_cells +=
                eval_morton_region_row(region, plan, steps, &mut pool, row_codes, row_mags)?;
        }
    }

    stats.noop_permille = compute_permille(noop_cells, stats.cells);
    Ok(())
}

fn render_morton_fate(
    dag: &SuffixDag,
    s0: &Nat,
    cols: usize,
    max_steps: Option<u32>,
    codes: &mut [u8],
    mags: &mut [u8],
    stats: &mut TableWindowStats,
) {
    let mut width_plans: FastHashMap<usize, MortonWidthPlan> = FastHashMap::default();
    let mut pool = Pool::default();
    let mut noop_cells = 0u64;

    for (row_idx, row) in dag.rows.iter().enumerate() {
        let row_codes = &mut codes[row_idx * cols..(row_idx + 1) * cols];
        let row_mags = &mut mags[row_idx * cols..(row_idx + 1) * cols];
        let width = row.width;
        if width == 0 {
            row_codes.fill(FateKind::Fixed.code());
            row_mags.fill(0);
            stats.fate_counts[0] += cols as u64;
            noop_cells += cols as u64;
            continue;
        }
        let plan = width_plans
            .entry(width)
            .or_insert_with(|| MortonWidthPlan::build(s0, cols, width));
        let mut ctx = make_fate_ctx(row);
        eval_morton_row_fate(
            &mut ctx,
            plan,
            max_steps,
            &mut pool,
            row_codes,
            row_mags,
            &mut stats.fate_counts,
        );
        noop_cells += row_codes
            .iter()
            .zip(row_mags.iter())
            .filter(|&(&code, &mag)| code == FateKind::Fixed.code() && mag == 0)
            .count() as u64;
    }

    stats.noop_permille = compute_permille(noop_cells, stats.cells);
}

fn eval_godel_flat_horizon(
    ops: &[CompactOp],
    width: usize,
    sieve: &GodelSieveWindow,
    steps: u64,
    pool: &mut Pool,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
) -> Result<(u64, u64, u64), String> {
    let cols = sieve.cols;
    if width == 0 || ops.is_empty() {
        codes_out.fill(CellCode::Identity.as_u8());
        mags_out.fill(0);
        return Ok((0, 0, cols as u64));
    }
    let filter = OpNoOpFilter::from_flat_ops(ops, width);
    let mut memo: FastHashMap<&[u64], (u8, u8)> = FastHashMap::default();
    let mut cached_ir: Option<Arc<RegionIr>> = None;
    let steps_nat = Nat::from_u64(steps);

    let mut slots = 0u64;
    let mut uniq = 0u64;
    let mut noops = 0u64;

    for j in 0..cols {
        if filter.is_guaranteed_noop(sieve.nz_masks[j]) {
            codes_out[j] = CellCode::Identity.as_u8();
            mags_out[j] = 0;
            noops += 1;
            continue;
        }
        slots += 1;
        let x = &sieve.col_slice(j)[..width];
        let (c, m) = if let Some(&hit) = memo.get(x) {
            hit
        } else {
            uniq += 1;
            let res =
                eval_flat_horizon_u64(ops, width, x, steps, &steps_nat, &mut cached_ir, pool)?;
            memo.insert(x, res);
            res
        };
        codes_out[j] = c;
        mags_out[j] = m;
        if c == CellCode::Identity.as_u8() {
            noops += 1;
        }
    }
    Ok((slots, uniq, noops))
}

fn eval_flat_horizon_u64(
    ops: &[CompactOp],
    width: usize,
    x: &[u64],
    steps: u64,
    steps_nat: &Nat,
    cached_ir: &mut Option<Arc<RegionIr>>,
    pool: &mut Pool,
) -> Result<(u8, u8), String> {
    if steps <= 64 {
        let mut y64 = x.to_vec();
        let mut ok64 = true;
        for _ in 0..steps {
            if !try_step_ops_u64(ops, &mut y64) {
                ok64 = false;
                break;
            }
        }
        if ok64 {
            return Ok(classify_transition_u64(x, &y64));
        }
        let x128: Vec<u128> = x.iter().copied().map(u128::from).collect();
        let mut y128 = x128.clone();
        let mut ok128 = true;
        for _ in 0..steps {
            if !try_step_ops_u128(ops, &mut y128) {
                ok128 = false;
                break;
            }
        }
        if ok128 {
            return Ok(classify_transition_u128(&x128, &y128));
        }
    }
    let ir = cached_ir.get_or_insert_with(|| region_from_flat_ops(ops.to_vec(), width));
    let xn: Vec<Nat> = x.iter().copied().map(Nat::from_u64).collect();
    let res = pool
        .evaluate(ir, &xn, steps_nat, None)
        .map_err(|e| e.to_string())?;
    Ok(classify_transition_nat(&xn, &res.values))
}

fn eval_godel_region_row(
    region: &RegionIr,
    sieve: &GodelSieveWindow,
    steps: u64,
    pool: &mut Pool,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
) -> Result<(u64, u64, u64), String> {
    let cols = sieve.cols;
    let width = region.width;
    if width == 0 {
        codes_out.fill(CellCode::Identity.as_u8());
        mags_out.fill(0);
        return Ok((0, 0, cols as u64));
    }
    let steps_nat = Nat::from_u64(steps);
    let mut memo: FastHashMap<&[u64], (u8, u8)> = FastHashMap::default();
    let mut uniq = 0u64;
    let mut noops = 0u64;
    for j in 0..cols {
        let x = &sieve.col_slice(j)[..width];
        let (c, m) = if let Some(&hit) = memo.get(x) {
            hit
        } else {
            uniq += 1;
            let xn: Vec<Nat> = x.iter().copied().map(Nat::from_u64).collect();
            let res = pool
                .evaluate(region, &xn, &steps_nat, None)
                .map_err(|e| e.to_string())?;
            let pair = classify_transition_nat(&xn, &res.values);
            memo.insert(x, pair);
            pair
        };
        codes_out[j] = c;
        mags_out[j] = m;
        if c == CellCode::Identity.as_u8() {
            noops += 1;
        }
    }
    Ok((cols as u64, uniq, noops))
}

fn eval_morton_flat_horizon(
    ops: &[CompactOp],
    plan: &MortonWidthPlan,
    steps: u64,
    pool: &mut Pool,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
) -> Result<u64, String> {
    let width = plan.width;
    if width == 0 || ops.is_empty() {
        codes_out.fill(CellCode::Identity.as_u8());
        mags_out.fill(0);
        return Ok(codes_out.len() as u64);
    }
    let steps_nat = Nat::from_u64(steps);
    let mut cached_ir: Option<Arc<RegionIr>> = None;
    let mut noops = 0u64;

    for chunk in &plan.chunks {
        if let Some(base64) = &chunk.base_u64 {
            if base64
                .iter()
                .zip(chunk.r.iter())
                .all(|(&b, &rk)| b.checked_add(rk).is_some())
            {
                let mut x_buf = vec![0u64; width];
                for local in 0..chunk.len {
                    let dx = &chunk.dx[local * width..(local + 1) * width];
                    for v in 0..width {
                        x_buf[v] = base64[v] + dx[v];
                    }
                    let (c, m) = eval_flat_horizon_u64(
                        ops,
                        width,
                        &x_buf,
                        steps,
                        &steps_nat,
                        &mut cached_ir,
                        pool,
                    )?;
                    codes_out[chunk.col_start + local] = c;
                    mags_out[chunk.col_start + local] = m;
                    if c == CellCode::Identity.as_u8() {
                        noops += 1;
                    }
                }
                continue;
            }
        }
        let ir = cached_ir.get_or_insert_with(|| region_from_flat_ops(ops.to_vec(), width));
        let mut x_nat = vec![Nat::ZERO; width];
        for local in 0..chunk.len {
            let dx = &chunk.dx[local * width..(local + 1) * width];
            for v in 0..width {
                x_nat[v] = chunk.base[v].add_u64(dx[v]);
            }
            let res = pool
                .evaluate(ir, &x_nat, &steps_nat, None)
                .map_err(|e| e.to_string())?;
            let (c, m) = classify_transition_nat(&x_nat, &res.values);
            codes_out[chunk.col_start + local] = c;
            mags_out[chunk.col_start + local] = m;
            if c == CellCode::Identity.as_u8() {
                noops += 1;
            }
        }
    }
    Ok(noops)
}

fn eval_morton_region_row(
    region: &RegionIr,
    plan: &MortonWidthPlan,
    steps: u64,
    pool: &mut Pool,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
) -> Result<u64, String> {
    let width = region.width;
    if width == 0 {
        codes_out.fill(CellCode::Identity.as_u8());
        mags_out.fill(0);
        return Ok(codes_out.len() as u64);
    }
    let steps_nat = Nat::from_u64(steps);
    let mut noops = 0u64;
    let mut x_nat = vec![Nat::ZERO; width];
    for chunk in &plan.chunks {
        for local in 0..chunk.len {
            let dx = &chunk.dx[local * width..(local + 1) * width];
            for v in 0..width {
                x_nat[v] = chunk.base[v].add_u64(dx[v]);
            }
            let res = pool
                .evaluate(region, &x_nat, &steps_nat, None)
                .map_err(|e| e.to_string())?;
            let (c, m) = classify_transition_nat(&x_nat, &res.values);
            codes_out[chunk.col_start + local] = c;
            mags_out[chunk.col_start + local] = m;
            if c == CellCode::Identity.as_u8() {
                noops += 1;
            }
        }
    }
    Ok(noops)
}

/// JSON convenience wrapper around [`render_table_window`] (handy for WASM/FFI bridges).
pub fn render_table_window_json(query_json: &str) -> Result<String, String> {
    let query: TableWindowQuery =
        serde_json::from_str(query_json).map_err(|e| format!("invalid window query JSON: {e}"))?;
    let res = render_table_window(&query)?;
    serde_json::to_string(&res).map_err(|e| format!("failed to serialize window result: {e}"))
}

fn make_fate_ctx<'a>(row: &'a DecodedRow) -> RowFateCtx<'a> {
    if let Some(ops) = row.ops.as_deref() {
        RowFateCtx::from_flat(ops, row.width)
    } else if let Some(region) = row.region.as_deref() {
        RowFateCtx::from_region(region)
    } else {
        RowFateCtx::from_flat(&[], row.width)
    }
}

#[inline]
fn compute_collapse_x100(slots: u64, uniq: u64, cols: u64, global_uniq: u64) -> u32 {
    if uniq > 0 && slots > 0 {
        ((slots as u128 * 100) / uniq as u128).min(u32::MAX as u128) as u32
    } else if global_uniq > 0 && cols > 0 {
        ((cols as u128 * 100) / global_uniq as u128).min(u32::MAX as u128) as u32
    } else {
        100
    }
}

#[inline]
fn compute_permille(part: u64, total: u64) -> u32 {
    if total == 0 {
        0
    } else {
        ((part as u128 * 1000) / total as u128).min(1000) as u32
    }
}
