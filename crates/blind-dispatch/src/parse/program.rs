//! Program, ops, I/O pair, signed matrix, and GF(2) matrix JSON parsers & encoders.

use std::sync::Arc;

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_ir::{
    lower_tree, prime_factorize_l0, prime_factorize_region, region_from_flat_ops, CompactOp,
    RegionIr, RegionItem,
};
use blind_table::TableLimitsKind;
use serde_json::{json, Value};
use smallvec::SmallVec;

use super::{parse_pid_val, parse_u128_val};

/// Exact `(input, output)` state pairs for inverse synthesis.
pub type ExactPairs = Vec<(Vec<u64>, Vec<u64>)>;

/// Partial `(input, output)` state pairs allowing `None` wildcards in output coordinates.
pub type PartialPairs = Vec<(Vec<u64>, Vec<Option<u64>>)>;

/// Parse a JSON array of flat L0 `[sources, guards, targets]` ops with mandatory
/// arity (`1..=2`, `<= 2`, `<= 2`), distinct delta sources, and optional cross-role
/// disjointness validation.
pub fn parse_ops_array_checked(
    arr: &[Value],
    require_disjoint: bool,
) -> Result<(Vec<CompactOp>, usize), String> {
    let mut ops = Vec::with_capacity(arr.len());
    let mut max_v = 0usize;
    for (i, row) in arr.iter().enumerate() {
        let triple = row
            .as_array()
            .filter(|a| a.len() == 3)
            .ok_or_else(|| format!("ops[{i}] must be [sources, guards, targets]"))?;
        let parse_u32s = |val: &Value, lbl: &str| -> Result<Vec<u32>, String> {
            let items = val
                .as_array()
                .ok_or_else(|| format!("ops[{i}].{lbl} must be an array"))?;
            items
                .iter()
                .map(|x| {
                    let u = x
                        .as_u64()
                        .ok_or_else(|| format!("ops[{i}].{lbl} entries must be u32"))?;
                    u32::try_from(u).map_err(|_| format!("ops[{i}].{lbl} entry exceeds u32"))
                })
                .collect()
        };
        let s = parse_u32s(&triple[0], "sources")?;
        let g = parse_u32s(&triple[1], "guards")?;
        let t = parse_u32s(&triple[2], "targets")?;
        if s.is_empty() || s.len() > 2 {
            return Err(format!(
                "ops[{i}].sources must have 1 or 2 variables (got {})",
                s.len()
            ));
        }
        if g.len() > 2 {
            return Err(format!(
                "ops[{i}].guards must have at most 2 variables (got {})",
                g.len()
            ));
        }
        if t.len() > 2 {
            return Err(format!(
                "ops[{i}].targets must have at most 2 variables (got {})",
                t.len()
            ));
        }
        if s.len() == 2 && s[0] == s[1] {
            return Err(format!(
                "ops[{i}].sources must have distinct delta variables (repeated {})",
                s[0]
            ));
        }
        if require_disjoint {
            let mut seen_vars: SmallVec<[u32; 6]> = SmallVec::new();
            for &v in s.iter().chain(&g).chain(&t) {
                if seen_vars.contains(&v) {
                    return Err(format!(
                        "ops[{i}] repeats variable {v} across sources/guards/targets (roles must be disjoint)"
                    ));
                }
                seen_vars.push(v);
                max_v = max_v.max(v as usize + 1);
            }
        } else {
            for &v in s.iter().chain(&g).chain(&t) {
                max_v = max_v.max(v as usize + 1);
            }
        }
        ops.push(CompactOp::from_slices(&s, &g, &t));
    }
    Ok((ops, max_v))
}

/// Parse a JSON array of flat L0 `[sources, guards, targets]` ops with mandatory
/// arity (`1..=2`, `<= 2`, `<= 2`) and role-disjointness validation.
pub fn parse_ops_array(arr: &[Value]) -> Result<(Vec<CompactOp>, usize), String> {
    parse_ops_array_checked(arr, true)
}

/// Parse a program value with configurable cross-role disjointness check for raw ops arrays.
pub fn parse_region_val_checked(
    prog: &Value,
    width_opt: Option<usize>,
    lim: &Limits,
    require_disjoint: bool,
) -> Result<(Arc<RegionIr>, usize, Option<Nat>), String> {
    if let Some(arr) = prog.as_array() {
        let (ops, max_v) = parse_ops_array_checked(arr, require_disjoint)?;
        let eff_w = match width_opt {
            Some(w) if w < max_v => {
                return Err(format!(
                    "width {w} is smaller than maximum variable index + 1 ({max_v})"
                ));
            }
            Some(w) => w,
            None => max_v,
        };
        return Ok((region_from_flat_ops(ops, eff_w), eff_w, None));
    }
    let pid = parse_pid_val(prog)?;
    let nodes = codec_decode(&pid, lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let eff_w = match width_opt {
        Some(w) if w < ir.width => {
            return Err(format!(
                "width {w} is smaller than decoded program width {}",
                ir.width
            ));
        }
        Some(w) => w,
        None => ir.width,
    };
    Ok((ir, eff_w, Some(pid)))
}

/// Parse a program value (either a flat L0 ops array with mandatory arity/disjointness
/// checks, or a positive decimal/integer PID decoded under `lim`).
pub fn parse_region_val(
    prog: &Value,
    width_opt: Option<usize>,
    lim: &Limits,
) -> Result<(Arc<RegionIr>, usize, Option<Nat>), String> {
    parse_region_val_checked(prog, width_opt, lim, true)
}

/// Parse a program value and require it to be a flat depth-0 L0 program.
pub fn parse_flat_program_val(
    prog: &Value,
    width_opt: Option<usize>,
    lim: &Limits,
) -> Result<(Vec<CompactOp>, usize, Option<String>), String> {
    let (ir, eff_w, pid_opt) = parse_region_val(prog, width_opt, lim)?;
    let flat = ir
        .flat_ops()
        .ok_or_else(|| "program is not flat L0".to_string())?;
    Ok((flat.to_vec(), eff_w, pid_opt.map(|p| p.to_decimal_string())))
}

/// Parse a JSON array of `[in_vec, out_vec]` pairs where `out_vec` may contain `null` wildcards.
pub fn parse_partial_pairs(val: &Value, field: &str) -> Result<(PartialPairs, bool), String> {
    let arr = val
        .as_array()
        .ok_or_else(|| format!("missing required array field '{field}'"))?;
    let mut pairs = Vec::with_capacity(arr.len());
    let mut has_wildcard = false;
    for (idx, p) in arr.iter().enumerate() {
        let pair_arr = p
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("{field}[{idx}] must be a 2-element array [in, out]"))?;
        let inp: Vec<u64> = pair_arr[0]
            .as_array()
            .ok_or_else(|| format!("{field}[{idx}].in must be an array"))?
            .iter()
            .enumerate()
            .map(|(j, x)| {
                x.as_u64()
                    .ok_or_else(|| format!("{field}[{idx}].in[{j}] must be a nonnegative u64"))
            })
            .collect::<Result<_, _>>()?;
        let out_arr = pair_arr[1]
            .as_array()
            .ok_or_else(|| format!("{field}[{idx}].out must be an array"))?;
        let mut out = Vec::with_capacity(out_arr.len());
        for (j, x) in out_arr.iter().enumerate() {
            if x.is_null() {
                has_wildcard = true;
                out.push(None);
            } else {
                let u = x.as_u64().ok_or_else(|| {
                    format!("{field}[{idx}].out[{j}] must be a nonnegative u64 or null")
                })?;
                out.push(Some(u));
            }
        }
        pairs.push((inp, out));
    }
    Ok((pairs, has_wildcard))
}

/// Convert wildcard-free [`PartialPairs`] into [`ExactPairs`].
#[must_use]
pub fn partial_to_exact_pairs(pairs: PartialPairs) -> ExactPairs {
    pairs
        .into_iter()
        .map(|(inp, out)| (inp, out.into_iter().map(Option::unwrap).collect()))
        .collect()
}

/// Parse an exact signed decimal string (optional leading `+` or `-`) into [`SignedInt`].
pub fn parse_signed_decimal(s: &str) -> Result<SignedInt, String> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Err("empty integer string".to_string());
    }
    let (neg, digits) = if let Some(rest) = trimmed.strip_prefix('-') {
        (true, rest)
    } else if let Some(rest) = trimmed.strip_prefix('+') {
        (false, rest)
    } else {
        (false, trimmed)
    };
    let mag = Nat::from_decimal_str(digits)?;
    if mag.is_zero() {
        return Ok(SignedInt::ZERO);
    }
    let pos = SignedInt::from_nat(&mag);
    Ok(if neg { pos.neg_ref() } else { pos })
}

/// Parse a signed integer from a JSON number or decimal string into [`SignedInt`].
pub fn parse_signed_val(v: &Value, ctx: &str) -> Result<SignedInt, String> {
    match v {
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(SignedInt::from_i64(i))
            } else if let Some(u) = n.as_u64() {
                Ok(SignedInt::from_i128(i128::from(u)))
            } else {
                Err(format!("{ctx} must be an integer"))
            }
        }
        Value::String(s) => parse_signed_decimal(s),
        _ => Err(format!("{ctx} must be an integer or decimal string")),
    }
}

/// Parse a JSON array of signed integers into `Vec<SignedInt>`.
pub fn parse_signed_vec_val(v: &Value, ctx: &str) -> Result<Vec<SignedInt>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array"))?;
    arr.iter()
        .enumerate()
        .map(|(i, el)| parse_signed_val(el, &format!("{ctx}[{i}]")))
        .collect()
}

/// Parse a JSON 2D array of signed integers into `Vec<Vec<SignedInt>>`.
pub fn parse_signed_mat_val(v: &Value, ctx: &str) -> Result<Vec<Vec<SignedInt>>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be a 2D array"))?;
    arr.iter()
        .enumerate()
        .map(|(r, row)| parse_signed_vec_val(row, &format!("{ctx}[{r}]")))
        .collect()
}

/// Parse a signed `i128` from a JSON integer or decimal string.
pub fn parse_i128_val(v: &Value, ctx: &str) -> Result<i128, String> {
    match v {
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(i128::from(i))
            } else if let Some(u) = n.as_u64() {
                Ok(i128::from(u))
            } else {
                Err(format!("{ctx} must be an integer"))
            }
        }
        Value::String(s) => s
            .trim()
            .parse::<i128>()
            .map_err(|e| format!("invalid i128 for {ctx}: {e}")),
        _ => Err(format!("{ctx} must be an integer or decimal string")),
    }
}

/// Parse a JSON array of `i128` values into `SmallVec<[i128; 16]>`.
pub fn parse_i128_vec(v: &Value, ctx: &str) -> Result<SmallVec<[i128; 16]>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array"))?;
    let mut out = SmallVec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        out.push(parse_i128_val(item, &format!("{ctx}[{i}]"))?);
    }
    Ok(out)
}

/// Parse a JSON array of `i64` values.
pub fn parse_i64_slice(v: &Value, ctx: &str) -> Result<Vec<i64>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array of integers"))?;
    arr.iter()
        .enumerate()
        .map(|(i, x)| {
            x.as_i64()
                .ok_or_else(|| format!("{ctx}[{i}] must be a signed 64-bit integer"))
        })
        .collect()
}

/// Parse a required JSON `i64` array field by key.
pub fn parse_i64_array_field(args: &Value, key: &str) -> Result<Vec<i64>, String> {
    let v = args
        .get(key)
        .ok_or_else(|| format!("missing required integer array field '{key}'"))?;
    parse_i64_slice(v, key)
}

/// Parse a 2D binary `{0, 1}` matrix with column count cap `max_cols`.
pub fn parse_gf2_matrix(
    v: &Value,
    max_cols: usize,
    require_non_empty: bool,
) -> Result<Vec<Vec<u8>>, String> {
    let rows_arr = v
        .as_array()
        .ok_or_else(|| "matrix must be a 2D binary array".to_string())?;
    if require_non_empty && rows_arr.is_empty() {
        return Err("matrix must be non-empty".to_string());
    }
    let mut matrix: Vec<Vec<u8>> = Vec::with_capacity(rows_arr.len());
    let mut expected_cols: Option<usize> = None;
    for (r, rv) in rows_arr.iter().enumerate() {
        let row_arr = rv
            .as_array()
            .ok_or_else(|| format!("matrix[{r}] must be an array of 0/1 integers"))?;
        let cols = match expected_cols {
            Some(c) => {
                if row_arr.len() != c {
                    return Err(format!(
                        "matrix row {r} has len {}, expected {c}",
                        row_arr.len()
                    ));
                }
                c
            }
            None => {
                if require_non_empty && row_arr.is_empty() {
                    return Err(format!("matrix cols must be in 1..={max_cols} (got 0)"));
                }
                if row_arr.len() > max_cols {
                    return Err(format!(
                        "gf2_xor supports at most {max_cols} columns (got {})",
                        row_arr.len()
                    ));
                }
                expected_cols = Some(row_arr.len());
                row_arr.len()
            }
        };
        let mut row = Vec::with_capacity(cols);
        for (c, bv) in row_arr.iter().enumerate() {
            let bit = bv
                .as_i64()
                .ok_or_else(|| format!("matrix[{r}][{c}] must be integer 0 or 1"))?;
            if bit != 0 && bit != 1 {
                return Err(format!(
                    "matrix[{r}][{c}] = {bit} is not in GF(2) ({{0, 1}})"
                ));
            }
            row.push(bit as u8);
        }
        matrix.push(row);
    }
    Ok(matrix)
}

/// Parse GF(2) matrix rows given either as `u128` bitmasks (int/decimal/hex) or 0/1 bit arrays.
pub fn parse_matrix_rows_u128(rows_val: &Value, cols: usize) -> Result<Vec<u128>, String> {
    let arr = rows_val
        .as_array()
        .ok_or_else(|| "matrix_rows must be an array".to_string())?;
    let mut out = Vec::with_capacity(arr.len());
    for (r, item) in arr.iter().enumerate() {
        if let Some(bits) = item.as_array() {
            if bits.len() != cols {
                return Err(format!(
                    "matrix_rows[{r}] length {} != cols {cols}",
                    bits.len()
                ));
            }
            let mut mask = 0u128;
            for (c, b) in bits.iter().enumerate() {
                let v = b
                    .as_u64()
                    .ok_or_else(|| format!("matrix_rows[{r}][{c}] must be 0 or 1"))?;
                if v > 1 {
                    return Err(format!("matrix_rows[{r}][{c}] = {v} is not in {{0, 1}}"));
                }
                if v == 1 && c < 128 {
                    mask |= 1u128 << c;
                }
            }
            out.push(mask);
        } else {
            out.push(parse_u128_val(item, &format!("matrix_rows[{r}]"))?);
        }
    }
    Ok(out)
}

/// Convert a slice of [`CompactOp`] to a JSON list of `[sources, guards, targets]`.
#[must_use]
pub fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
    ops.iter()
        .map(|op| {
            json!([
                op.src_slice().to_vec(),
                op.guard_slice().to_vec(),
                op.target_slice().to_vec(),
            ])
        })
        .collect()
}

/// Canonically encode a flat L0 [`CompactOp`] slice back into a decimal PID string.
#[must_use]
pub fn encode_l0_ops_pid(ops: &[CompactOp]) -> Option<String> {
    if ops.is_empty() {
        return None;
    }
    let nodes: Vec<Node> = ops
        .iter()
        .map(|op| {
            Node::Ordinary(Row::new(
                SmallVec::from_slice(op.src_slice()),
                SmallVec::from_slice(op.guard_slice()),
                SmallVec::from_slice(op.target_slice()),
            ))
        })
        .collect();
    codec_encode(&nodes, &Limits::l0())
        .ok()
        .map(|(pid, _)| pid.to_decimal_string())
}

/// Count total ops (including 1 per `CallNode` header) recursively in a [`RegionIr`].
#[must_use]
pub fn count_region_ops(region: &RegionIr) -> usize {
    region
        .items
        .iter()
        .map(|item| match item {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + count_region_ops(child),
        })
        .sum()
}

fn region_to_nodes_mapped(region: &RegionIr, l2p: Option<&[u32]>) -> Vec<Node> {
    let map_v = |v: u32| l2p.map_or(v, |m| m[v as usize]);
    let mut nodes = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let s: SmallVec<[u32; 2]> = op.src_slice().iter().map(|&v| map_v(v)).collect();
                    let g: SmallVec<[u32; 2]> =
                        op.guard_slice().iter().map(|&v| map_v(v)).collect();
                    let t: SmallVec<[u32; 2]> =
                        op.target_slice().iter().map(|&v| map_v(v)).collect();
                    nodes.push(Node::Ordinary(Row::new(s, g, t)));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let child_map: Vec<u32> = local_to_parent.iter().map(|&v| map_v(v)).collect();
                let s = SmallVec::from_slice(&[map_v(*timer)]);
                let g: SmallVec<[u32; 2]> = guard.iter().map(|&v| map_v(v)).collect();
                let c: SmallVec<[u32; 2]> = counter.iter().map(|&v| map_v(v)).collect();
                let body = region_to_nodes_mapped(child, Some(&child_map));
                nodes.push(Node::Call {
                    header: Row::new(s, g, c),
                    body,
                });
            }
        }
    }
    nodes
}

/// Canonically encode any [`RegionIr`] back into a decimal PID string under `limits`.
#[must_use]
pub fn encode_region_pid(region: &RegionIr, limits: &Limits) -> Option<String> {
    if region.items.is_empty() {
        return None;
    }
    let nodes = region_to_nodes_mapped(region, None);
    codec_encode(&nodes, limits)
        .ok()
        .map(|(pid, _)| pid.to_decimal_string())
}

/// Decode a PID under `limits` and return the canonical decimal PIDs of its Level-2 prime factors.
#[must_use]
pub fn extract_prime_factor_pids(pid_str: &str, limits: TableLimitsKind) -> Vec<String> {
    let Ok(pid) = Nat::from_decimal_str(pid_str) else {
        return Vec::new();
    };
    let lim = limits.to_limits();
    let Ok(nodes) = codec_decode(&pid, &lim, None) else {
        return Vec::new();
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return Vec::new();
    };
    if let Some(ops) = ir.flat_ops() {
        if ops.is_empty() {
            return Vec::new();
        }
        let fact = prime_factorize_l0(ops, ir.width);
        return fact
            .factors
            .iter()
            .filter_map(|f| encode_l0_ops_pid(&f.normal_form.ops))
            .collect();
    }
    let fact = prime_factorize_region(&ir);
    fact.factors
        .iter()
        .filter_map(|f| encode_region_pid(&f.normal_form.region, &lim))
        .collect()
}
