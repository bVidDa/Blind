//! Native Normaliz `.in` parser producing exact [`HPolytope`] instances.
//!
//! Supports:
//! - `amb_space <D>`
//! - `inequalities <m>` (`a . x >= 0`)
//! - `equations <k>` (`e . x = 0`)
//! - `inhom_inequalities <m>` (`a . x + c >= 0`, both Normaliz `D`-column homogenized
//!   and `(D+1)`-column affine conventions)
//! - `inhom_equations <k>` (`e . x + c = 0`, both `D`-column and `(D+1)`-column conventions)
//! - `grading` / `dehomogenization` (`g . x = 1`)
//! - `nonnegative` (`x_i >= 0`)
//! - C/C++ style `/* ... */` and `// ...` comments.

use blind_bigint::SignedInt;

use crate::{parse_signed_decimal, HPolytope};

/// Strip `/* ... */` and `// ...` comments from Normaliz `.in` text.
fn strip_comments(input: &str) -> Result<String, String> {
    let bytes = input.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            let mut closed = false;
            while i + 1 < n {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            if !closed {
                return Err("unterminated /* ... */ comment in Normaliz input".to_string());
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    Ok(out)
}

fn parse_int_row(tokens: &[&str]) -> Result<Vec<SignedInt>, String> {
    tokens.iter().map(|t| parse_signed_decimal(t)).collect()
}

/// Parse a Normaliz `.in` file into an exact [`HPolytope`].
pub fn parse_normaliz(input: &str) -> Result<HPolytope, String> {
    let cleaned = strip_comments(input)?;
    let lines: Vec<Vec<&str>> = cleaned
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<&str>>())
        .filter(|toks| !toks.is_empty())
        .collect();

    let mut amb_space: Option<usize> = None;
    let mut hom_ineqs: Vec<Vec<SignedInt>> = Vec::new();
    let mut hom_eqs: Vec<Vec<SignedInt>> = Vec::new();
    let mut inhom_ineqs: Vec<Vec<SignedInt>> = Vec::new();
    let mut inhom_eqs: Vec<Vec<SignedInt>> = Vec::new();
    let mut grading: Option<Vec<SignedInt>> = None;
    let mut nonnegative = false;
    let mut has_inhom = false;
    let mut inhom_cols: Option<usize> = None;

    let mut idx = 0usize;
    while idx < lines.len() {
        let toks = &lines[idx];
        let kw = toks[0];
        match kw {
            "amb_space" => {
                if toks.len() < 2 {
                    return Err("amb_space requires a dimension".to_string());
                }
                let d = toks[1]
                    .parse::<usize>()
                    .map_err(|_| format!("invalid amb_space value: {}", toks[1]))?;
                amb_space = Some(d);
                idx += 1;
            }
            "inequalities" | "equations" | "inhom_inequalities" | "inhom_equations" => {
                let d = amb_space
                    .ok_or_else(|| format!("{kw} appeared before amb_space"))?;
                if toks.len() < 2 {
                    return Err(format!("{kw} requires row count"));
                }
                let rows = toks[1]
                    .parse::<usize>()
                    .map_err(|_| format!("invalid row count for {kw}: {}", toks[1]))?;
                let explicit_cols = if toks.len() >= 3 {
                    Some(
                        toks[2]
                            .parse::<usize>()
                            .map_err(|_| format!("invalid col count for {kw}: {}", toks[2]))?,
                    )
                } else {
                    None
                };
                idx += 1;

                let is_inhom = kw.starts_with("inhom_");
                if is_inhom {
                    has_inhom = true;
                }

                // Read `rows` integer rows (allowing multi-line wrapping if needed, or 1 row per line).
                let expected_cols = if let Some(c) = explicit_cols {
                    c
                } else if is_inhom && rows > 0 && idx < lines.len() {
                    let first_len = lines[idx].len();
                    if first_len == d || first_len == d + 1 {
                        first_len
                    } else {
                        d
                    }
                } else {
                    d
                };

                if is_inhom {
                    if let Some(prev) = inhom_cols {
                        if prev != expected_cols {
                            return Err(format!(
                                "inconsistent column width in {kw}: got {expected_cols}, previously {prev}"
                            ));
                        }
                    } else {
                        inhom_cols = Some(expected_cols);
                    }
                } else if expected_cols != d {
                    return Err(format!(
                        "{kw} column width {expected_cols} does not match amb_space {d}"
                    ));
                }

                let mut collected_tokens: Vec<&str> = Vec::with_capacity(rows * expected_cols);
                while collected_tokens.len() < rows * expected_cols {
                    if idx >= lines.len() {
                        return Err(format!("unexpected EOF while reading {kw}"));
                    }
                    collected_tokens.extend_from_slice(&lines[idx]);
                    idx += 1;
                }
                if collected_tokens.len() != rows * expected_cols {
                    return Err(format!(
                        "{kw} expected {} integers, found {}",
                        rows * expected_cols,
                        collected_tokens.len()
                    ));
                }

                for r in 0..rows {
                    let row = parse_int_row(
                        &collected_tokens[(r * expected_cols)..((r + 1) * expected_cols)],
                    )?;
                    match kw {
                        "inequalities" => hom_ineqs.push(row),
                        "equations" => hom_eqs.push(row),
                        "inhom_inequalities" => inhom_ineqs.push(row),
                        "inhom_equations" => inhom_eqs.push(row),
                        _ => unreachable!(),
                    }
                }
            }
            "grading" | "dehomogenization" => {
                let d = amb_space
                    .ok_or_else(|| format!("{kw} appeared before amb_space"))?;
                let mut g_toks: Vec<&str> = Vec::with_capacity(d);
                if toks.len() > 1 {
                    // Could be `grading 0 0 1` or `grading 1` (row count) followed by next line.
                    if toks.len() == d + 1 {
                        g_toks.extend_from_slice(&toks[1..]);
                        idx += 1;
                    } else if toks.len() == 2 && toks[1] == "1" {
                        idx += 1;
                    } else {
                        g_toks.extend_from_slice(&toks[1..]);
                        idx += 1;
                    }
                } else {
                    idx += 1;
                }
                while g_toks.len() < d {
                    if idx >= lines.len() {
                        return Err(format!("unexpected EOF while reading {kw}"));
                    }
                    g_toks.extend_from_slice(&lines[idx]);
                    idx += 1;
                }
                if g_toks.len() != d {
                    return Err(format!(
                        "{kw} expected {d} entries, got {}",
                        g_toks.len()
                    ));
                }
                grading = Some(parse_int_row(&g_toks)?);
            }
            "nonnegative" => {
                nonnegative = true;
                idx += 1;
            }
            // Standard Normaliz computation goal directives (metadata, not constraints).
            "EhrhartSeries"
            | "HilbertSeries"
            | "Volume"
            | "IntegerHull"
            | "SupportHyperplanes"
            | "TotalDegree"
            | "NoGradingDenom"
            | "Deg1Elements"
            | "LatticePoints"
            | "VerticesOfPolyhedron"
            | "Triangulation" => {
                idx += 1;
            }
            other => {
                return Err(format!("unsupported Normaliz keyword: {other}"));
            }
        }
    }

    let d = amb_space.ok_or_else(|| "missing amb_space in Normaliz input".to_string())?;
    let mut ineq_a: Vec<Vec<SignedInt>> = Vec::new();
    let mut ineq_b: Vec<SignedInt> = Vec::new();
    let mut eq_a: Vec<Vec<SignedInt>> = Vec::new();
    let mut eq_b: Vec<SignedInt> = Vec::new();

    // Case 1: affine-style inhom_* with (d + 1) columns: a . x + c >= 0 / = 0 directly in R^d.
    if has_inhom && inhom_cols == Some(d + 1) {
        if !hom_ineqs.is_empty() || !hom_eqs.is_empty() {
            for r in hom_ineqs {
                ineq_a.push(r.into_iter().map(|x| x.neg_ref()).collect());
                ineq_b.push(SignedInt::ZERO);
            }
            for r in hom_eqs {
                eq_a.push(r);
                eq_b.push(SignedInt::ZERO);
            }
        }
        for mut r in inhom_ineqs {
            let c = r.pop().expect("d + 1 cols");
            // a . x + c >= 0  <=>  (-a) . x <= c.
            ineq_a.push(r.into_iter().map(|x| x.neg_ref()).collect());
            ineq_b.push(c);
        }
        for mut r in inhom_eqs {
            let c = r.pop().expect("d + 1 cols");
            // e . x + c = 0  <=>  e . x = -c.
            eq_a.push(r);
            eq_b.push(c.neg_ref());
        }
        if nonnegative {
            for i in 0..d {
                let mut row = vec![SignedInt::ZERO; d];
                row[i] = SignedInt::from_i64(-1);
                ineq_a.push(row);
                ineq_b.push(SignedInt::ZERO);
            }
        }
        if let Some(g) = grading {
            eq_a.push(g);
            eq_b.push(SignedInt::ONE);
        }
        return Ok(HPolytope {
            ambient_dim: d,
            ineq_a,
            ineq_b,
            eq_a,
            eq_b,
        });
    }

    // Case 2: Official Normaliz homogenized convention (all matrices have `d` columns).
    // Homogeneous inequalities/equations: a . x >= 0, e . x = 0.
    // Inhomogeneous matrices: last coordinate x_{d-1} is homogenized to 1.
    for r in hom_ineqs.into_iter().chain(inhom_ineqs) {
        ineq_a.push(r.into_iter().map(|x| x.neg_ref()).collect());
        ineq_b.push(SignedInt::ZERO);
    }
    for r in hom_eqs.into_iter().chain(inhom_eqs) {
        eq_a.push(r);
        eq_b.push(SignedInt::ZERO);
    }
    if nonnegative {
        for i in 0..d {
            let mut row = vec![SignedInt::ZERO; d];
            row[i] = SignedInt::from_i64(-1);
            ineq_a.push(row);
            ineq_b.push(SignedInt::ZERO);
        }
    }
    if let Some(g) = grading {
        eq_a.push(g);
        eq_b.push(SignedInt::ONE);
    } else if has_inhom {
        if d == 0 {
            return Err("amb_space must be >= 1 for inhom_ constraints".to_string());
        }
        let mut last_one = vec![SignedInt::ZERO; d];
        last_one[d - 1] = SignedInt::ONE;
        eq_a.push(last_one);
        eq_b.push(SignedInt::ONE);
    }

    Ok(HPolytope {
        ambient_dim: d,
        ineq_a,
        ineq_b,
        eq_a,
        eq_b,
    })
}
