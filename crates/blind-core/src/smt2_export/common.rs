//! Shared SMT-LIB2 codegen primitives used across `smt2_export/*`,
//! `l0/phase_atlas_export_smt2.rs`, `l0/modular_epoch_export.rs`, `l0/sink_slice.rs`,
//! `l0/pass_polyhedron_export.rs`, and `d0/qdq_int8/smt2.rs`.

use blind_bigint::SignedInt;
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::lean4_export::common::{dedup_guards, target_mults};

/// Format a signed `i128` as an SMT-LIB2 integer literal (`42` or `(- 42)`).
pub(crate) fn fmt_int(v: i128) -> String {
    if v >= 0 {
        v.to_string()
    } else {
        format!("(- {})", v.unsigned_abs())
    }
}

/// Format a `SignedInt` as an SMT-LIB2 integer literal.
pub(crate) fn fmt_signed(v: &SignedInt) -> String {
    if v.is_negative() {
        format!("(- {})", v.neg_ref().to_nat().unwrap().to_decimal_string())
    } else {
        v.to_nat().unwrap().to_decimal_string()
    }
}

/// Join `cl` under n-ary SMT-LIB2 operator `op` with identity `empty`.
pub(crate) fn fmt_op(op: &str, empty: &str, cl: &[String]) -> String {
    match cl.len() {
        0 => empty.into(),
        1 => cl[0].clone(),
        _ => format!("({op} {})", cl.join(" ")),
    }
}

/// SMT-LIB2 conjunction `(and ...)` with identity `true`.
pub(crate) fn fmt_and(cl: &[String]) -> String {
    fmt_op("and", "true", cl)
}

/// SMT-LIB2 disjunction `(or ...)` with identity `false`.
pub(crate) fn fmt_or(cl: &[String]) -> String {
    fmt_op("or", "false", cl)
}

/// Format `(x0 Int) (x1 Int) ... (x{w-1} Int)`.
pub(crate) fn fmt_params(w: usize) -> String {
    (0..w)
        .map(|v| format!("(x{v} Int)"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Format `{pfx}0 {pfx}1 ... {pfx}{w-1}`.
pub(crate) fn fmt_vars(pfx: &str, w: usize) -> String {
    (0..w)
        .map(|v| format!("{pfx}{v}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Format a single nonzero linear term `coeff * var` in SMT-LIB2.
pub(crate) fn fmt_term(coeff: i64, var: &str) -> String {
    match coeff {
        1 => var.to_owned(),
        -1 => format!("(- {var})"),
        k => format!("(* {} {var})", fmt_int(i128::from(k))),
    }
}

/// Format a sparse linear combination `sum c * x{v}` in SMT-LIB2.
pub(crate) fn fmt_linexpr(terms: &[(usize, i64)]) -> String {
    let parts: Vec<String> = terms
        .iter()
        .filter(|&&(_, c)| c != 0)
        .map(|&(v, c)| fmt_term(c, &format!("x{v}")))
        .collect();
    fmt_op("+", "0", &parts)
}

/// Format a dense affine expression `sum coeffs[i] * x{i} + constant` in SMT-LIB2.
pub(crate) fn fmt_linexpr_const(coeffs: &[i64], constant: i64) -> String {
    let mut parts: Vec<String> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c != 0)
        .map(|(v, &c)| fmt_term(c, &format!("x{v}")))
        .collect();
    if constant != 0 {
        parts.push(fmt_int(i128::from(constant)));
    }
    fmt_op("+", "0", &parts)
}

fn scale_term(v: usize, m: usize) -> String {
    match m {
        0 => "0".into(),
        1 => format!("x{v}"),
        k => format!("(* {k} x{v})"),
    }
}

fn add_scaled(dst: usize, src: usize, m: usize) -> String {
    match m {
        0 => format!("x{dst}"),
        1 => format!("(+ x{dst} x{src})"),
        k => format!("(+ x{dst} (* {k} x{src}))"),
    }
}

/// SMT-LIB2 expression for coordinate `v` after `op` fires (ignoring guards).
pub(crate) fn op_coord_fire_expr(op: &CompactOp, v: usize, mults: &[usize]) -> String {
    if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        let s = op.sources[0] as usize;
        return if v == s {
            scale_term(s, mults[s])
        } else {
            add_scaled(v, s, mults[v])
        };
    }
    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
    let br = |sm: usize, bg: usize| -> String {
        if v == sm {
            scale_term(sm, mults[sm])
        } else if v == bg {
            match mults[bg] {
                0 => format!("(- x{bg} x{sm})"),
                1 => format!("x{bg}"),
                m => add_scaled(bg, sm, m - 1),
            }
        } else {
            add_scaled(v, sm, mults[v])
        }
    };
    format!("(ite (>= x{a} x{b}) {} {})", br(b, a), br(a, b))
}

/// Emit `(define-fun {fn_pfx}_{v} ({params}) Int ...)` for every variable modified by `op`.
/// Returns `(mod_vars, read_vars)`.
pub(crate) fn emit_single_op_funs(
    s: &mut String,
    fn_pfx: &str,
    op: &CompactOp,
    width: usize,
    params: &str,
) -> (Vec<usize>, Vec<usize>) {
    let (guards, mults) = (dedup_guards(op), target_mults(op, width));
    let mut mv: Vec<usize> = op
        .src_slice()
        .iter()
        .chain(op.target_slice())
        .map(|&u| u as usize)
        .filter(|&u| u < width)
        .collect();
    mv.sort_unstable();
    mv.dedup();
    let mut rv = mv.clone();
    rv.extend(guards.iter().copied().filter(|&g| g < width));
    rv.sort_unstable();
    rv.dedup();
    let gcond = (!guards.is_empty()).then(|| {
        fmt_and(
            &guards
                .iter()
                .map(|&g| format!("(> x{g} 0)"))
                .collect::<Vec<_>>(),
        )
    });
    for &v in &mv {
        let fire = op_coord_fire_expr(op, v, &mults);
        let body = gcond
            .as_ref()
            .map_or(fire.clone(), |gc| format!("(ite {gc} {fire} x{v})"));
        let _ = writeln!(s, "(define-fun {fn_pfx}_{v} ({params}) Int {body})");
    }
    (mv, rv)
}

/// Emit `{pfx}stepOp_{i}_{v}` and dead-code-sliced `{pfx}stepPass_{v}` SMT-LIB2 definitions.
pub(crate) fn emit_transition_system_prefixed(
    s: &mut String,
    ops: &[CompactOp],
    width: usize,
    pfx: &str,
) {
    let params = fmt_params(width);
    let (mut mod_vars, mut read_vars) =
        (Vec::with_capacity(ops.len()), Vec::with_capacity(ops.len()));
    for (idx, op) in ops.iter().enumerate() {
        let (mv, rv) = emit_single_op_funs(s, &format!("{pfx}stepOp_{idx}"), op, width, &params);
        mod_vars.push(mv);
        read_vars.push(rv);
    }
    let _ = writeln!(s);
    for v in 0..width {
        let mut needed = vec![false; width];
        needed[v] = true;
        let mut keep_ops = vec![Vec::new(); ops.len()];
        for i in (0..ops.len()).rev() {
            let kept: Vec<usize> = mod_vars[i].iter().copied().filter(|&u| needed[u]).collect();
            if !kept.is_empty() {
                for &r in &read_vars[i] {
                    needed[r] = true;
                }
                keep_ops[i] = kept;
            }
        }
        let mut cur: Vec<String> = (0..width).map(|u| format!("x{u}")).collect();
        let (mut body, mut opens) = (String::new(), 0usize);
        for (i, kept) in keep_ops.iter().enumerate() {
            if kept.is_empty() {
                continue;
            }
            let args = cur.join(" ");
            let binds: Vec<String> = kept
                .iter()
                .map(|&u| format!("(s{i}_{u} ({pfx}stepOp_{i}_{u} {args}))"))
                .collect();
            let _ = write!(body, "(let ({}) ", binds.join(" "));
            opens += 1;
            for &u in kept {
                cur[u] = format!("s{i}_{u}");
            }
        }
        body.push_str(&cur[v]);
        for _ in 0..opens {
            body.push(')');
        }
        let _ = writeln!(s, "(define-fun {pfx}stepPass_{v} ({params}) Int {body})");
    }
    let _ = writeln!(s);
}

/// Emit `stepOp_{i}_{v}` and `stepPass_{v}` SMT-LIB2 transition definitions.
pub(crate) fn emit_transition_system(s: &mut String, ops: &[CompactOp], width: usize) {
    emit_transition_system_prefixed(s, ops, width, "");
}

/// Emit an unrolled `count`-step chain `{pfx}0_* .. {pfx}{count}_*` with `init_eqs` at step 0.
pub(crate) fn emit_step_chain(
    s: &mut String,
    width: usize,
    pfx: &str,
    count: usize,
    init_eqs: &[String],
) {
    for k in 0..=count {
        for v in 0..width {
            let _ = writeln!(s, "(declare-const {pfx}{k}_{v} Int)");
        }
        let eqs = if k == 0 {
            init_eqs.to_vec()
        } else {
            let prev = fmt_vars(&format!("{pfx}{}_", k - 1), width);
            (0..width)
                .map(|v| format!("(= {pfx}{k}_{v} (stepPass_{v} {prev}))"))
                .collect()
        };
        let _ = writeln!(s, "(assert {})", fmt_and(&eqs));
    }
}
