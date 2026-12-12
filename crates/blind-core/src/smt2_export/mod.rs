//! Independent, self-contained `SMT-LIB2` (`(set-logic LIA)`) formal proof exporter for `Blind`.
//!
//! Supports BOTH:
//! - Flat L0/D0 programs (`export_smt2_theorem` in [`flat`]) across all 12+ non-termination axioms
//!   and semigroup growth witnesses.
//! - Hierarchical `depth >= 1` `CALL` regions (`export_smt2_region_theorem` in [`hier`]) across
//!   `NoReachableConsumer`, `PeriodicOrbit`, and `RecurrentGuardLock`.

mod flat;
mod hier;
mod hier_its;
mod hier_multiloc;

pub use flat::export_smt2_theorem;
pub(crate) use flat::{emit_inductive_smt2_module, SmtInvariantSpec};
pub use hier::export_smt2_region_theorem;

use blind_bigint::SignedInt;
use blind_ir::CompactOp;
use core::fmt::Write;

pub(super) fn fmt_int(v: i128) -> String {
    if v >= 0 {
        v.to_string()
    } else {
        format!("(- {})", v.unsigned_abs())
    }
}

pub(super) fn fmt_signed(v: &SignedInt) -> String {
    if v.is_negative() {
        format!("(- {})", v.neg_ref().to_nat().unwrap().to_decimal_string())
    } else {
        v.to_nat().unwrap().to_decimal_string()
    }
}

pub(super) fn fmt_op(op: &str, empty: &str, cl: &[String]) -> String {
    match cl.len() {
        0 => empty.into(),
        1 => cl[0].clone(),
        _ => format!("({op} {})", cl.join(" ")),
    }
}

pub(super) fn fmt_and(cl: &[String]) -> String {
    fmt_op("and", "true", cl)
}

pub(super) fn fmt_or(cl: &[String]) -> String {
    fmt_op("or", "false", cl)
}

pub(super) fn fmt_params(w: usize) -> String {
    (0..w)
        .map(|v| format!("(x{v} Int)"))
        .collect::<Vec<_>>()
        .join(" ")
}

pub(super) fn fmt_vars(pfx: &str, w: usize) -> String {
    (0..w)
        .map(|v| format!("{pfx}{v}"))
        .collect::<Vec<_>>()
        .join(" ")
}

pub(super) fn fmt_linexpr(terms: &[(usize, i64)]) -> String {
    let parts: Vec<String> = terms
        .iter()
        .filter(|&&(_, c)| c != 0)
        .map(|&(v, c)| match c {
            1 => format!("x{v}"),
            -1 => format!("(- x{v})"),
            k => format!("(* {} x{v})", fmt_int(i128::from(k))),
        })
        .collect();
    fmt_op("+", "0", &parts)
}

pub(super) fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::new();
    for &g in op.guard_slice() {
        if !out.contains(&(g as usize)) {
            out.push(g as usize);
        }
    }
    out
}

pub(super) fn target_mults(op: &CompactOp, width: usize) -> Vec<usize> {
    let mut m = vec![0usize; width];
    for &t in op.target_slice() {
        if (t as usize) < width {
            m[t as usize] += 1;
        }
    }
    m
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

pub(super) fn op_coord_fire_expr(op: &CompactOp, v: usize, mults: &[usize]) -> String {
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
pub(super) fn emit_single_op_funs(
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
