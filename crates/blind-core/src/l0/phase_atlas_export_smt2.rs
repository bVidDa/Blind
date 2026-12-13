//! Pure `QF_LIA` SMT-LIB2 exporter for `PhaseAtlas` regions (Wave 71).

use core::fmt::Write;

use blind_ir::past::PastCone;
use blind_ir::CompactOp;

use super::{dedup_guards, synthesize_region_proof_plan, target_mults, RegionProofPlan};
use crate::l0::phase_atlas::PhaseRegion;

fn smt_join(op: &str, empty: &str, cl: &[String]) -> String {
    match cl.len() {
        0 => empty.into(),
        1 => cl[0].clone(),
        _ => format!("({op} {})", cl.join(" ")),
    }
}

fn fmt_smt_past_cone(cone: &PastCone) -> String {
    let mut cl = Vec::new();
    for v in 0..cone.k {
        if (cone.zero_mask >> v) & 1 != 0 {
            cl.push(format!("(= x{v} 0)"));
        }
        if (cone.pos_mask >> v) & 1 != 0 {
            cl.push(format!("(> x{v} 0)"));
        }
    }
    for &(e, strict) in &cone.ineqs {
        let terms: Vec<String> = (0..cone.k)
            .filter_map(|v| match e.c[v] {
                0 => None,
                1 => Some(format!("x{v}")),
                -1 => Some(format!("(- x{v})")),
                k if k > 0 => Some(format!("(* {k} x{v})")),
                k => Some(format!("(* (- {}) x{v})", k.unsigned_abs())),
            })
            .collect();
        let lhs = smt_join("+", "0", &terms);
        cl.push(format!("({} {lhs} 0)", if strict { ">" } else { ">=" }));
    }
    smt_join("and", "true", &cl)
}

fn emit_smt_transition(s: &mut String, ops: &[CompactOp], width: usize) {
    let params = (0..width)
        .map(|v| format!("(x{v} Int)"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut mod_vars = Vec::with_capacity(ops.len());
    let mut read_vars = Vec::with_capacity(ops.len());
    for (idx, op) in ops.iter().enumerate() {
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
            smt_join(
                "and",
                "true",
                &guards
                    .iter()
                    .map(|&g| format!("(> x{g} 0)"))
                    .collect::<Vec<_>>(),
            )
        });
        let sc = |v: usize, m: usize| match m {
            0 => "0".into(),
            1 => format!("x{v}"),
            k => format!("(* {k} x{v})"),
        };
        let add = |d: usize, sr: usize, m: usize| match m {
            0 => format!("x{d}"),
            1 => format!("(+ x{d} x{sr})"),
            k => format!("(+ x{d} (* {k} x{sr}))"),
        };
        for &v in &mv {
            let fire = if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let s0 = op.sources[0] as usize;
                if v == s0 {
                    sc(s0, mults[s0])
                } else {
                    add(v, s0, mults[v])
                }
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let br = |sm: usize, bg: usize| -> String {
                    if v == sm {
                        sc(sm, mults[sm])
                    } else if v == bg {
                        match mults[bg] {
                            0 => format!("(- x{bg} x{sm})"),
                            1 => format!("x{bg}"),
                            m => add(bg, sm, m - 1),
                        }
                    } else {
                        add(v, sm, mults[v])
                    }
                };
                format!("(ite (>= x{a} x{b}) {} {})", br(b, a), br(a, b))
            };
            let body = gcond
                .as_ref()
                .map_or(fire.clone(), |gc| format!("(ite {gc} {fire} x{v})"));
            let _ = writeln!(s, "(define-fun stepOp_{idx}_{v} ({params}) Int {body})");
        }
        mod_vars.push(mv);
        read_vars.push(rv);
    }
    let _ = writeln!(s);
    for v in 0..width {
        let mut needed = vec![false; width];
        needed[v] = true;
        let mut keep = vec![Vec::new(); ops.len()];
        for i in (0..ops.len()).rev() {
            let kept: Vec<usize> = mod_vars[i].iter().copied().filter(|&u| needed[u]).collect();
            if !kept.is_empty() {
                for &r in &read_vars[i] {
                    needed[r] = true;
                }
                keep[i] = kept;
            }
        }
        let mut cur: Vec<String> = (0..width).map(|u| format!("x{u}")).collect();
        let (mut body, mut opens) = (String::new(), 0usize);
        for (i, kept) in keep.iter().enumerate() {
            if kept.is_empty() {
                continue;
            }
            let args = cur.join(" ");
            let binds: Vec<String> = kept
                .iter()
                .map(|&u| format!("(s{i}_{u} (stepOp_{i}_{u} {args}))"))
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
        let _ = writeln!(s, "(define-fun stepPass_{v} ({params}) Int {body})");
    }
    let _ = writeln!(s);
}

/// Emit a self-contained `QF_LIA` SMT-LIB2 script verifying:
/// 1. VC1 (Inclusion): `x >= 0 ∧ InPhaseRegion(x) => Inv(x)` (`unsat`)
/// 2. VC2 (Inductive Invariance): `x >= 0 ∧ Inv(x) => Inv(stepPass(x))` (`unsat`)
/// 3. VC3 (Safety): `x >= 0 ∧ Inv(x) => x_{stop_var} > 0` (`unsat`)
#[must_use]
pub fn emit_smt2_phase_atlas_region(
    ops: &[CompactOp],
    width: usize,
    stop_var: usize,
    region: &PhaseRegion,
) -> Option<String> {
    let plan = synthesize_region_proof_plan(ops, width, stop_var, region)?;
    let mut s = String::with_capacity(4096);
    let params = (0..width)
        .map(|v| format!("(x{v} Int)"))
        .collect::<Vec<_>>()
        .join(" ");
    let x_vars = (0..width)
        .map(|v| format!("x{v}"))
        .collect::<Vec<_>>()
        .join(" ");
    let nonneg: Vec<String> = (0..width).map(|v| format!("(>= x{v} 0)")).collect();

    let _ = writeln!(
        s,
        "; Auto-generated by Blind PhaseAtlas SMT-LIB2 Exporter (zero-float, QF_LIA)\n\
         ; width: {width} | stop_var: {stop_var} | ops: {}\n\
         (set-logic QF_LIA)\n",
        ops.len()
    );
    emit_smt_transition(&mut s, ops, width);
    let _ = writeln!(
        s,
        "(define-fun InPhaseRegion ({params}) Bool\n  {}\n)\n",
        fmt_smt_past_cone(&region.cone)
    );
    let inv_body = match plan {
        RegionProofPlan::InductiveCone { inv, .. } => fmt_smt_past_cone(&inv),
        RegionProofPlan::BackwardBasinComplement { basin_cones, .. } => {
            let clauses: Vec<String> = basin_cones.iter().map(fmt_smt_past_cone).collect();
            format!("(not {})", smt_join("or", "false", &clauses))
        }
    };
    let _ = writeln!(s, "(define-fun Inv ({params}) Bool\n  {inv_body}\n)\n");

    let decls = |out: &mut String| {
        for v in 0..width {
            let _ = writeln!(out, "(declare-const x{v} Int)");
        }
    };

    let _ = writeln!(s, "; VC1 (Inclusion): InPhaseRegion(x) => Inv(x)\n(push 1)");
    decls(&mut s);
    let mut vc1 = nonneg.clone();
    vc1.push(format!("(InPhaseRegion {x_vars})"));
    vc1.push(format!("(not (Inv {x_vars}))"));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
        smt_join("and", "true", &vc1)
    );

    let _ = writeln!(
        s,
        "; VC2 (Inductive Invariance): Inv(x) => Inv(stepPass(x))\n(push 1)"
    );
    decls(&mut s);
    let next_args: Vec<String> = (0..width)
        .map(|v| format!("(stepPass_{v} {x_vars})"))
        .collect();
    let mut vc2 = nonneg.clone();
    vc2.push(format!("(Inv {x_vars})"));
    vc2.push(format!("(not (Inv {}))", next_args.join(" ")));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)\n",
        smt_join("and", "true", &vc2)
    );

    let _ = writeln!(s, "; VC3 (Safety): Inv(x) => x{stop_var} > 0\n(push 1)");
    decls(&mut s);
    let mut vc3 = nonneg;
    vc3.push(format!("(Inv {x_vars})"));
    vc3.push(format!("(<= x{stop_var} 0)"));
    let _ = writeln!(
        s,
        "(assert {})\n(check-sat) ; expected: unsat\n(pop 1)",
        smt_join("and", "true", &vc3)
    );
    Some(s)
}
