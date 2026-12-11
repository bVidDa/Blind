use super::*;

fn fmt_smt_int(v: i128) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

fn fmt_smt_sum(terms: &[String]) -> String {
    match terms.len() {
        0 => "0".into(),
        1 => terms[0].clone(),
        _ => format!("(+ {})", terms.join(" ")),
    }
}

fn fmt_smt_term(coeff: i64, var: &str) -> String {
    match coeff {
        1 => var.to_string(),
        -1 => format!("(- {var})"),
        c => format!("(* {} {var})", fmt_smt_int(c as i128)),
    }
}

/// Export an exact pure `(set-logic QF_LIA)` SMT-LIB2 script encoding `net` and `unsafe_prop`.
#[must_use]
pub fn export_qdq_smt2(net: &QdqNetwork, unsafe_prop: &QdqUnsafeProperty) -> String {
    let mut s = String::from(
        "; Blind Wave 47 Exact Zero-Float Signed INT8 QDQ Verification Query\n(set-logic QF_LIA)\n",
    );
    let mut prev_vars = Vec::with_capacity(net.input_bounds.len());
    for (i, &(lo, hi)) in net.input_bounds.iter().enumerate() {
        let v = format!("x_{i}");
        let _ = writeln!(s, "(declare-const {v} Int)");
        let _ = writeln!(
            s,
            "(assert (and (>= {v} {}) (<= {v} {})))",
            fmt_smt_int(lo as i128),
            fmt_smt_int(hi as i128)
        );
        prev_vars.push(v);
    }

    for (l, layer) in net.layers.iter().enumerate() {
        let mut next_vars = Vec::with_capacity(layer.weights.len());
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (
            fmt_smt_int(layer.clamp_min as i128),
            fmt_smt_int(layer.clamp_max as i128),
        );
        for (o, row) in layer.weights.iter().enumerate() {
            let (acc_v, q_v, r_v, y_v) = (
                format!("acc_{l}_{o}"),
                format!("q_{l}_{o}"),
                format!("r_{l}_{o}"),
                format!("y_{l}_{o}"),
            );
            let mut terms = Vec::new();
            if layer.bias[o] != 0 {
                terms.push(fmt_smt_int(layer.bias[o] as i128));
            }
            for (&w, pv) in row.iter().zip(prev_vars.iter()) {
                if w != 0 {
                    terms.push(fmt_smt_term(w, pv));
                }
            }
            let _ = writeln!(s, "(declare-const {acc_v} Int)");
            let _ = writeln!(s, "(assert (= {acc_v} {}))", fmt_smt_sum(&terms));
            let _ = writeln!(s, "(declare-const {q_v} Int)");
            if layer.shift == 0 {
                let _ = writeln!(s, "(assert (= {q_v} {acc_v}))");
            } else if round_off == 0 {
                let _ = writeln!(
                    s,
                    "(assert (= {q_v} (div {acc_v} {})))",
                    fmt_smt_int(d_shift)
                );
            } else {
                let _ = writeln!(
                    s,
                    "(assert (= {q_v} (div (+ {acc_v} {}) {})))",
                    fmt_smt_int(round_off),
                    fmt_smt_int(d_shift)
                );
            }
            let _ = writeln!(s, "(declare-const {r_v} Int)");
            if layer.apply_relu {
                let _ = writeln!(s, "(assert (= {r_v} (ite (< {q_v} 0) 0 {q_v})))");
            } else {
                let _ = writeln!(s, "(assert (= {r_v} {q_v}))");
            }
            let _ = writeln!(s, "(declare-const {y_v} Int)");
            let _ = writeln!(
                s,
                "(assert (= {y_v} (ite (< {r_v} {cmin}) {cmin} (ite (> {r_v} {cmax}) {cmax} {r_v}))))"
            );
            next_vars.push(y_v);
        }
        prev_vars = next_vars;
    }

    for clause in &unsafe_prop.clauses {
        let terms: Vec<String> = clause
            .coeffs
            .iter()
            .zip(prev_vars.iter())
            .filter(|&(&c, _)| c != 0)
            .map(|(&c, yv)| fmt_smt_term(c, yv))
            .collect();
        let _ = writeln!(
            s,
            "(assert (<= {} {}))",
            fmt_smt_sum(&terms),
            fmt_smt_int(clause.rhs as i128)
        );
    }
    s.push_str("(check-sat)\n");
    s
}
