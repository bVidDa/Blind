use super::*;

struct BabEnv<'a> {
    net: &'a QdqNetwork,
    prop: &'a QdqUnsafeProperty,
    remaining: usize,
}

fn build_neuron_child(
    env: &mut BabEnv<'_>,
    box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)],
    cuts: &[LinearCut],
    loc: (usize, usize),
    ov_bounds: (Option<i128>, Option<i128>),
    cut: Option<LinearCut>,
) -> Option<SplitChild> {
    let mut cbox = box_bounds.to_vec();
    let ok = cut
        .as_ref()
        .is_none_or(|c| fbbt_tighten_le(&c.coeffs, c.constant, &mut cbox));
    let tightened: Vec<(usize, i128, i128)> = cbox
        .iter()
        .zip(box_bounds.iter())
        .enumerate()
        .filter(|&(_, (n, o))| n != o)
        .map(|(i, (&(lo, hi), _))| (i, lo, hi))
        .collect();
    let tree = if ok {
        let ov = merge_override(q_overrides, loc.0, loc.1, ov_bounds.0, ov_bounds.1)?;
        let mut next_cuts = cuts.to_vec();
        if let Some(c) = &cut {
            next_cuts.push(c.clone());
        }
        Some(Box::new(build_proof_tree(env, &cbox, &ov, &next_cuts)?))
    } else {
        None
    };
    Some(SplitChild {
        cut,
        tightened,
        tree,
    })
}

fn build_proof_tree(
    env: &mut BabEnv<'_>,
    box_bounds: &[(i128, i128)],
    q_overrides: &[(usize, usize, i128, i128)],
    cuts: &[LinearCut],
) -> Option<ProofTree> {
    if env.remaining == 0 {
        return None;
    }
    env.remaining -= 1;
    let tr = trace_box(env.net, env.prop, box_bounds, q_overrides, cuts);
    if let Some(leaf) = tr.leaf {
        return Some(ProofTree::Leaf(leaf));
    }

    if let Some(sp) = tr.best_split {
        let mut prefix_layers: Vec<Vec<NeuronRec>> = tr.layers[..sp.layer].to_vec();
        prefix_layers.push(tr.layers[sp.layer][..=sp.neuron].to_vec());
        let left_cut = sp
            .threshold
            .checked_mul(sp.q_sym_lo.denom)
            .and_then(|dt| sp.q_sym_lo.constant.checked_sub(dt))
            .map(|constant| LinearCut {
                coeffs: sp.q_sym_lo.coeffs.clone(),
                constant,
            });
        let left = build_neuron_child(
            env,
            box_bounds,
            q_overrides,
            cuts,
            (sp.layer, sp.neuron),
            (None, Some(sp.threshold)),
            left_cut,
        )?;
        let right_lo = sp.threshold + 1;
        let right_cut = sp
            .q_sym_hi
            .coeffs
            .iter()
            .map(|&c| c.checked_neg())
            .collect::<Option<Vec<_>>>()
            .and_then(|coeffs| {
                right_lo
                    .checked_mul(sp.q_sym_hi.denom)
                    .and_then(|dr| dr.checked_sub(sp.q_sym_hi.constant))
                    .map(|constant| LinearCut { coeffs, constant })
            });
        let right = build_neuron_child(
            env,
            box_bounds,
            q_overrides,
            cuts,
            (sp.layer, sp.neuron),
            (Some(right_lo), None),
            right_cut,
        )?;
        return Some(ProofTree::SplitNeuron(Box::new(SplitNeuronInfo {
            layer: sp.layer,
            neuron: sp.neuron,
            threshold: sp.threshold,
            prefix_layers,
            q_sym_lo: sp.q_sym_lo,
            q_sym_hi: sp.q_sym_hi,
            left,
            right,
        })));
    }

    let dim = box_bounds
        .iter()
        .enumerate()
        .filter(|&(_, &(lo, hi))| lo < hi)
        .max_by_key(|&(i, &(lo, hi))| {
            let sens = tr
                .guide_sym
                .as_ref()
                .map_or(1, |g| g.coeffs[i].abs().saturating_add(1));
            (hi - lo).saturating_mul(sens)
        })
        .map(|(i, _)| i)?;
    let (lo, hi) = box_bounds[dim];
    let mid = lo + (hi - lo) / 2;
    let (mut left_box, mut right_box) = (box_bounds.to_vec(), box_bounds.to_vec());
    left_box[dim].1 = mid;
    right_box[dim].0 = mid + 1;
    let left = Box::new(build_proof_tree(env, &left_box, q_overrides, cuts)?);
    let right = Box::new(build_proof_tree(env, &right_box, q_overrides, cuts)?);
    Some(ProofTree::SplitInput {
        dim,
        mid,
        left,
        right,
    })
}

// ---------------------------------------------------------------------------
// Lean 4.36.0 Code Emission
// ---------------------------------------------------------------------------

fn fmt_arg(v: i128) -> String {
    if v < 0 {
        format!("({v})")
    } else {
        v.to_string()
    }
}
fn fmt_linear(bias: i128, coeffs: &[i128], vars: &[String]) -> String {
    let (mut out, mut any) = (String::new(), false);
    if bias != 0 {
        let _ = write!(out, "{bias}");
        any = true;
    }
    for (&c, v) in coeffs.iter().zip(vars.iter()) {
        if c == 0 {
            continue;
        }
        match (any, c) {
            (false, 1) => out.push_str(v),
            (false, -1) => {
                let _ = write!(out, "-{v}");
            }
            (false, _) => {
                let _ = write!(out, "{} * {v}", fmt_arg(c));
            }
            (true, 1) => {
                let _ = write!(out, " + {v}");
            }
            (true, -1) => {
                let _ = write!(out, " - {v}");
            }
            (true, c) if c > 0 => {
                let _ = write!(out, " + {c} * {v}");
            }
            (true, c) => {
                let _ = write!(out, " - {} * {v}", c.unsigned_abs());
            }
        }
        any = true;
    }
    if !any {
        out.push('0');
    }
    out
}
fn fmt_sym_le(sym: &SymBound, var: &str, x_vars: &[String], is_lower: bool) -> String {
    let lhs = if sym.denom == 1 {
        var.to_string()
    } else {
        format!("{} * {var}", sym.denom)
    };
    let rhs = fmt_linear(sym.constant, &sym.coeffs, x_vars);
    if is_lower {
        format!("{rhs} ≤ {lhs}")
    } else {
        format!("{lhs} ≤ {rhs}")
    }
}
fn layer_prev_vars(l: usize, n_in: usize, prev_dim: usize) -> Vec<String> {
    if l == 0 {
        (0..n_in).map(|i| format!("x{i}")).collect()
    } else {
        (0..prev_dim).map(|j| format!("l{}.y{j}", l - 1)).collect()
    }
}
fn neuron_acc_expr(net: &QdqNetwork, l: usize, o: usize) -> String {
    let layer = &net.layers[l];
    let prev_dim = if l == 0 {
        net.input_dim()
    } else {
        net.layers[l - 1].out_dim()
    };
    let pvars = layer_prev_vars(l, net.input_dim(), prev_dim);
    let coeffs: Vec<i128> = layer.weights[o].iter().map(|&w| w as i128).collect();
    fmt_linear(layer.bias[o] as i128, &coeffs, &pvars)
}

fn emit_network_defs(s: &mut String, net: &QdqNetwork) {
    let n_in = net.input_dim();
    let x_vars: Vec<String> = (0..n_in).map(|i| format!("x{i}")).collect();
    for (l, layer) in net.layers.iter().enumerate() {
        let _ = writeln!(s, "structure Layer{l}Out where");
        for o in 0..layer.out_dim() {
            let _ = writeln!(s, "  y{o} : Int");
        }
        let prev_dim = if l == 0 {
            n_in
        } else {
            net.layers[l - 1].out_dim()
        };
        let params: Vec<String> = if l == 0 {
            x_vars.clone()
        } else {
            (0..prev_dim).map(|j| format!("h{j}")).collect()
        };
        let _ = writeln!(
            s,
            "\ndef evalLayer{l} ({} : Int) : Layer{l}Out :=",
            params.join(" ")
        );
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (
            fmt_arg(layer.clamp_min as i128),
            fmt_arg(layer.clamp_max as i128),
        );
        for (o, row) in layer.weights.iter().enumerate() {
            let coeffs: Vec<i128> = row.iter().map(|&w| w as i128).collect();
            let acc = fmt_linear(layer.bias[o] as i128, &coeffs, &params);
            let q = format!(
                "qdqShift ({acc}) {} {}",
                fmt_arg(round_off),
                fmt_arg(d_shift)
            );
            let r = if layer.apply_relu {
                format!("qdqRelu ({q})")
            } else {
                q
            };
            let (pre, suf) = (
                if o == 0 { "  { " } else { "  , " },
                if o + 1 == layer.out_dim() { " }" } else { "" },
            );
            let _ = writeln!(s, "{pre}y{o} := qdqClamp ({r}) {cmin} {cmax}{suf}");
        }
        s.push('\n');
    }
    let last_l = net.layers.len() - 1;
    let _ = writeln!(
        s,
        "def evalNet ({} : Int) : Layer{last_l}Out :=",
        x_vars.join(" ")
    );
    for l in 0..net.layers.len() {
        let args = if l == 0 {
            x_vars.join(" ")
        } else {
            (0..net.layers[l - 1].out_dim())
                .map(|j| format!("l{}.y{j}", l - 1))
                .collect::<Vec<_>>()
                .join(" ")
        };
        if l + 1 < net.layers.len() {
            let _ = writeln!(s, "  let l{l} := evalLayer{l} {args}");
        } else {
            let _ = writeln!(s, "  evalLayer{l} {args}\n");
        }
    }
}

struct EmitCtx<'a> {
    net: &'a QdqNetwork,
    x_vars: Vec<String>,
    scope_id: usize,
}
impl<'a> EmitCtx<'a> {
    fn next_id(&mut self) -> usize {
        self.scope_id += 1;
        self.scope_id
    }
}

fn emit_ibp_neuron(
    s: &mut String,
    ctx: &EmitCtx<'_>,
    loc: (usize, usize),
    rec: &NeuronRec,
    pad: &str,
    tag: usize,
    is_empty: bool,
) {
    let (l, o) = loc;
    let layer = &ctx.net.layers[l];
    let acc = neuron_acc_expr(ctx.net, l, o);
    let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
    let (qrl, qrh) = (
        shift_qdq(rec.acc_lo, layer.shift, layer.round_half_up),
        shift_qdq(rec.acc_hi, layer.shift, layer.round_half_up),
    );
    if is_empty {
        let _ = writeln!(
            s,
            "{pad}have hacc : {} ≤ ({acc}) ∧ ({acc}) ≤ {} := by omega",
            rec.acc_lo, rec.acc_hi
        );
        let _ = writeln!(s, "{pad}have hq := qdqShift_bounds_const ({acc}) {} {} {} {} {} {} (by decide) hacc.1 hacc.2 (by decide) (by decide)",
            fmt_arg(round_off), fmt_arg(d_shift), fmt_arg(rec.acc_lo), fmt_arg(rec.acc_hi), fmt_arg(qrl), fmt_arg(qrh));
        let _ = writeln!(s, "{pad}rw [hq_{l}_{o}] at hq; omega");
        return;
    }
    let _ = writeln!(
        s,
        "{pad}have hyb{tag}_{l}_{o} : {} ≤ l{l}.y{o} ∧ l{l}.y{o} ≤ {} := by",
        rec.y_lo, rec.y_hi
    );
    let _ = writeln!(
        s,
        "{pad}  have hacc : {} ≤ ({acc}) ∧ ({acc}) ≤ {} := by omega",
        rec.acc_lo, rec.acc_hi
    );
    let _ = writeln!(s, "{pad}  have hq0 := qdqShift_bounds_const ({acc}) {} {} {} {} {} {} (by decide) hacc.1 hacc.2 (by decide) (by decide)",
        fmt_arg(round_off), fmt_arg(d_shift), fmt_arg(rec.acc_lo), fmt_arg(rec.acc_hi), fmt_arg(qrl), fmt_arg(qrh));
    let _ = writeln!(s, "{pad}  rw [hq_{l}_{o}] at hq0");
    let _ = writeln!(
        s,
        "{pad}  have hq : {} ≤ q_{l}_{o} ∧ q_{l}_{o} ≤ {} := by omega",
        rec.q_lo, rec.q_hi
    );
    let r_var = if layer.apply_relu {
        let _ = writeln!(s, "{pad}  have hr := relu_bounds_const q_{l}_{o} {} {} {} {} hq.1 hq.2 (by decide) (by decide)",
            fmt_arg(rec.q_lo), fmt_arg(rec.q_hi), fmt_arg(rec.r_lo), fmt_arg(rec.r_hi));
        format!("(qdqRelu q_{l}_{o})")
    } else {
        let _ = writeln!(s, "{pad}  have hr := hq");
        format!("q_{l}_{o}")
    };
    let _ = writeln!(s, "{pad}  have hc := clamp_bounds_const {r_var} {} {} {} {} {} {} hr.1 hr.2 (by decide) (by decide) (by decide)",
        fmt_arg(rec.r_lo), fmt_arg(rec.r_hi), fmt_arg(layer.clamp_min as i128), fmt_arg(layer.clamp_max as i128),
        fmt_arg(rec.y_lo), fmt_arg(rec.y_hi));
    let _ = writeln!(s, "{pad}  rw [hy_{l}_{o}]; exact hc");
}

fn emit_sym_neuron(
    s: &mut String,
    ctx: &EmitCtx<'_>,
    loc: (usize, usize),
    rec: &NeuronRec,
    pad: &str,
    tag: usize,
    is_empty: bool,
) {
    let (l, o) = loc;
    let layer = &ctx.net.layers[l];
    let acc = neuron_acc_expr(ctx.net, l, o);
    let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
    let (cmin, cmax) = (layer.clamp_min as i128, layer.clamp_max as i128);
    let (y_var, q_var) = (format!("l{l}.y{o}"), format!("q_{l}_{o}"));
    let emit_body = |s: &mut String, ip: &str, close_false: bool| {
        let _ = writeln!(
            s,
            "{ip}have hqlin := qdqShift_linear ({acc}) {} {} (by decide)",
            fmt_arg(round_off),
            fmt_arg(d_shift)
        );
        let _ = writeln!(s, "{ip}rw [hq_{l}_{o}] at hqlin");
        if rec.acc_lo > rec.acc_hi || rec.q_lo > rec.q_hi {
            let _ = writeln!(s, "{ip}omega");
            return;
        }
        let _ = writeln!(
            s,
            "{ip}have hq_b : {} ≤ {q_var} ∧ {q_var} ≤ {} := by omega",
            rec.q_lo, rec.q_hi
        );
        let r_expr = match rec.relu_mode {
            ReluMode::None => q_var.clone(),
            ReluMode::Active => {
                let _ = writeln!(s, "{ip}have hr_eq := relu_eq_of_nonneg {q_var} (by omega)");
                format!("(qdqRelu {q_var})")
            }
            ReluMode::Inactive => {
                let _ = writeln!(
                    s,
                    "{ip}have hr_eq := relu_eq_zero_of_nonpos {q_var} (by omega)"
                );
                format!("(qdqRelu {q_var})")
            }
            ReluMode::Unstable { q_lo, q_hi } => {
                let _ = writeln!(s, "{ip}have hr_tri := relu_triangle {q_var} {} {} hq_b.1 hq_b.2 (by decide) (by decide)", fmt_arg(q_lo), fmt_arg(q_hi));
                format!("(qdqRelu {q_var})")
            }
        };
        let _ = writeln!(
            s,
            "{ip}have hr_b : {} ≤ {r_expr} ∧ {r_expr} ≤ {} := by omega",
            rec.r_lo, rec.r_hi
        );
        match rec.clamp_mode {
            ClampMode::Min => {
                let _ = writeln!(
                    s,
                    "{ip}have hc_eq := clamp_eq_min {r_expr} {} {} (by omega) (by decide)",
                    fmt_arg(cmin),
                    fmt_arg(cmax)
                );
            }
            ClampMode::Max => {
                let _ = writeln!(
                    s,
                    "{ip}have hc_eq := clamp_eq_max {r_expr} {} {} (by omega) (by decide)",
                    fmt_arg(cmin),
                    fmt_arg(cmax)
                );
            }
            ClampMode::InRange => {
                let _ = writeln!(
                    s,
                    "{ip}have hc_eq := clamp_eq_of_in_range {r_expr} {} {} (by omega) (by omega)",
                    fmt_arg(cmin),
                    fmt_arg(cmax)
                );
            }
            ClampMode::LowSecant { r_lo, r_hi } => {
                let _ = writeln!(s, "{ip}have hc_sec := clamp_low_secant {r_expr} {} {} {} {} hr_b.1 hr_b.2 (by decide) (by decide) (by decide)",
                    fmt_arg(r_lo), fmt_arg(r_hi), fmt_arg(cmin), fmt_arg(cmax));
            }
            ClampMode::HighSecant { r_lo, r_hi } => {
                let _ = writeln!(s, "{ip}have hc_sec := clamp_high_secant {r_expr} {} {} {} {} hr_b.1 hr_b.2 (by decide) (by decide) (by decide)",
                    fmt_arg(r_lo), fmt_arg(r_hi), fmt_arg(cmin), fmt_arg(cmax));
            }
            ClampMode::Both => {
                let _ = writeln!(s, "{ip}have hc_b := clamp_bounds_const {r_expr} {} {} {} {} {} {} hr_b.1 hr_b.2 (by decide) (by decide) (by decide)",
                    fmt_arg(rec.r_lo), fmt_arg(rec.r_hi), fmt_arg(cmin), fmt_arg(cmax), fmt_arg(cmin), fmt_arg(cmax));
            }
        }
        let _ = writeln!(s, "{ip}rw [hy_{l}_{o}]");
        if close_false {
            let _ = writeln!(s, "{ip}omega");
        } else {
            let _ = writeln!(s, "{ip}refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩");
        }
    };
    if is_empty {
        emit_body(s, pad, true);
        return;
    }
    let slo = fmt_sym_le(&rec.y_sym_lo, &y_var, &ctx.x_vars, true);
    let shi = fmt_sym_le(&rec.y_sym_hi, &y_var, &ctx.x_vars, false);
    let _ = writeln!(
        s,
        "{pad}have hys{tag}_{l}_{o} : ({} ≤ {y_var} ∧ {y_var} ≤ {}) ∧ ({slo}) ∧ ({shi}) := by",
        rec.y_lo, rec.y_hi
    );
    emit_body(s, &format!("{pad}  "), false);
}

fn emit_child_branch(
    s: &mut String,
    ctx: &mut EmitCtx<'_>,
    child: &SplitChild,
    side: char,
    sid: usize,
    sub: &str,
) {
    if let Some(cut) = &child.cut {
        let _ = writeln!(
            s,
            "{sub}have hcut{side}_{sid} : {} ≤ 0 := by omega",
            fmt_linear(cut.constant, &cut.coeffs, &ctx.x_vars)
        );
    }
    for &(dim, lo, hi) in &child.tightened {
        let _ = writeln!(
            s,
            "{sub}have htb{side}_{sid}_{dim} : {lo} ≤ x{dim} ∧ x{dim} ≤ {hi} := by omega"
        );
    }
    match &child.tree {
        Some(t) => emit_proof_tree(s, ctx, t, sub),
        None => {
            let _ = writeln!(s, "{sub}omega");
        }
    }
}

fn emit_proof_tree(s: &mut String, ctx: &mut EmitCtx<'_>, tree: &ProofTree, pad: &str) {
    match tree {
        ProofTree::Leaf(leaf) => {
            let tag = ctx.next_id();
            for (l, recs) in leaf.layers.iter().enumerate() {
                for (o, rec) in recs.iter().enumerate() {
                    let is_empty = matches!(leaf.reason, PruneReason::EmptyNeuron { layer, neuron } if layer == l && neuron == o);
                    if leaf.ibp_only {
                        emit_ibp_neuron(s, ctx, (l, o), rec, pad, tag, is_empty);
                    } else {
                        emit_sym_neuron(s, ctx, (l, o), rec, pad, tag, is_empty);
                    }
                    if is_empty {
                        return;
                    }
                }
            }
            let _ = writeln!(s, "{pad}omega");
        }
        ProofTree::SplitInput {
            dim,
            mid,
            left,
            right,
        } => {
            let sid = ctx.next_id();
            let sub = format!("{pad}  ");
            let _ = writeln!(s, "{pad}by_cases hsp_{sid} : x{dim} ≤ {mid}\n{pad}·");
            emit_proof_tree(s, ctx, left, &sub);
            let _ = writeln!(
                s,
                "{pad}· have hsp_{sid}' : {} ≤ x{dim} := by omega",
                mid + 1
            );
            emit_proof_tree(s, ctx, right, &sub);
        }
        ProofTree::SplitNeuron(info) => {
            let sid = ctx.next_id();
            let need_sym = info.left.tree.is_none()
                || info.right.tree.is_none()
                || !info.left.tightened.is_empty()
                || !info.right.tightened.is_empty()
                || info.left.cut.is_some()
                || info.right.cut.is_some();
            if need_sym {
                let ptag = ctx.next_id();
                for (l, recs) in info.prefix_layers.iter().enumerate() {
                    for (o, rec) in recs.iter().enumerate() {
                        if l == info.layer && o == info.neuron {
                            let layer = &ctx.net.layers[l];
                            let acc = neuron_acc_expr(ctx.net, l, o);
                            let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
                            let q_var = format!("q_{l}_{o}");
                            let qlo = fmt_sym_le(&info.q_sym_lo, &q_var, &ctx.x_vars, true);
                            let qhi = fmt_sym_le(&info.q_sym_hi, &q_var, &ctx.x_vars, false);
                            let _ = writeln!(s, "{pad}have hqpre_{sid} : ({qlo}) ∧ ({qhi}) := by");
                            let _ = writeln!(
                                s,
                                "{pad}  have hqlin := qdqShift_linear ({acc}) {} {} (by decide)",
                                fmt_arg(round_off),
                                fmt_arg(d_shift)
                            );
                            let _ = writeln!(
                                s,
                                "{pad}  rw [hq_{l}_{o}] at hqlin; exact ⟨by omega, by omega⟩"
                            );
                        } else {
                            emit_sym_neuron(s, ctx, (l, o), rec, pad, ptag, false);
                        }
                    }
                }
            }
            let sub = format!("{pad}  ");
            let _ = writeln!(
                s,
                "{pad}by_cases hsp_{sid} : q_{}_{} ≤ {}\n{pad}·",
                info.layer, info.neuron, info.threshold
            );
            emit_child_branch(s, ctx, &info.left, 'L', sid, &sub);
            let _ = writeln!(
                s,
                "{pad}· have hsp_{sid}' : {} ≤ q_{}_{} := by omega",
                info.threshold + 1,
                info.layer,
                info.neuron
            );
            emit_child_branch(s, ctx, &info.right, 'R', sid, &sub);
        }
    }
}

fn fmt_right_conj(parts: &[String]) -> String {
    match parts.len() {
        0 => "True".into(),
        1 => parts[0].clone(),
        _ => {
            let mut acc = parts.last().unwrap().clone();
            for p in parts[..parts.len() - 1].iter().rev() {
                acc = format!("({p}) ∧ ({acc})");
            }
            acc
        }
    }
}

/// Export a standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 safety certificate
/// (`namespace BlindQdq ... end BlindQdq`) for a verified signed `INT8 QDQ` network.
///
/// Returns `None` unless [`verify_qdq_int8`] strictly proves `Safe` within `max_splits`.
#[must_use]
pub fn export_qdq_lean4(
    net: &QdqNetwork,
    unsafe_prop: &QdqUnsafeProperty,
    max_splits: usize,
) -> Option<String> {
    if net.validate().is_err()
        || net.layers.is_empty()
        || unsafe_prop.clauses.is_empty()
        || unsafe_prop
            .clauses
            .iter()
            .any(|c| c.coeffs.len() != net.output_dim())
    {
        return None;
    }
    if !matches!(
        verify_qdq_int8(net, unsafe_prop, max_splits),
        QdqVerdict::Safe { .. }
    ) {
        return None;
    }
    let root_box: Vec<(i128, i128)> = net
        .input_bounds
        .iter()
        .map(|&(lo, hi)| (lo as i128, hi as i128))
        .collect();
    let mut env = BabEnv {
        net,
        prop: unsafe_prop,
        remaining: max_splits.max(1).saturating_mul(4),
    };
    let tree = build_proof_tree(&mut env, &root_box, &[], &[])?;
    let (n_in, x_vars) = (
        net.input_dim(),
        (0..net.input_dim())
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>(),
    );
    let mut s = String::with_capacity(8192);
    s.push_str(LEAN4_PRELUDE);
    emit_network_defs(&mut s, net);
    let bound_parts: Vec<String> = net
        .input_bounds
        .iter()
        .enumerate()
        .map(|(i, &(lo, hi))| format!("{lo} ≤ x{i} ∧ x{i} ≤ {hi}"))
        .collect();
    let out_vars: Vec<String> = (0..net.output_dim())
        .map(|o| format!("(evalNet {}).y{o}", x_vars.join(" ")))
        .collect();
    let clause_parts: Vec<String> = unsafe_prop
        .clauses
        .iter()
        .map(|c| {
            let coeffs: Vec<i128> = c.coeffs.iter().map(|&w| w as i128).collect();
            format!("{} ≤ {}", fmt_linear(0, &coeffs, &out_vars), c.rhs)
        })
        .collect();
    let _ = writeln!(
        s,
        "theorem qdq_safe ({} : Int)\n    (hb : {}) :\n    ¬({}) := by",
        x_vars.join(" "),
        fmt_right_conj(&bound_parts),
        fmt_right_conj(&clause_parts)
    );
    if n_in == 1 {
        let _ = writeln!(s, "  rcases hb with ⟨hx0_lo, hx0_hi⟩");
    } else {
        let _ = writeln!(
            s,
            "  rcases hb with ⟨{}⟩",
            (0..n_in)
                .map(|i| format!("⟨hx{i}_lo, hx{i}_hi⟩"))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    let hc_names: Vec<String> = (0..unsafe_prop.clauses.len())
        .map(|i| format!("hc{i}"))
        .collect();
    if hc_names.len() == 1 {
        let _ = writeln!(s, "  intro hc0");
    } else {
        let _ = writeln!(
            s,
            "  intro h_prop\n  rcases h_prop with ⟨{}⟩",
            hc_names.join(", ")
        );
    }
    let hc_list = hc_names.join(" ");
    let _ = writeln!(s, "  dsimp only [evalNet] at {hc_list}");
    for l in 0..net.layers.len() {
        let args = if l == 0 {
            x_vars.join(" ")
        } else {
            (0..net.layers[l - 1].out_dim())
                .map(|j| format!("l{}.y{j}", l - 1))
                .collect::<Vec<_>>()
                .join(" ")
        };
        let _ = writeln!(
            s,
            "  generalize hl{l} : evalLayer{l} {args} = l{l} at {hc_list}"
        );
    }
    for (l, layer) in net.layers.iter().enumerate() {
        let (d_shift, round_off) = (1i128 << layer.shift, layer.round_offset());
        let (cmin, cmax) = (
            fmt_arg(layer.clamp_min as i128),
            fmt_arg(layer.clamp_max as i128),
        );
        for o in 0..layer.out_dim() {
            let acc = neuron_acc_expr(net, l, o);
            let q = format!(
                "qdqShift ({acc}) {} {}",
                fmt_arg(round_off),
                fmt_arg(d_shift)
            );
            let r = if layer.apply_relu {
                format!("qdqRelu ({q})")
            } else {
                q.clone()
            };
            let _ = writeln!(s, "  have hy_{l}_{o} : l{l}.y{o} = qdqClamp ({r}) {cmin} {cmax} := by rw [← hl{l}]; rfl\n  generalize hq_{l}_{o} : {q} = q_{l}_{o} at hy_{l}_{o}");
        }
    }
    let mut ctx = EmitCtx {
        net,
        x_vars,
        scope_id: 0,
    };
    emit_proof_tree(&mut s, &mut ctx, &tree, "  ");
    s.push_str("\nend BlindQdq\n");
    Some(s)
}
