use super::*;

pub(super) struct CompInfo {
    in_comp_var: Vec<bool>,
    pub(super) ro_guards: Vec<usize>,
    pub(super) never_src_mask: u8,
}

pub(super) fn analyze_component(
    ops: &[CompactOp],
    width: usize,
    sv: usize,
    core: &[usize],
) -> CompInfo {
    let mut p: Vec<usize> = (0..width).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    for op in ops {
        let mut first = None;
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            if let Some(f) = first {
                let (rf, rv) = (find(&mut p, f), find(&mut p, v as usize));
                if rf != rv {
                    p[rv] = rf;
                }
            } else {
                first = Some(v as usize);
            }
        }
    }
    let rsv = find(&mut p, sv);
    let in_comp_var: Vec<bool> = (0..width).map(|v| find(&mut p, v) == rsv).collect();
    let (mut is_g, mut is_rw, mut is_src) =
        (vec![false; width], vec![false; width], vec![false; width]);
    for op in ops {
        if !op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
            .any(|&v| in_comp_var[v as usize])
        {
            continue;
        }
        for &g in op.guard_slice() {
            is_g[g as usize] = true;
        }
        for &v in op.src_slice() {
            is_src[v as usize] = true;
            is_rw[v as usize] = true;
        }
        for &v in op.target_slice() {
            is_rw[v as usize] = true;
        }
    }
    let ro_guards = (0..width)
        .filter(|&v| in_comp_var[v] && is_g[v] && !is_rw[v])
        .collect();
    let never_src_mask =
        core.iter().enumerate().take(8).fold(
            0u8,
            |m, (ci, &v)| if !is_src[v] { m | (1 << ci) } else { m },
        );
    CompInfo {
        in_comp_var,
        ro_guards,
        never_src_mask,
    }
}

pub(super) fn ro_clauses(initial: &[Nat], ro: &[usize]) -> Vec<String> {
    ro.iter()
        .map(|&g| {
            if initial[g].is_zero() {
                format!("(= x{g} 0)")
            } else {
                format!("(> x{g} 0)")
            }
        })
        .collect()
}

pub(super) fn cone_clauses(
    core: &[usize],
    zm: u8,
    pm: u8,
    ineqs: &[(Vec<i64>, bool)],
) -> Vec<String> {
    let mut cl = Vec::new();
    for (ci, &v) in core.iter().enumerate() {
        if (zm >> ci) & 1 != 0 {
            cl.push(format!("(= x{v} 0)"));
        }
        if (pm >> ci) & 1 != 0 {
            cl.push(format!("(> x{v} 0)"));
        }
    }
    for (coeffs, strict) in ineqs {
        let terms: Vec<(usize, i64)> = core.iter().zip(coeffs).map(|(&v, &c)| (v, c)).collect();
        cl.push(format!(
            "({} {} 0)",
            if *strict { ">" } else { ">=" },
            fmt_linexpr(&terms)
        ));
    }
    cl
}

pub(super) fn lat_mask_for(core: &[usize], never_src: u8, st: &[Nat]) -> u8 {
    core.iter().enumerate().take(8).fold(0u8, |m, (ci, &v)| {
        if ((never_src >> ci) & 1) != 0 && !st[v].is_zero() {
            m | (1 << ci)
        } else {
            m
        }
    })
}

pub(super) fn profile_formula(core: &[usize], st: &[Nat], lat: u8) -> String {
    fmt_and(
        &core
            .iter()
            .enumerate()
            .map(|(ci, &v)| {
                if (lat >> ci) & 1 != 0 {
                    format!("(> x{v} 0)")
                } else {
                    format!("(= x{v} {})", st[v].to_decimal_string())
                }
            })
            .collect::<Vec<_>>(),
    )
}

fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}

pub(super) fn ray_formula_ex(
    ops: &[CompactOp],
    core: &[usize],
    never_src: u8,
    base: &[Nat],
    q: &Nat,
) -> (String, Vec<Nat>, Option<String>) {
    let lat = lat_mask_for(core, never_src, base);
    if q.is_zero() {
        return (profile_formula(core, base, lat), base.to_vec(), None);
    }
    let s1 = step_seq(ops, base, 1).pop().unwrap();
    let deltas: Vec<SignedInt> = core
        .iter()
        .map(|&v| SignedInt::from_nat(&s1[v]).sub_ref(&SignedInt::from_nat(&base[v])))
        .collect();
    let (qs, mut s_exit) = (SignedInt::from_nat(q), base.to_vec());
    for (ci, &v) in core.iter().enumerate() {
        s_exit[v] = SignedInt::from_nat(&base[v])
            .add_ref(&qs.mul_ref(&deltas[ci]))
            .to_nat()
            .unwrap_or(Nat::ZERO);
    }
    let p_ci = (0..core.len())
        .find(|&ci| ((lat >> ci) & 1) == 0 && deltas[ci].is_negative())
        .or_else(|| (0..core.len()).find(|&ci| ((lat >> ci) & 1) == 0 && !deltas[ci].is_zero()));
    let Some(p_ci) = p_ci else {
        return (profile_formula(core, base, lat), s_exit, None);
    };
    let (pv, pd) = (core[p_ci], &deltas[p_ci]);
    let d0 = if pd.is_negative() {
        pd.neg_ref().to_nat().unwrap()
    } else {
        pd.to_nat().unwrap()
    };
    let (d0_str, base_pv, exit_pv) = (
        d0.to_decimal_string(),
        base[pv].to_decimal_string(),
        s_exit[pv].to_decimal_string(),
    );
    let exit_cond = Some(format!("(= x{pv} {exit_pv})"));
    let (lo_pv, hi_pv, step_diff) = if pd.is_negative() {
        (exit_pv, base_pv.clone(), format!("(- {base_pv} x{pv})"))
    } else {
        (base_pv.clone(), exit_pv, format!("(- x{pv} {base_pv})"))
    };
    let mut cl = vec![format!("(>= x{pv} {lo_pv})"), format!("(<= x{pv} {hi_pv})")];
    if d0 > Nat::ONE {
        cl.push(format!("(= (mod {step_diff} {d0_str}) 0)"));
    }
    for (ci, &v) in core.iter().enumerate() {
        if ci == p_ci {
            continue;
        }
        if (lat >> ci) & 1 != 0 {
            cl.push(format!("(> x{v} 0)"));
        } else if deltas[ci].is_zero() {
            cl.push(format!("(= x{v} {})", base[v].to_decimal_string()));
        } else {
            let bv = base[v].to_decimal_string();
            let mag = if deltas[ci].is_negative() {
                deltas[ci].neg_ref().to_nat().unwrap()
            } else {
                deltas[ci].to_nat().unwrap()
            };
            let g = gcd_nat(d0.clone(), mag.clone());
            let (d0_r, m_r) = (d0.div_rem(&g).0, mag.div_rem(&g).0);
            let lhs = if d0_r == Nat::ONE {
                format!("(- x{v} {bv})")
            } else {
                format!("(* {} (- x{v} {bv}))", d0_r.to_decimal_string())
            };
            let rhs = if m_r == Nat::ONE {
                if deltas[ci].is_negative() {
                    format!("(- {step_diff})")
                } else {
                    step_diff.clone()
                }
            } else {
                let sr = if deltas[ci].is_negative() {
                    SignedInt::from_nat(&m_r).neg_ref()
                } else {
                    SignedInt::from_nat(&m_r)
                };
                format!("(* {} {step_diff})", fmt_signed(&sr))
            };
            cl.push(format!("(= {lhs} {rhs})"));
        }
    }
    (fmt_and(&cl), s_exit, exit_cond)
}

pub(super) fn compute_exit_steps(
    core: &[usize],
    pm: u8,
    ineqs: &[(Vec<i64>, bool)],
    base: &[Nat],
    deltas: &[SignedInt],
) -> Nat {
    let mut best: Option<Nat> = None;
    let mut consider = |v0: &Nat, step: &SignedInt, strict: bool| {
        if !step.is_negative() {
            return;
        }
        let num = if strict {
            v0.sub_u64_checked(1).unwrap_or(Nat::ZERO)
        } else {
            v0.clone()
        };
        let q = num.div_rem(&step.neg_ref().to_nat().unwrap()).0.add_u64(1);
        best = Some(
            best.take()
                .map_or_else(|| q.clone(), |p| p.min_ref(&q).clone()),
        );
    };
    for (i, &v) in core.iter().enumerate() {
        consider(&base[v], &deltas[i], (pm >> i) & 1 != 0);
    }
    for (coeffs, strict) in ineqs {
        let (mut vs, mut ss) = (SignedInt::ZERO, SignedInt::ZERO);
        for (i, &c) in coeffs.iter().enumerate().filter(|&(_, &c)| c != 0) {
            let cs = SignedInt::from_i64(c);
            vs = vs.add_ref(&cs.mul_ref(&SignedInt::from_nat(&base[core[i]])));
            ss = ss.add_ref(&cs.mul_ref(&deltas[i]));
        }
        if let Some(v0) = vs.to_nat() {
            consider(&v0, &ss, *strict);
        }
    }
    best.unwrap_or(Nat::ZERO)
}

pub(super) fn build_euclidean_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    euc: &EuclideanNeverCert,
) -> SmtInvariantSpec {
    let (tr, core) = (euc.transient_steps as usize, &euc.descent.core_vars);
    let comp = analyze_component(ops, width, sv, core);
    let s0 = step_seq(ops, initial, tr).pop().unwrap();
    let q1 = Nat::from_decimal_str(&euc.descent_steps).unwrap_or(Nat::ZERO);
    let (r1_form, s_exit, _) = ray_formula_ex(ops, core, comp.never_src_mask, &s0, &q1);
    let mut disjuncts = vec![r1_form];
    let EuclideanTerminalKind::Periodic { post_steps, period } = euc.terminal else {
        unreachable!()
    };
    let (ps, per) = (post_steps as usize, period as usize);
    let post_st = step_seq(ops, &s_exit, ps);
    for st in post_st.iter().skip(1).take(ps.saturating_sub(1)) {
        disjuncts.push(profile_formula(
            core,
            st,
            lat_mask_for(core, comp.never_src_mask, st),
        ));
    }
    let anchor = post_st.last().unwrap();
    let lat_a = lat_mask_for(core, comp.never_src_mask, anchor);
    for st in step_seq(ops, anchor, per).iter().take(per) {
        disjuncts.push(profile_formula(core, st, lat_a));
    }
    let mut outer = ro_clauses(initial, &comp.ro_guards);
    if !core.contains(&sv) {
        outer.push(format!("(> x{sv} 0)"));
    }
    outer.push(fmt_or(&disjuncts));
    SmtInvariantSpec {
        axiom_label: format!(
            "EuclideanDivisibility(transient={tr}, q={}, terminal={:?})",
            euc.descent_steps, euc.terminal
        ),
        prefix_steps: tr,
        stride: 1,
        inv_body: fmt_and(&outer),
        extra_defs: Vec::new(),
    }
}

pub(super) fn build_geometric_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    geo: &GeometricNeverCert,
) -> SmtInvariantSpec {
    let sat_steps = geo.saturation_steps as usize;
    let s_sat = step_seq(ops, initial, sat_steps).pop().unwrap();
    match &geo.terminal {
        SaturatedTerminalCert::AffineDrift {
            core_vars,
            zero_mask,
            pos_mask,
            ineqs,
            period,
        } => {
            let (per, comp) = (
                *period as usize,
                analyze_component(ops, width, sv, core_vars),
            );
            let mut cl = ro_clauses(initial, &comp.ro_guards);
            cl.extend(cone_clauses(core_vars, *zero_mask, *pos_mask, ineqs));
            cl.push(format!("(>= x{sv} {})", s_sat[sv].to_decimal_string()));
            if per == 2 {
                let s1 = step_seq(ops, &s_sat, 1).pop().unwrap();
                cl.push(format!(
                    "(>= (stepPass_{sv} {}) {})",
                    fmt_vars("x", width),
                    s1[sv].to_decimal_string()
                ));
            }
            SmtInvariantSpec {
                axiom_label: format!(
                    "GeometricSaturation::AffineDrift(sat_steps={sat_steps}, period={per})"
                ),
                prefix_steps: sat_steps,
                stride: per.max(1),
                inv_body: fmt_and(&cl),
                extra_defs: Vec::new(),
            }
        }
        SaturatedTerminalCert::LinearMatrix {
            core_vars,
            zero_mask,
            pos_mask,
            ineqs,
        } => {
            let comp = analyze_component(ops, width, sv, core_vars);
            let mask_of = |st: &[Nat]| {
                st.iter().enumerate().take(64).fold(0u64, |acc, (v, x)| {
                    if comp.in_comp_var[v] && (core_vars.contains(&v) || v == sv) && !x.is_zero() {
                        acc | (1u64 << v)
                    } else {
                        acc
                    }
                })
            };
            let (mut cur, mut seen) = (s_sat, Vec::new());
            seen.push(mask_of(&cur));
            let (pre, cyc) = loop {
                step_ops_nat(ops, &mut cur);
                let nxt = mask_of(&cur);
                if let Some(pos) = seen.iter().position(|&m| m == nxt) {
                    break (pos, seen[pos..].to_vec());
                }
                seen.push(nxt);
            };
            let mut cl = ro_clauses(initial, &comp.ro_guards);
            cl.extend(cone_clauses(core_vars, *zero_mask, *pos_mask, ineqs));
            let mask_disj: Vec<String> = cyc
                .iter()
                .map(|&cm| {
                    fmt_and(
                        &(0..width.min(64))
                            .filter(|&v| ((cm >> v) & 1) != 0)
                            .map(|v| format!("(> x{v} 0)"))
                            .collect::<Vec<_>>(),
                    )
                })
                .collect();
            cl.push(fmt_or(&mask_disj));
            SmtInvariantSpec {
                axiom_label: format!(
                    "GeometricSaturation::LinearMatrix(sat_steps={}, cycle={})",
                    sat_steps + pre,
                    cyc.len()
                ),
                prefix_steps: sat_steps + pre,
                stride: 1,
                inv_body: fmt_and(&cl),
                extra_defs: Vec::new(),
            }
        }
    }
}

pub(super) fn build_modular_cone_router_spec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    mcr: &ModularConeRouterCert,
) -> SmtInvariantSpec {
    let comp = analyze_component(ops, width, sv, &mcr.core_vars);
    let mut top = ro_clauses(initial, &comp.ro_guards);
    if !mcr.core_vars.contains(&sv) {
        top.push(format!("(> x{sv} 0)"));
    }
    let m = mcr.modulus;
    let cone_disjs: Vec<String> = mcr
        .cones
        .iter()
        .map(|node| {
            let mut cl = cone_clauses(&mcr.core_vars, node.zero_mask, node.pos_mask, &node.ineqs);
            let res_disj: Vec<String> = node
                .residues
                .iter()
                .map(|r| {
                    let eqs: Vec<String> = mcr
                        .core_vars
                        .iter()
                        .zip(r)
                        .map(|(&v, &rv)| format!("(= (mod x{v} {m}) {rv})"))
                        .collect();
                    fmt_and(&eqs)
                })
                .collect();
            cl.push(fmt_or(&res_disj));
            fmt_and(&cl)
        })
        .collect();
    top.push(fmt_or(&cone_disjs));
    SmtInvariantSpec {
        axiom_label: format!(
            "ModularConeRouter(transient={}, mod={}, cones={})",
            mcr.transient_steps,
            mcr.modulus,
            mcr.cones.len()
        ),
        prefix_steps: mcr.transient_steps as usize,
        stride: 1,
        inv_body: fmt_and(&top),
        extra_defs: Vec::new(),
    }
}

pub(super) fn emit_homogeneous_scaling_smt2(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv: usize,
    pid: Option<&str>,
    hs: &HomogeneousScalingCert,
) -> String {
    let (x_vars, nx_vars) = (fmt_vars("x", width), fmt_vars("nx", width));
    let anchor = step_seq(ops, initial, hs.prefix_steps).pop().unwrap();
    let cyc = step_seq(ops, &anchor, hs.period);
    let phases: Vec<String> = cyc
        .iter()
        .take(hs.period)
        .map(|st| {
            let pv = sv;
            let p_val = &st[pv];
            let p_str = p_val.to_decimal_string();
            let mut cl = vec![format!("(>= x{pv} {p_str})")];
            if *p_val > Nat::ONE {
                cl.push(format!("(= (mod x{pv} {p_str}) 0)"));
            }
            for (v, val) in st.iter().enumerate().take(width) {
                if v == pv {
                    continue;
                }
                if val.is_zero() {
                    cl.push(format!("(= x{v} 0)"));
                } else {
                    let g = gcd_nat(p_val.clone(), val.clone());
                    let ap = p_val.div_rem(&g).0;
                    let av = val.div_rem(&g).0;
                    let lhs = if ap == Nat::ONE {
                        format!("x{v}")
                    } else {
                        format!("(* {} x{v})", ap.to_decimal_string())
                    };
                    let rhs = if av == Nat::ONE {
                        format!("x{pv}")
                    } else {
                        format!("(* {} x{pv})", av.to_decimal_string())
                    };
                    cl.push(format!("(= {lhs} {rhs})"));
                }
            }
            fmt_and(&cl)
        })
        .collect();
    let steps: Vec<(String, String)> = (0..hs.period)
        .map(|j| {
            (
                format!("(Phase_{j} {x_vars})"),
                format!("(Phase_{} {nx_vars})", (j + 1) % hs.period),
            )
        })
        .collect();
    let label = format!(
        "HomogeneousScaling(prefix={}, period={}, scale={})",
        hs.prefix_steps, hs.period, hs.scale
    );
    emit_phased_smt2_module(
        ops,
        width,
        initial,
        sv,
        pid,
        &label,
        hs.prefix_steps,
        &phases,
        &steps,
    )
}
