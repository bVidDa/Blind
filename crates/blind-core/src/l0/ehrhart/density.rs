use super::*;

/// Exact density breakdown across all leaves of a `ConeBranchPlan` (`d <= 5`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConeDensityReport {
    pub dim: usize,
    pub leaf_densities: Vec<(String, ExactRatio)>,
    pub total_density: ExactRatio,
    pub never_stop_density: Option<ExactRatio>,
}

fn leaf_kind_label(kind: &ConeLeafKind) -> &'static str {
    match kind {
        ConeLeafKind::Idempotent { .. } => "Idempotent",
        ConeLeafKind::Periodic { .. } => "Periodic",
        ConeLeafKind::LinearMatrix { .. } => "LinearMatrix",
        ConeLeafKind::EuclideanReflect { .. } => "EuclideanReflect",
        ConeLeafKind::TransientMatrix(_) => "TransientMatrix",
    }
}

#[inline]
fn all_pos_mask(k: usize) -> u8 {
    if k >= 8 {
        u8::MAX
    } else {
        (1u8 << k) - 1
    }
}

fn cone_halfspaces(cone: &Cone) -> Vec<LinearHalfspace> {
    cone.ineqs
        .iter()
        .map(|(e, _)| LinearHalfspace {
            coeffs: e.c[..cone.k].to_vec(),
            rhs: 0,
        })
        .collect()
}

fn cone_open_interior(cone: &Cone) -> Cone {
    let mut c = cone.clone();
    c.pos_mask = all_pos_mask(c.k) & !c.zero_mask;
    for (_, strict) in &mut c.ineqs {
        *strict = true;
    }
    c
}

struct ConeCtx<'a> {
    ops: &'a [CompactOp],
    width: usize,
    core_vars: &'a [usize],
    core_idx: Vec<Option<usize>>,
    sink_idx: Vec<Option<usize>>,
    sink_len: usize,
    never_src_mask: u8,
}

impl<'a> ConeCtx<'a> {
    fn new(
        ops: &'a [CompactOp],
        width: usize,
        core_vars: &'a [usize],
        sink_vars: &[usize],
        never_src_mask: u8,
    ) -> Self {
        let mut core_idx = vec![None; width];
        for (ci, &gv) in core_vars.iter().enumerate() {
            core_idx[gv] = Some(ci);
        }
        let mut sink_idx = vec![None; width];
        for (si, &sv) in sink_vars.iter().enumerate() {
            sink_idx[sv] = Some(si);
        }
        Self {
            ops,
            width,
            core_vars,
            core_idx,
            sink_idx,
            sink_len: sink_vars.len(),
            never_src_mask,
        }
    }

    fn step_unbranched(
        &self,
        int_cone: &Cone,
        steps: usize,
        sv_c: usize,
    ) -> Option<(SmallVec<[LinExpr; MAX_CORE_VARS]>, Vec<LinExpr>)> {
        let mut core: SmallVec<[LinExpr; MAX_CORE_VARS]> =
            (0..int_cone.k).map(LinExpr::unit).collect();
        let mut sinks = vec![LinExpr::ZERO; self.sink_len];
        for _ in 0..steps {
            if !matches!(int_cone.classify_sign(&core[sv_c]), Sign::Pos) {
                return None;
            }
            let mut stepped = Vec::new();
            step_symbolic_ops(
                self.ops,
                0,
                0,
                &self.core_idx,
                &self.sink_idx,
                int_cone.clone(),
                core,
                sinks,
                &mut stepped,
                2,
            )?;
            if stepped.len() != 1 || stepped[0].cone.zero_mask != 0 || stepped[0].cone.has_eq {
                return None;
            }
            let out = stepped.pop().unwrap();
            (core, sinks) = (out.core, out.sinks);
        }
        matches!(int_cone.classify_sign(&core[sv_c]), Sign::Pos).then_some((core, sinks))
    }

    fn ineq_holds(
        &self,
        coeffs: &[i64],
        rhs_pos: bool,
        core_t: &[LinExpr],
        sinks_t: &[LinExpr],
        int_cone: &Cone,
    ) -> bool {
        let k = int_cone.k;
        let (mut acc, mut has_pos_nc) = ([0i64; MAX_CORE_VARS], false);
        for (v, &c) in coeffs.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let row = if let Some(ci) = self.core_idx[v] {
                Some(&core_t[ci].c[..k])
            } else {
                if c < 0 {
                    return false;
                }
                has_pos_nc = true;
                self.sink_idx[v].map(|si| &sinks_t[si].c[..k])
            };
            if let Some(r) = row {
                for (slot, &sv) in acc[..k].iter_mut().zip(r) {
                    let Some(sum) = c.checked_mul(sv).and_then(|p| slot.checked_add(p)) else {
                        return false;
                    };
                    *slot = sum;
                }
            }
        }
        let s = int_cone.classify_sign(&LinExpr { c: acc });
        if rhs_pos {
            matches!(s, Sign::Pos) || (has_pos_nc && matches!(s, Sign::Zero | Sign::NonNeg))
        } else {
            matches!(s, Sign::Zero | Sign::NonNeg | Sign::Pos)
        }
    }

    fn octagon_valid(&self, cert: &OctagonNeverCert, int_cone: &Cone, sv_c: usize) -> bool {
        let Some((ct, st)) = self.step_unbranched(int_cone, cert.transient_steps as usize, sv_c)
        else {
            return false;
        };
        let mut coeffs = vec![0i64; self.width];
        cert.invariants.iter().all(|b| {
            if b.lhs_var >= self.width || b.rhs_var >= self.width {
                return false;
            }
            coeffs.fill(0);
            coeffs[b.lhs_var] += if b.lhs_neg { 1 } else { -1 };
            coeffs[b.rhs_var] += if b.rhs_neg { 1 } else { -1 };
            self.ineq_holds(&coeffs, b.rhs_const < 0, &ct, &st, int_cone)
        })
    }

    fn pass_linear_valid(
        &self,
        cert: &PassLinearInvariantCert,
        int_cone: &Cone,
        sv_c: usize,
    ) -> bool {
        let Some((ct, st)) = self.step_unbranched(int_cone, cert.prefix_steps, sv_c) else {
            return false;
        };
        cert.inequalities.iter().all(|iq| {
            iq.coeffs.len() == self.width
                && parse_signed_dec(&iq.rhs).is_some_and(|rhs| {
                    self.ineq_holds(&iq.coeffs, rhs.is_positive(), &ct, &st, int_cone)
                })
        })
    }

    /// Sound cone-level certification that `x[sv] > 0` for all `t >= 0` across 100% asymptotic
    /// density of `cone`'s open interior (NEVER promotes a point-specific modular witness).
    fn is_parametrically_never(
        &self,
        cone: &Cone,
        hist: &[SmallVec<[LinExpr; MAX_CORE_VARS]>],
        witness: Option<&[Nat]>,
        sv: usize,
    ) -> bool {
        let Some(sv_c) = self.core_idx[sv] else {
            return true;
        };
        let int_cone = cone_open_interior(cone);
        if !hist
            .iter()
            .all(|st| matches!(int_cone.classify_sign(&st[sv_c]), Sign::Pos))
        {
            return false;
        }
        if let Some(last) = hist.last() {
            let (k, mut orbit, mut cur) = (int_cone.k, hist.to_vec(), last.clone());
            for _ in 0..3 {
                let mut stepped = Vec::new();
                let ok = step_symbolic_ops(
                    self.ops,
                    0,
                    0,
                    &self.core_idx,
                    &self.sink_idx,
                    int_cone.clone(),
                    cur,
                    vec![LinExpr::ZERO; self.sink_len],
                    &mut stepped,
                    2,
                );
                if ok.is_none()
                    || stepped.len() != 1
                    || stepped[0].cone.zero_mask != 0
                    || stepped[0].cone.has_eq
                {
                    break;
                }
                let nxt = stepped.pop().unwrap().core;
                if !matches!(int_cone.classify_sign(&nxt[sv_c]), Sign::Pos) {
                    return false;
                }
                let matched = orbit.iter().any(|prev| {
                    let latched = (0..k).fold(0u8, |acc, i| {
                        if ((self.never_src_mask >> i) & 1 != 0)
                            && matches!(int_cone.classify_sign(&prev[i]), Sign::Pos)
                            && matches!(int_cone.classify_sign(&nxt[i]), Sign::Pos)
                        {
                            acc | (1 << i)
                        } else {
                            acc
                        }
                    });
                    int_cone.states_equal_masked(&nxt, prev, latched)
                });
                if matched {
                    return true;
                }
                orbit.push(nxt.clone());
                cur = nxt;
            }
        }
        let Some(w) = witness else { return false };
        let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> =
            (0..int_cone.k).map(LinExpr::unit).collect();
        let zero_sinks = vec![LinExpr::ZERO; self.sink_len];
        if let Some(cert) = try_prove_never_cvass_mod(self.ops, self.width, w, sv) {
            match cert {
                NeverCertificate::NoReachableConsumer => return true,
                NeverCertificate::FarkasDual(y)
                    if self.ineq_holds(&y, true, &id_core, &zero_sinks, &int_cone) =>
                {
                    return true
                }
                _ => {}
            }
        }
        try_prove_never_octagon(self.ops, self.width, w, sv)
            .is_some_and(|c| self.octagon_valid(&c, &int_cone, sv_c))
            || try_prove_never_pass_linear(self.ops, self.width, w, sv)
                .is_some_and(|c| self.pass_linear_valid(&c, &int_cone, sv_c))
    }

    fn refine_transient_leaf(
        &self,
        leaf: &CertifiedLeaf,
        parent_vol: &Rat,
        steps: usize,
        stop_var: Option<usize>,
    ) -> Option<(Vec<(String, ExactRatio)>, Rat)> {
        let k = self.core_vars.len();
        let mut start = leaf.cone.clone();
        start.pos_mask |= all_pos_mask(k) & !start.zero_mask;
        let mut frontier = vec![(
            start,
            vec![(0..k)
                .map(LinExpr::unit)
                .collect::<SmallVec<[LinExpr; MAX_CORE_VARS]>>()],
        )];
        for _ in 0..steps {
            let mut next = Vec::new();
            for (cone, hist) in frontier {
                let mut stepped = Vec::new();
                step_symbolic_ops(
                    self.ops,
                    0,
                    0,
                    &self.core_idx,
                    &self.sink_idx,
                    cone,
                    hist.last().unwrap().clone(),
                    vec![LinExpr::ZERO; self.sink_len],
                    &mut stepped,
                    16,
                )?;
                for out in stepped {
                    if out.cone.zero_mask != 0 || out.cone.has_eq {
                        continue;
                    }
                    let mut h2 = hist.clone();
                    h2.push(out.core);
                    next.push((out.cone, h2));
                    if next.len() > 24 {
                        return None;
                    }
                }
            }
            frontier = next;
        }
        let (mut entries, mut sub_total, mut sub_never) = (Vec::new(), Rat::zero(), Rat::zero());
        for (sub_cone, hist) in &frontier {
            let (vol, opt_wit) = polytope_volume_and_witness_decomp(
                k,
                &cone_halfspaces(sub_cone),
                stop_var.is_some(),
            )?;
            if vol.is_zero() {
                continue;
            }
            sub_total = sub_total.add(&vol);
            entries.push(("TransientSubCone".to_string(), ExactRatio::from_rat(&vol)));
            if let Some(sv) = stop_var {
                let wit = opt_wit
                    .as_deref()
                    .and_then(|wr| rational_witness_to_nat(wr, self.width, self.core_vars));
                if self.is_parametrically_never(sub_cone, hist, wit.as_deref(), sv) {
                    sub_never = sub_never.add(&vol);
                }
            }
        }
        (&sub_total == parent_vol).then_some((entries, sub_never))
    }
}

/// 1-pass delta-branch cone partition fallback for cyclic-feedback L0 PIDs (`d <= 8`, `<= 6` deltas).
fn compute_cyclic_fallback_densities(
    ops: &[CompactOp],
    width: usize,
    stop_var: Option<usize>,
) -> Option<ConeDensityReport> {
    if ops.is_empty()
        || width == 0
        || ops.iter().filter(|op| op.is_delta()).count() > MAX_CYCLIC_DELTAS
    {
        return None;
    }
    let (core_vars, sink_vars, never_src_mask) = split_core_and_sinks(ops, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_CORE_VARS {
        return None;
    }
    let ctx = ConeCtx::new(ops, width, &core_vars, &sink_vars, never_src_mask);
    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut stepped = Vec::new();
    step_symbolic_ops(
        ops,
        0,
        0,
        &ctx.core_idx,
        &ctx.sink_idx,
        Cone::from_masks(k, 0, all_pos_mask(k)),
        init_core.clone(),
        vec![LinExpr::ZERO; ctx.sink_len],
        &mut stepped,
        MAX_CYCLIC_LEAVES * 2,
    )?;
    let (mut leaf_densities, mut total, mut never_total) = (Vec::new(), Rat::zero(), Rat::zero());
    for out in &stepped {
        if out.cone.zero_mask != 0 || out.cone.has_eq {
            continue;
        }
        let (vol, opt_wit) =
            polytope_volume_and_witness_decomp(k, &cone_halfspaces(&out.cone), stop_var.is_some())?;
        if vol.is_zero() {
            continue;
        }
        if leaf_densities.len() >= MAX_CYCLIC_LEAVES {
            return None;
        }
        total = total.add(&vol);
        leaf_densities.push(("CyclicCone".to_string(), ExactRatio::from_rat(&vol)));
        if let Some(sv) = stop_var {
            let wit = opt_wit
                .as_deref()
                .and_then(|wr| rational_witness_to_nat(wr, width, &core_vars));
            let hist = [init_core.clone(), out.core.clone()];
            if ctx.is_parametrically_never(&out.cone, &hist, wit.as_deref(), sv) {
                never_total = never_total.add(&vol);
            }
        }
    }
    (total == Rat::one()).then(|| ConeDensityReport {
        dim: k,
        leaf_densities,
        total_density: ExactRatio::from_rat(&total),
        never_stop_density: stop_var.map(|_| ExactRatio::from_rat(&never_total)),
    })
}

fn ineq_holds_wide(
    coeffs: &[i64],
    rhs_pos: bool,
    core_t: &[WideExpr],
    sinks_t: &[WideExpr],
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    cone: &WideCone,
) -> bool {
    let (k, mut acc, mut has_pos_nc) = (cone.k, [0i64; MAX_DECOMP_DIM], false);
    for (v, &c) in coeffs.iter().enumerate() {
        if c == 0 {
            continue;
        }
        let row = if let Some(ci) = core_idx[v] {
            Some(&core_t[ci].c[..k])
        } else {
            if c < 0 {
                return false;
            }
            has_pos_nc = true;
            sink_idx[v].map(|si| &sinks_t[si].c[..k])
        };
        if let Some(r) = row {
            for (slot, &sv) in acc[..k].iter_mut().zip(r) {
                let Some(sum) = c.checked_mul(sv).and_then(|p| slot.checked_add(p)) else {
                    return false;
                };
                *slot = sum;
            }
        }
    }
    let s = cone.classify_sign(&WideExpr { c: acc });
    if rhs_pos {
        matches!(s, WideSign::Pos) || (has_pos_nc && matches!(s, WideSign::Zero))
    } else {
        matches!(s, WideSign::Zero | WideSign::Pos)
    }
}

/// Exact 1-pass open-cone density partition for `1 <= core_vars <= 12` (unlocks `d = 9..12`).
fn compute_wide_cone_densities(
    ops: &[CompactOp],
    width: usize,
    stop_var: Option<usize>,
) -> Option<ConeDensityReport> {
    if ops.is_empty() || width == 0 || stop_var.is_some_and(|sv| sv >= width) {
        return None;
    }
    let (core_vars, sink_vars, _) = split_core_and_sinks_wide(ops, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_DECOMP_DIM {
        return None;
    }
    let stepped = build_wide_cone_partition(ops, width, &core_vars, &sink_vars)?;
    let (mut core_idx, mut sink_idx) = (vec![None; width], vec![None; width]);
    for (ci, &gv) in core_vars.iter().enumerate() {
        core_idx[gv] = Some(ci);
    }
    for (si, &sv) in sink_vars.iter().enumerate() {
        sink_idx[sv] = Some(si);
    }
    let (id_core, zero_sinks) = (
        (0..k).map(WideExpr::unit).collect::<Vec<_>>(),
        vec![WideExpr::ZERO; sink_vars.len()],
    );
    let (mut leaf_densities, mut total, mut never_total) =
        (Vec::with_capacity(stepped.len()), Rat::zero(), Rat::zero());
    let mut farkas_cache: Vec<Vec<i64>> = Vec::new();
    for out in &stepped {
        let sv_c_opt = stop_var.and_then(|sv| core_idx[sv]);
        let cached = sv_c_opt.is_some_and(|c| {
            !out.core[c].is_zero(k)
                && farkas_cache.iter().any(|y| {
                    ineq_holds_wide(
                        y,
                        true,
                        &id_core,
                        &zero_sinks,
                        &core_idx,
                        &sink_idx,
                        &out.cone,
                    )
                })
        });
        let need_wit = sv_c_opt.is_some_and(|c| !out.core[c].is_zero(k) && !cached);
        let (vol, opt_wit) =
            polytope_volume_and_witness_decomp(k, &out.cone.halfspaces(), need_wit)?;
        if vol.is_zero() {
            continue;
        }
        total = total.add(&vol);
        leaf_densities.push(("OrderCone".to_string(), ExactRatio::from_rat(&vol)));
        let Some(sv) = stop_var else { continue };
        let Some(sv_c) = sv_c_opt else {
            never_total = never_total.add(&vol);
            continue;
        };
        if out.core[sv_c].is_zero(k) {
            continue;
        }
        if cached {
            never_total = never_total.add(&vol);
            continue;
        }
        let Some(w) = opt_wit
            .as_deref()
            .and_then(|wr| rational_witness_to_nat(wr, width, &core_vars))
        else {
            continue;
        };
        let proved = match try_prove_never_cvass_mod(ops, width, &w, sv) {
            Some(NeverCertificate::NoReachableConsumer) => true,
            Some(NeverCertificate::FarkasDual(y))
                if ineq_holds_wide(
                    &y,
                    true,
                    &id_core,
                    &zero_sinks,
                    &core_idx,
                    &sink_idx,
                    &out.cone,
                ) =>
            {
                farkas_cache.push(y);
                true
            }
            _ => {
                try_prove_never_octagon(ops, width, &w, sv).is_some_and(|c| {
                    step_wide_unbranched(
                        ops,
                        &core_idx,
                        &sink_idx,
                        sink_vars.len(),
                        &out.cone,
                        c.transient_steps as usize,
                        sv_c,
                    )
                    .is_some_and(|(ct, st)| {
                        let mut coeffs = vec![0i64; width];
                        c.invariants.iter().all(|b| {
                            if b.lhs_var >= width || b.rhs_var >= width {
                                return false;
                            }
                            coeffs.fill(0);
                            coeffs[b.lhs_var] += if b.lhs_neg { 1 } else { -1 };
                            coeffs[b.rhs_var] += if b.rhs_neg { 1 } else { -1 };
                            ineq_holds_wide(
                                &coeffs,
                                b.rhs_const < 0,
                                &ct,
                                &st,
                                &core_idx,
                                &sink_idx,
                                &out.cone,
                            )
                        })
                    })
                }) || try_prove_never_pass_linear(ops, width, &w, sv).is_some_and(|c| {
                    step_wide_unbranched(
                        ops,
                        &core_idx,
                        &sink_idx,
                        sink_vars.len(),
                        &out.cone,
                        c.prefix_steps,
                        sv_c,
                    )
                    .is_some_and(|(ct, st)| {
                        c.inequalities.iter().all(|iq| {
                            iq.coeffs.len() == width
                                && parse_signed_dec(&iq.rhs).is_some_and(|r| {
                                    ineq_holds_wide(
                                        &iq.coeffs,
                                        r.is_positive(),
                                        &ct,
                                        &st,
                                        &core_idx,
                                        &sink_idx,
                                        &out.cone,
                                    )
                                })
                        })
                    })
                })
            }
        };
        if proved {
            never_total = never_total.add(&vol);
        }
    }
    (total == Rat::one()).then(|| ConeDensityReport {
        dim: k,
        leaf_densities,
        total_density: ExactRatio::from_rat(&total),
        never_stop_density: stop_var.map(|_| ExactRatio::from_rat(&never_total)),
    })
}

/// Compute exact rational asymptotic leaf densities for any flat L0 program covered by
/// `ConeUnroll` (`d <= 12` via Cartesian/order-polytope decomposition, with step-2 `TransientMatrix`
/// refinement) or via sound 1-pass delta-branch fallback (`d <= 12`, `<= 512` feasible cones).
#[must_use]
pub fn compute_cone_densities(
    ops: &[CompactOp],
    width: usize,
    stop_var: Option<usize>,
) -> Option<ConeDensityReport> {
    let Some(plan) = compile_cone_branch_plan(ops, width) else {
        return compute_cyclic_fallback_densities(ops, width, stop_var)
            .or_else(|| compute_wide_cone_densities(ops, width, stop_var));
    };
    let d = plan.core_vars.len();
    if d == 0 || d > MAX_DECOMP_DIM {
        return None;
    }
    let (_, _, never_src_mask) = split_core_and_sinks(ops, width);
    let ctx = ConeCtx::new(ops, width, &plan.core_vars, &plan.sink_vars, never_src_mask);
    let (mut leaf_densities, mut total, mut never_total) = (Vec::new(), Rat::zero(), Rat::zero());
    for leaf in &plan.leaves {
        if leaf.cone.zero_mask != 0 {
            continue;
        }
        let (vol, opt_wit) = polytope_volume_and_witness_decomp(
            d,
            &cone_halfspaces(&leaf.cone),
            stop_var.is_some(),
        )?;
        if vol.is_zero() {
            continue;
        }
        total = total.add(&vol);
        if let ConeLeafKind::TransientMatrix(ref tp) = leaf.kind {
            if let Some((sub_entries, sub_never)) =
                ctx.refine_transient_leaf(leaf, &vol, (tp.transient + 1).min(3), stop_var)
            {
                leaf_densities.extend(sub_entries);
                never_total = never_total.add(&sub_never);
                continue;
            }
        }
        leaf_densities.push((
            leaf_kind_label(&leaf.kind).to_string(),
            ExactRatio::from_rat(&vol),
        ));
        if let Some(sv) = stop_var {
            if let Some(w) = opt_wit
                .as_deref()
                .and_then(|wr| rational_witness_to_nat(wr, width, &plan.core_vars))
            {
                if try_prove_never_cvass_mod(ops, width, &w, sv).is_some()
                    || try_prove_never_octagon(ops, width, &w, sv).is_some()
                {
                    never_total = never_total.add(&vol);
                }
            }
        }
    }
    Some(ConeDensityReport {
        dim: d,
        leaf_densities,
        total_density: ExactRatio::from_rat(&total),
        never_stop_density: stop_var.map(|_| ExactRatio::from_rat(&never_total)),
    })
}
