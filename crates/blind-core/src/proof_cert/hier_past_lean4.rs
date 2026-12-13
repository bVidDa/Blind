//! Zero-axiom, zero-sorry, zero-Mathlib Lean 4.36.0 certifier for hierarchical `CALL`
//! backward pre-image infinite rays (`InDegreeKind::InfiniteRay`).
//!
//! Emits a standalone Lean 4 module defining explicit TIPL `evalOp`, `stepBody`, `iterBody`,
//! and `evalCall` (plus `evalRegion` for multi-item regions) semantics for a depth-1 `CALL`
//! `RegionIr`, and formally proves both:
//! 1. `theorem <theorem_name> (k : Nat) : evalCall (witness k) = target` (or `evalRegion`),
//! 2. `theorem <theorem_name>_injective (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2`.
//!
//! Zero floating-point arithmetic, `wasm32`-clean.

use blind_bigint::{BitBudget, Nat};
use blind_ir::past::{inv_prog_concrete, InDegreeKind};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use core::fmt::Write;

use crate::literal::{step_ops_nat, step_region_literal};
use crate::proof_cert::valid_proof_ops;

const MAX_CERT_WIDTH: usize = 64;
const MAX_CYCLE_PERIOD: u64 = 16;
const MAX_BODY_BFS_DEPTH: u64 = 8;
const MAX_CONCRETE_CALL_STEPS: u64 = 32;
const MAX_INTERMEDIATE_PREDS: usize = 32;

/// Affine state `(s, d)` representing `s[v] + d[v] * k` for `k : Nat`.
type AffineState = (Vec<Nat>, Vec<Nat>);

/// Single op trace: `(op_idx, guard_taken, delta_le, out_state)`.
type OpStepTrace = (usize, Option<bool>, Option<bool>, AffineState);

#[derive(Clone, Debug)]
enum CallPlan {
    Simple(bool, AffineState, AffineState),
    HeaderCycle(u64, AffineState, AffineState),
    BodySink(u64, Vec<OpStepTrace>, Vec<Nat>, AffineState, AffineState),
}

#[derive(Clone, Debug)]
enum ItemPlan {
    Flat(AffineState, Vec<OpStepTrace>),
    Call(usize, CallPlan),
}

struct CompiledCall {
    id: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body: Vec<(usize, CompactOp)>,
}

enum CompiledItem {
    Flat(Vec<(usize, CompactOp)>),
    Call(CompiledCall),
}

fn is_concrete(st: &AffineState) -> bool {
    st.1.iter().all(Nat::is_zero)
}

fn concrete_aff(s: Vec<Nat>) -> AffineState {
    let n = s.len();
    (s, vec![Nat::ZERO; n])
}

fn eval_aff(st: &AffineState, k: u64) -> Vec<Nat> {
    let kn = Nat::from_u64(k);
    st.0.iter()
        .zip(&st.1)
        .map(|(sv, dv)| {
            if dv.is_zero() || k == 0 {
                sv.clone()
            } else {
                sv.add_ref(&dv.mul_ref(&kn))
            }
        })
        .collect()
}

fn is_valid_lean_ident(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

fn dedup_guards(op: &CompactOp) -> Vec<usize> {
    let mut out = Vec::with_capacity(2);
    for &g in op.guard_slice() {
        if !out.contains(&(g as usize)) {
            out.push(g as usize);
        }
    }
    out
}

fn op_mentions(op: &CompactOp, v: u32) -> bool {
    op.src_slice().contains(&v) || op.guard_slice().contains(&v) || op.target_slice().contains(&v)
}

fn call_mentions(call: &CompiledCall, v: usize) -> bool {
    call.timer == v
        || call.guard == Some(v)
        || call.counter == Some(v)
        || call.body.iter().any(|&(_, op)| op_mentions(&op, v as u32))
}

fn item_mentions(item: &CompiledItem, v: usize) -> bool {
    match item {
        CompiledItem::Flat(ops) => ops.iter().any(|&(_, op)| op_mentions(&op, v as u32)),
        CompiledItem::Call(call) => call_mentions(call, v),
    }
}

fn compile_depth1_region(ir: &RegionIr) -> Option<Vec<CompiledItem>> {
    if ir.width == 0 || ir.width > MAX_CERT_WIDTH || !ir.has_calls {
        return None;
    }
    let (mut next_op, mut next_call) = (0usize, 0usize);
    let mut out = Vec::with_capacity(ir.items.len());
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !valid_proof_ops(ops, ir.width) {
                    return None;
                }
                let mut numbered = Vec::with_capacity(ops.len());
                for &op in ops {
                    numbered.push((next_op, op));
                    next_op += 1;
                }
                out.push(CompiledItem::Flat(numbered));
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let body_local = child.flat_ops()?;
                if !valid_proof_ops(body_local, child.width)
                    || (*timer as usize) >= ir.width
                    || guard.is_some_and(|g| (g as usize) >= ir.width)
                    || counter.is_some_and(|c| (c as usize) >= ir.width)
                    || local_to_parent.len() != child.width
                    || local_to_parent.iter().any(|&v| (v as usize) >= ir.width)
                {
                    return None;
                }
                let mut body = Vec::with_capacity(body_local.len());
                for op in body_local {
                    let mapped = op.remap(local_to_parent);
                    if !valid_proof_ops(&[mapped], ir.width) {
                        return None;
                    }
                    body.push((next_op, mapped));
                    next_op += 1;
                }
                out.push(CompiledItem::Call(CompiledCall {
                    id: next_call,
                    timer: *timer as usize,
                    guard: guard.map(|g| g as usize),
                    counter: counter.map(|c| c as usize),
                    body,
                }));
                next_call += 1;
            }
        }
    }
    (next_call > 0).then_some(out)
}

fn step_affine_op(
    op: &CompactOp,
    st: &AffineState,
) -> Option<(Option<bool>, Option<bool>, AffineState)> {
    let guards = dedup_guards(op);
    let mut guard_taken = None;
    if !guards.is_empty() {
        if guards.iter().all(|&g| !st.0[g].is_zero()) {
            guard_taken = Some(true);
        } else if guards
            .iter()
            .any(|&g| st.0[g].is_zero() && st.1[g].is_zero())
        {
            return Some((Some(false), None, st.clone()));
        } else {
            return None;
        }
    }
    let (mut s, mut d) = st.clone();
    let (delta_le, amt_s, amt_d) = if op.nsrc == 1 {
        let s0 = op.sources[0] as usize;
        (
            None,
            core::mem::replace(&mut s[s0], Nat::ZERO),
            core::mem::replace(&mut d[s0], Nat::ZERO),
        )
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let (le, lo, hi) = if s[a] <= s[b] && d[a] <= d[b] {
            (true, a, b)
        } else if s[b] < s[a] && d[b] <= d[a] {
            (false, b, a)
        } else {
            return None;
        };
        let as0 = core::mem::replace(&mut s[lo], Nat::ZERO);
        let ad0 = core::mem::replace(&mut d[lo], Nat::ZERO);
        s[hi] = s[hi].sub_checked(&as0)?;
        d[hi] = d[hi].sub_checked(&ad0)?;
        (Some(le), as0, ad0)
    };
    for &t in op.target_slice() {
        s[t as usize].add_assign_ref(&amt_s);
        d[t as usize].add_assign_ref(&amt_d);
    }
    Some((guard_taken, delta_le, (s, d)))
}

fn trace_affine_ops(
    ops: &[(usize, CompactOp)],
    start: &AffineState,
) -> Option<(Vec<OpStepTrace>, AffineState)> {
    let mut cur = start.clone();
    let mut traces = Vec::with_capacity(ops.len());
    for &(op_idx, op) in ops {
        let (gt, dl, next) = step_affine_op(&op, &cur)?;
        traces.push((op_idx, gt, dl, next.clone()));
        cur = next;
    }
    Some((traces, cur))
}

fn finish_bounded_call(
    call: &CompiledCall,
    body_raw: &[CompactOp],
    mut cur: Vec<Nat>,
    mut done: u64,
    budget: u64,
) -> Option<Vec<Nat>> {
    while done < budget && !call.guard.is_some_and(|g| cur[g].is_zero()) {
        step_ops_nat(body_raw, &mut cur);
        done += 1;
    }
    let dn = Nat::from_u64(done);
    cur[call.timer] = cur[call.timer].sub_checked(&dn)?;
    if let Some(c) = call.counter {
        cur[c].add_assign_ref(&dn);
    }
    Some(cur)
}

fn eval_concrete_call(call: &CompiledCall, state: &[Nat]) -> Option<Vec<Nat>> {
    let budget = state[call.timer].to_u64()?;
    if budget > MAX_CONCRETE_CALL_STEPS {
        return None;
    }
    if budget == 0 || call.guard.is_some_and(|g| state[g].is_zero()) {
        return Some(state.to_vec());
    }
    let raw: Vec<CompactOp> = call.body.iter().map(|&(_, op)| op).collect();
    finish_bounded_call(call, &raw, state.to_vec(), 0, budget)
}

fn certify_call_step(call: &CompiledCall, st: &AffineState) -> Option<(CallPlan, AffineState)> {
    if is_concrete(st) {
        let out = concrete_aff(eval_concrete_call(call, &st.0)?);
        return Some((CallPlan::Simple(false, st.clone(), out.clone()), out));
    }
    if st
        .1
        .iter()
        .enumerate()
        .all(|(v, dv)| dv.is_zero() || !call_mentions(call, v))
    {
        let out = (eval_concrete_call(call, &st.0)?, st.1.clone());
        return Some((CallPlan::Simple(true, st.clone(), out.clone()), out));
    }
    let raw: Vec<CompactOp> = call.body.iter().map(|&(_, op)| op).collect();

    // Header-draining cycle: counter == None, d == p * e_timer, s[timer] == p.
    let only_t =
        st.1.iter()
            .enumerate()
            .all(|(v, dv)| v == call.timer || dv.is_zero());
    if call.counter.is_none() && !raw.iter().any(|op| op_mentions(op, call.timer as u32)) && only_t
    {
        if let Some(p) = st.1[call.timer].to_u64() {
            if (1..=MAX_CYCLE_PERIOD).contains(&p)
                && st.0[call.timer] == st.1[call.timer]
                && call.guard.is_none_or(|g| !st.0[g].is_zero())
            {
                let (mut cur, mut ok) = (st.0.clone(), true);
                for _ in 0..p {
                    if call.guard.is_some_and(|g| cur[g].is_zero()) {
                        ok = false;
                        break;
                    }
                    step_ops_nat(&raw, &mut cur);
                }
                if ok && cur == st.0 {
                    let mut fixed = st.0.clone();
                    fixed[call.timer] = Nat::ZERO;
                    let out = concrete_aff(fixed);
                    return Some((CallPlan::HeaderCycle(p, st.clone(), out.clone()), out));
                }
            }
        }
    }

    // Body sink ray: d[timer] == 0, s[timer] == iters >= 1, first stepBody kills d.
    if st.1[call.timer].is_zero() {
        let iters = st.0[call.timer].to_u64()?;
        if (1..=MAX_CONCRETE_CALL_STEPS).contains(&iters)
            && call.guard.is_none_or(|g| !st.0[g].is_zero())
        {
            let (trace, after_aff) = trace_affine_ops(&call.body, st)?;
            if is_concrete(&after_aff) {
                let after = after_aff.0;
                let out = concrete_aff(finish_bounded_call(call, &raw, after.clone(), 1, iters)?);
                return Some((
                    CallPlan::BodySink(iters, trace, after, st.clone(), out.clone()),
                    out,
                ));
            }
        }
    }
    None
}

fn certify_region_ray(
    ir: &RegionIr,
    compiled: &[CompiledItem],
    base: &[Nat],
    dir: &[Nat],
    target: &[Nat],
) -> Option<Vec<ItemPlan>> {
    if dir.iter().all(Nat::is_zero) {
        return None;
    }
    let mut cur: AffineState = (base.to_vec(), dir.to_vec());
    let mut plans = Vec::with_capacity(compiled.len());
    for item in compiled {
        match item {
            CompiledItem::Flat(ops) => {
                let (steps, next) = trace_affine_ops(ops, &cur)?;
                plans.push(ItemPlan::Flat(cur, steps));
                cur = next;
            }
            CompiledItem::Call(call) => {
                let (plan, next) = certify_call_step(call, &cur)?;
                plans.push(ItemPlan::Call(call.id, plan));
                cur = next;
            }
        }
    }
    if cur.0 != target || !is_concrete(&cur) {
        return None;
    }
    let witness: AffineState = (base.to_vec(), dir.to_vec());
    let budget = BitBudget::default();
    for k in 0..=2u64 {
        let mut st = eval_aff(&witness, k);
        step_region_literal(ir, &mut st, &budget).ok()?;
        if st != target {
            return None;
        }
    }
    Some(plans)
}

fn sub_vec_nonneg(a: &[Nat], b: &[Nat]) -> Option<Vec<Nat>> {
    let mut diff = Vec::with_capacity(a.len());
    let mut nz = false;
    for (ai, bi) in a.iter().zip(b) {
        let d = ai.sub_checked(bi)?;
        nz |= !d.is_zero();
        diff.push(d);
    }
    nz.then_some(diff)
}

fn find_flat_body_ray(
    ops_n: &[(usize, CompactOp)],
    ops_r: &[CompactOp],
    width: usize,
    y: &[Nat],
    samples: &[Vec<Nat>],
    guard_var: Option<usize>,
) -> Option<(Vec<Nat>, Vec<Nat>)> {
    let mut bases: Vec<Vec<Nat>> = samples
        .iter()
        .filter(|v| guard_var.is_none_or(|g| !v[g].is_zero()))
        .take(6)
        .cloned()
        .collect();
    if let Some(g) = guard_var.filter(|_| bases.is_empty()) {
        for s in samples.iter().take(4).chain(core::iter::once(&y.to_vec())) {
            let mut b = s.clone();
            b[g] = b[g].add_u64(1);
            let mut chk = b.clone();
            step_ops_nat(ops_r, &mut chk);
            if chk == y {
                bases.push(b);
            }
        }
    }
    let mut dirs: Vec<Vec<Nat>> = Vec::new();
    for i in 0..bases.len() {
        for j in (i + 1)..bases.len() {
            if let Some(d) = sub_vec_nonneg(&bases[j], &bases[i])
                .or_else(|| sub_vec_nonneg(&bases[i], &bases[j]))
            {
                dirs.push(d);
            }
        }
    }
    for op in ops_r.iter().filter(|o| o.nsrc > 0 && o.ntarget == 0) {
        let mut dir = vec![Nat::ZERO; width];
        for &s in op.src_slice() {
            dir[s as usize] = Nat::ONE;
        }
        dirs.push(dir);
    }
    for v in 0..width {
        let mut dir = vec![Nat::ZERO; width];
        dir[v] = Nat::ONE;
        dirs.push(dir);
    }
    let ok = |b: &[Nat], d: &[Nat]| {
        !d.iter().all(Nat::is_zero)
            && trace_affine_ops(ops_n, &(b.to_vec(), d.to_vec()))
                .is_some_and(|(_, out)| out.0 == y && is_concrete(&out))
    };
    for base in &bases {
        for dir in &dirs {
            if ok(base, dir) {
                return Some((base.clone(), dir.clone()));
            }
            let shifted: Vec<Nat> = base.iter().zip(dir).map(|(b, d)| b.add_ref(d)).collect();
            if ok(&shifted, dir) {
                return Some((shifted, dir.clone()));
            }
        }
    }
    None
}

fn discover_call_rays(call: &CompiledCall, width: usize, y: &[Nat]) -> Vec<(Vec<Nat>, Vec<Nat>)> {
    let (mut out, t) = (Vec::new(), call.timer);
    let (tz, gz) = (y[t].is_zero(), call.guard.is_some_and(|g| y[g].is_zero()));
    if !tz && !gz {
        return out;
    }
    let raw: Vec<CompactOp> = call.body.iter().map(|&(_, op)| op).collect();
    let t_free = !raw.iter().any(|op| op_mentions(op, t as u32));
    if call.counter.is_none() && tz && !gz && t_free {
        let mut cur = y.to_vec();
        for p in 1..=MAX_CYCLE_PERIOD {
            if call.guard.is_some_and(|g| cur[g].is_zero()) {
                break;
            }
            step_ops_nat(&raw, &mut cur);
            if cur == y {
                let (mut base, mut dir) = (y.to_vec(), vec![Nat::ZERO; width]);
                base[t] = Nat::from_u64(p);
                dir[t] = Nat::from_u64(p);
                out.push((base, dir));
                break;
            }
        }
    }
    let k_limit = call.counter.map_or(MAX_BODY_BFS_DEPTH, |c| {
        y[c].to_u64()
            .map_or(MAX_BODY_BFS_DEPTH, |v| v.min(MAX_BODY_BFS_DEPTH))
    });
    let g_dead = call.guard.is_some_and(|g| {
        let g32 = g as u32;
        y[g].is_zero()
            && !raw
                .iter()
                .any(|o| o.src_slice().contains(&g32) || o.target_slice().contains(&g32))
    });
    if k_limit == 0 || g_dead {
        return out;
    }
    let hdr_free = t_free
        && call
            .counter
            .is_none_or(|c| !raw.iter().any(|op| op_mentions(op, c as u32)));
    let mut frontier = vec![y.to_vec()];
    for k in 1..=k_limit {
        let mut next = Vec::new();
        for u in &frontier {
            let info = inv_prog_concrete(&raw, width, u, 32);
            if info.kind == InDegreeKind::InfiniteRay && hdr_free {
                if let Some((mut b, mut d)) =
                    find_flat_body_ray(&call.body, &raw, width, u, &info.predecessors, call.guard)
                {
                    b[t] = y[t].add_u64(k);
                    d[t] = Nat::ZERO;
                    if let Some(c) = call.counter {
                        if let Some(pc) = y[c].sub_checked(&Nat::from_u64(k)) {
                            b[c] = pc;
                            d[c] = Nat::ZERO;
                            out.push((b, d));
                        }
                    } else {
                        out.push((b, d));
                    }
                }
            } else if info.kind == InDegreeKind::Finite {
                for v in info.predecessors {
                    if !call.guard.is_some_and(|g| v[g].is_zero()) && next.len() < 16 {
                        next.push(v);
                    }
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    out
}

fn invert_chain(items: &[CompiledItem], width: usize, seed: Vec<Nat>, cap: usize) -> Vec<Vec<Nat>> {
    let mut cur = vec![seed];
    for item in items.iter().rev() {
        let mut next = Vec::new();
        for st in &cur {
            let preds = match item {
                CompiledItem::Flat(ops) => {
                    let raw: Vec<CompactOp> = ops.iter().map(|&(_, op)| op).collect();
                    inv_prog_concrete(&raw, width, st, MAX_INTERMEDIATE_PREDS).predecessors
                }
                CompiledItem::Call(call) => {
                    let mut res = Vec::new();
                    if st[call.timer].is_zero() || call.guard.is_some_and(|g| st[g].is_zero()) {
                        res.push(st.clone());
                    }
                    for (b, _) in discover_call_rays(call, width, st) {
                        if !res.contains(&b) {
                            res.push(b);
                        }
                    }
                    res
                }
            };
            for p in preds {
                if next.len() < cap && !next.contains(&p) {
                    next.push(p);
                }
            }
        }
        cur = next;
        if cur.is_empty() {
            break;
        }
    }
    cur
}

fn discover_certified_ray(
    ir: &RegionIr,
    compiled: &[CompiledItem],
    target: &[Nat],
) -> Option<(Vec<Nat>, Vec<Nat>, Vec<ItemPlan>)> {
    let (width, n) = (ir.width, compiled.len());
    if let [CompiledItem::Call(call)] = compiled {
        for (base, dir) in discover_call_rays(call, width, target) {
            if let Some(plans) = certify_region_ray(ir, compiled, &base, &dir, target) {
                return Some((base, dir, plans));
            }
        }
        return None;
    }
    for idx in (0..n).rev() {
        for z in invert_chain(
            &compiled[idx + 1..],
            width,
            target.to_vec(),
            MAX_INTERMEDIATE_PREDS,
        ) {
            let cand_rays: Vec<(Vec<Nat>, Vec<Nat>)> = match &compiled[idx] {
                CompiledItem::Call(call) => discover_call_rays(call, width, &z),
                CompiledItem::Flat(ops) => {
                    let raw: Vec<CompactOp> = ops.iter().map(|&(_, op)| op).collect();
                    let info = inv_prog_concrete(&raw, width, &z, 16);
                    if info.kind == InDegreeKind::InfiniteRay {
                        find_flat_body_ray(ops, &raw, width, &z, &info.predecessors, None)
                            .into_iter()
                            .collect()
                    } else {
                        Vec::new()
                    }
                }
            };
            for (b_idx, d_idx) in cand_rays {
                let untouched = compiled[..idx].iter().all(|it| {
                    d_idx
                        .iter()
                        .enumerate()
                        .all(|(v, dv)| dv.is_zero() || !item_mentions(it, v))
                });
                if untouched {
                    for base in invert_chain(&compiled[..idx], width, b_idx, 8) {
                        if let Some(plans) = certify_region_ray(ir, compiled, &base, &d_idx, target)
                        {
                            return Some((base, d_idx, plans));
                        }
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Lean 4.36.0 Code Emission (zero axiom, zero sorry, zero Mathlib)
// ============================================================================

fn fmt_list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}

fn fmt_var_pat(p: &str, w: usize) -> String {
    fmt_list((0..w).map(|i| format!("{p}{i}")))
}

fn fmt_affine_coord(s: &Nat, d: &Nat) -> String {
    if d.is_zero() {
        s.to_decimal_string()
    } else if d == &Nat::ONE {
        if s.is_zero() {
            "k".into()
        } else {
            format!("k + {}", s.to_decimal_string())
        }
    } else if s.is_zero() {
        format!("{} * k", d.to_decimal_string())
    } else {
        format!("{} * k + {}", d.to_decimal_string(), s.to_decimal_string())
    }
}

fn fmt_aff(st: &AffineState) -> String {
    fmt_list(
        st.0.iter()
            .zip(&st.1)
            .map(|(sv, dv)| fmt_affine_coord(sv, dv)),
    )
}

fn fmt_add_mult(base: &str, amt: &str, mult: usize) -> String {
    match (base, mult) {
        ("0", 0) => "0".into(),
        ("0", 1) => amt.into(),
        ("0", 2) => format!("{amt} + {amt}"),
        (b, 0) => b.into(),
        (b, 1) => format!("{b} + {amt}"),
        (b, 2) => format!("{b} + {amt} + {amt}"),
        (b, m) => format!("{b} + {m} * {amt}"),
    }
}

fn emit_eval_op(s: &mut String, width: usize, op_idx: usize, op: &CompactOp) {
    let pat = fmt_var_pat("x", width);
    let guards = dedup_guards(op);
    let mut mults = vec![0usize; width];
    for &t in op.target_slice() {
        mults[t as usize] += 1;
    }
    let _ = writeln!(s, "def evalOp{op_idx} : List Nat → List Nat\n  | {pat} =>");
    let mut ind = "    ".to_string();
    if !guards.is_empty() {
        let cond = guards
            .iter()
            .map(|&g| format!("x{g} > 0"))
            .collect::<Vec<_>>()
            .join(" ∧ ");
        let _ = writeln!(s, "{ind}if {cond} then");
        ind.push_str("  ");
    }
    if op.nsrc == 1 {
        let s0 = op.sources[0] as usize;
        let amt = format!("x{s0}");
        let body = fmt_list((0..width).map(|v| {
            fmt_add_mult(
                &if v == s0 { "0".into() } else { format!("x{v}") },
                &amt,
                mults[v],
            )
        }));
        let _ = writeln!(s, "{ind}{body}");
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let branch = |lo: usize, hi: usize| {
            let amt = format!("x{lo}");
            fmt_list((0..width).map(|v| {
                let base = if v == lo {
                    "0".into()
                } else if v == hi {
                    format!("x{hi} - x{lo}")
                } else {
                    format!("x{v}")
                };
                fmt_add_mult(&base, &amt, mults[v])
            }))
        };
        let _ = writeln!(
            s,
            "{ind}if x{a} ≤ x{b} then\n{ind}  {}\n{ind}else\n{ind}  {}",
            branch(a, b),
            branch(b, a)
        );
    }
    if !guards.is_empty() {
        let _ = writeln!(s, "    else\n      {pat}");
    }
    let _ = writeln!(s, "  | st => st\n");
}

fn call_names(single: bool, id: usize) -> (String, String, String) {
    if single {
        ("stepBody".into(), "iterBody".into(), "evalCall".into())
    } else {
        (
            format!("stepBody{id}"),
            format!("iterBody{id}"),
            format!("evalCall{id}"),
        )
    }
}

fn emit_call_defs(s: &mut String, width: usize, call: &CompiledCall, single: bool) {
    for &(op_idx, op) in &call.body {
        emit_eval_op(s, width, op_idx, &op);
    }
    let (sb, ib, ec) = call_names(single, call.id);
    let body_e = call.body.iter().fold("st".to_string(), |acc, &(id, _)| {
        format!("evalOp{id} ({acc})")
    });
    let _ = writeln!(s, "def {sb} (st : List Nat) : List Nat :=\n  {body_e}\n");

    let (px, py, t) = (fmt_var_pat("x", width), fmt_var_pat("y", width), call.timer);
    let exit = |dn: &str| {
        fmt_list((0..width).map(|v| {
            let mut e = format!("y{v}");
            if v == t {
                e = format!("{e} - {dn}");
            }
            if call.counter == Some(v) {
                e = format!("{e} + {dn}");
            }
            e
        }))
    };
    if let Some(g) = call.guard {
        let _ = writeln!(
            s,
            "def {ib} : Nat → Nat → List Nat → List Nat × Nat\n\
             \x20 | 0, done, st => (st, done)\n\
             \x20 | n + 1, done, st => match st with\n\
             \x20   | {px} => if x{g} > 0 then {ib} n (done + 1) ({sb} {px}) else ({px}, done)\n\
             \x20   | _ => (st, done)\n\n\
             def {ec} : List Nat → List Nat\n\
             \x20 | {px} => if x{t} > 0 ∧ x{g} > 0 then match {ib} x{t} 0 {px} with\n\
             \x20     | ({py}, done) => {}\n\
             \x20     | (st, _) => st\n\
             \x20   else {px}\n\
             \x20 | st => st\n",
            exit("done")
        );
    } else {
        let _ = writeln!(
            s,
            "def {ib} : Nat → List Nat → List Nat\n\
             \x20 | 0, st => st\n\
             \x20 | n + 1, st => {ib} n ({sb} st)\n\n\
             def {ec} : List Nat → List Nat\n\
             \x20 | {px} => if x{t} > 0 then match {ib} x{t} {px} with\n\
             \x20     | {py} => {}\n\
             \x20     | st => st\n\
             \x20   else {px}\n\
             \x20 | st => st\n",
            exit(&format!("x{t}"))
        );
    }
}

fn emit_op_trace(s: &mut String, in_st: &AffineState, steps: &[OpStepTrace], ind: &str) {
    let mut cur = in_st.clone();
    for (idx, (op_idx, gt, dl, out)) in steps.iter().enumerate() {
        let (in_e, out_e) = (fmt_aff(&cur), fmt_aff(out));
        let _ = writeln!(
            s,
            "{ind}have hop{idx} : evalOp{op_idx} {in_e} = {out_e} := by"
        );
        if gt.is_none() && dl.is_none() {
            let _ = writeln!(
                s,
                "{ind}  simp only [evalOp{op_idx}] <;> (try dsimp only) <;> (try simp only [List.cons.injEq]) <;> repeat (first | constructor | omega)"
            );
        } else {
            let _ = writeln!(s, "{ind}  simp only [evalOp{op_idx}]");
            for taken in [*gt, *dl].into_iter().flatten() {
                let dead = if taken { "isFalse" } else { "isTrue" };
                let _ = writeln!(s, "{ind}  split; case {dead} => omega");
            }
            let _ = writeln!(
                s,
                "{ind}  first | rfl | ((try dsimp only); (try simp only [List.cons.injEq]); repeat (first | constructor | omega))"
            );
        }
        let _ = writeln!(s, "{ind}rw [hop{idx}]");
        cur = out.clone();
    }
}

const CLOSE_LIST_EQ: &str =
    "first | rfl | ((try dsimp only); (try simp only [List.cons.injEq]); repeat (first | constructor | omega))";

fn emit_call_lemmas(s: &mut String, call: &CompiledCall, plan: &CallPlan, single: bool) {
    let (sb, ib, ec) = call_names(single, call.id);
    let op_names: Vec<String> = call
        .body
        .iter()
        .map(|&(id, _)| format!("evalOp{id}"))
        .collect();
    let simp_body = if op_names.is_empty() {
        format!("{ib}, {sb}")
    } else {
        format!("{ib}, {sb}, {}", op_names.join(", "))
    };
    match plan {
        CallPlan::Simple(has_k, in_st, out_st) => {
            let b = if *has_k { " (k : Nat)" } else { "" };
            let _ = writeln!(s, "private theorem {ec}_step_proof{b} : {ec} {} = {} := by\n  simp [{ec}, {simp_body}]\n", fmt_aff(in_st), fmt_aff(out_st));
        }
        CallPlan::HeaderCycle(period, in_st, out_st) => {
            let st_tv = fmt_list(out_st.0.iter().enumerate().map(|(i, v)| {
                if i == call.timer {
                    "tv".into()
                } else {
                    v.to_decimal_string()
                }
            }));
            let (p, in_e, out_e) = (*period, fmt_aff(in_st), fmt_aff(out_st));
            let tv_e = fmt_affine_coord(&in_st.0[call.timer], &in_st.1[call.timer]);
            let (lemmas, hiter) = if call.guard.is_some() {
                (
                    format!("private theorem {ib}_p (rem done tv : Nat) : {ib} (rem + {p}) done {st_tv} = {ib} rem (done + {p}) {st_tv} := by simp [{simp_body}, Nat.add_assoc]\nprivate theorem {ib}_cyc (n done tv : Nat) : {ib} (n * {p}) done {st_tv} = ({st_tv}, done + n * {p}) := by\n  induction n generalizing done with\n  | zero => simp [{ib}]\n  | succ m ih => rw [Nat.succ_mul, {ib}_p, ih]; congr 1; omega"),
                    format!("have hiter : {ib} ({tv_e}) 0 {in_e} = ({in_e}, {tv_e}) := by\n    have hmul : {tv_e} = (k + 1) * {p} := by omega\n    have hc := {ib}_cyc (k + 1) 0 ({tv_e}); rw [← hmul] at hc; simpa using hc"),
                )
            } else {
                (
                    format!("private theorem {ib}_p (rem tv : Nat) : {ib} (rem + {p}) {st_tv} = {ib} rem {st_tv} := by simp [{simp_body}]\nprivate theorem {ib}_cyc (n tv : Nat) : {ib} (n * {p}) {st_tv} = {st_tv} := by\n  induction n with\n  | zero => rfl\n  | succ m ih => rw [Nat.succ_mul, {ib}_p]; exact ih"),
                    format!("have hiter : {ib} ({tv_e}) {in_e} = {in_e} := by\n    have hmul : {tv_e} = (k + 1) * {p} := by omega\n    have hc := {ib}_cyc (k + 1) ({tv_e}); rw [← hmul] at hc; exact hc"),
                )
            };
            let _ = writeln!(s, "{lemmas}\nprivate theorem {ec}_step_proof (k : Nat) : {ec} {in_e} = {out_e} := by\n  simp only [{ec}]; split; case isFalse => omega\n  {hiter}\n  rw [hiter]; {CLOSE_LIST_EQ}\n");
        }
        CallPlan::BodySink(iters, trace, after_first, in_st, out_st) => {
            let (in_e, out_e) = (fmt_aff(in_st), fmt_aff(out_st));
            let after_e = fmt_list(after_first.iter().map(Nat::to_decimal_string));
            let _ = writeln!(s, "private theorem {sb}_collapse (k : Nat) : {sb} {in_e} = {after_e} := by\n  unfold {sb}");
            emit_op_trace(s, in_st, trace, "  ");
            let rem = iters - 1;
            let fsimp = if rem == 0 {
                ib.as_str()
            } else {
                simp_body.as_str()
            };
            let h1 = if call.guard.is_some() {
                format!("have h1 : {ib} {iters} 0 {in_e} = {ib} {rem} 1 {after_e} := by\n    simp only [{ib}]; split; case isFalse => omega\n    rw [{sb}_collapse k]")
            } else {
                format!("have h1 : {ib} {iters} {in_e} = {ib} {rem} {after_e} := by simp only [{ib}]; rw [{sb}_collapse k]")
            };
            let _ = writeln!(s, "\nprivate theorem {ec}_step_proof (k : Nat) : {ec} {in_e} = {out_e} := by\n  simp only [{ec}]; split; case isFalse => omega\n  {h1}\n  rw [h1]; simp [{fsimp}]\n");
        }
    }
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 proof
/// certifying that `ir` has infinitely many pairwise-distinct predecessors mapping to `target`
/// in 1 outer step.
#[must_use]
pub fn export_lean4_call_infinite_ray(
    ir: &RegionIr,
    target: &[Nat],
    theorem_name: &str,
) -> Option<String> {
    if target.len() != ir.width || !is_valid_lean_ident(theorem_name) {
        return None;
    }
    let compiled = compile_depth1_region(ir)?;
    let (base, dir, plans) = discover_certified_ray(ir, &compiled, target)?;
    let (width, single) = (
        ir.width,
        matches!(compiled.as_slice(), [CompiledItem::Call(_)]),
    );
    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "-- Blind v2.2.0 Zero-Axiom Lean 4.36.0 Certificate: Hierarchical CALL Past InfiniteRay\n\
         -- Pure Lean 4 core (zero axiom, zero sorry, zero admit, zero Mathlib, zero native_decide).\n\
         namespace BlindHierPast\n\nset_option linter.unusedVariables false\n\n\
         def target : List Nat := {}\n\ndef witness (k : Nat) : List Nat := {}\n",
        fmt_list(target.iter().map(Nat::to_decimal_string)),
        fmt_aff(&(base, dir.clone()))
    );
    for item in &compiled {
        match item {
            CompiledItem::Flat(ops) => ops
                .iter()
                .for_each(|&(i, op)| emit_eval_op(&mut s, width, i, &op)),
            CompiledItem::Call(call) => emit_call_defs(&mut s, width, call, single),
        }
    }
    let top_fn = if single {
        "evalCall"
    } else {
        let mut expr = "st".to_string();
        for item in &compiled {
            match item {
                CompiledItem::Flat(ops) => ops
                    .iter()
                    .for_each(|&(id, _)| expr = format!("evalOp{id} ({expr})")),
                CompiledItem::Call(call) => expr = format!("evalCall{} ({expr})", call.id),
            }
        }
        let _ = writeln!(
            s,
            "def evalRegion (st : List Nat) : List Nat :=\n  {expr}\n"
        );
        "evalRegion"
    };
    for (item, plan) in compiled.iter().zip(&plans) {
        if let (CompiledItem::Call(call), ItemPlan::Call(_, cp)) = (item, plan) {
            emit_call_lemmas(&mut s, call, cp, single);
        }
    }
    let _ = writeln!(
        s,
        "theorem {theorem_name} (k : Nat) : {top_fn} (witness k) = target := by"
    );
    if single {
        let _ = writeln!(s, "  exact evalCall_step_proof k\n");
    } else {
        let _ = writeln!(s, "  unfold evalRegion witness target");
        for plan in &plans {
            match plan {
                ItemPlan::Flat(in_st, steps) => emit_op_trace(&mut s, in_st, steps, "  "),
                ItemPlan::Call(id, CallPlan::Simple(false, _, _)) => {
                    let _ = writeln!(s, "  rw [evalCall{id}_step_proof]");
                }
                ItemPlan::Call(id, _) => {
                    let _ = writeln!(s, "  rw [evalCall{id}_step_proof k]");
                }
            }
        }
        let _ = writeln!(s);
    }
    let nz_idx = dir
        .iter()
        .position(|dv| !dv.is_zero())
        .expect("nonzero ray dir");
    let _ = writeln!(
        s,
        "theorem {theorem_name}_injective (k1 k2 : Nat) (h : witness k1 = witness k2) : k1 = k2 := by\n\
         \x20 have hcoord := congrArg (fun l => l.getD {nz_idx} 0) h\n\
         \x20 simp only [witness, List.getD_cons_zero, List.getD_cons_succ] at hcoord\n\
         \x20 omega\n\nend BlindHierPast"
    );
    Some(s)
}
