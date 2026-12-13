//! Hierarchical `BackwardBasinSaturation` (Hierarchical Axiom 18) for depth-1 `CALL` regions.
//!
//! Proves non-termination `forall t >= 0, (step_region^t(initial))[stop_var] > 0` for
//! `RegionIr` programs with `CALL`s via two exact, independently micro-verifiable paths:
//! 1. [`HierBackwardBasinKind::StutteringFlatBasin`]: exact stuttering flattening via
//!    [`flatten_l1_to_l0`] + flat Axiom 18 [`try_prove_never_backward_basin`].
//! 2. [`HierBackwardBasinKind::DirectCallPreservingBasin`]: direct depth-1 basin `B` over
//!    `N^W` oblivious to every `CallNode` `timer`/`counter` and jointly backward-closed
//!    under every `FlatBlock` and every `CallNode` body (`body^{-1}(B) ⊆ B`).
//!
//! Zero floating-point arithmetic, `wasm32`-clean.

use blind_bigint::Nat;
use blind_ir::past::{
    cone_subsumes, pullback_prog, state_in_basin, PastCone, MAX_PAST_VARS,
};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use serde::Serialize;

use crate::hierarchy::compositional_prove::extract_flat_call_ops;
use crate::hierarchy::l1_flatten::flatten_l1_to_l0;
use crate::l0::past_basin::{
    past_cone_to_spec, spec_to_past_cone, try_prove_never_backward_basin,
    verify_backward_basin_cert, BackwardBasinCert, BACKWARD_BASIN_MAX_CONES,
    BACKWARD_BASIN_MAX_DEPTH,
};
use crate::proof_cert::valid_proof_ops;

/// Strategy backing a verified [`HierBackwardBasinCert`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum HierBackwardBasinKind {
    /// Path 1: single-`CALL` `L1` flattened via `flatten_l1_to_l0` (`JZDEC` 1-token automaton)
    /// and certified via flat `BackwardBasinSaturation` on the flattened `L0` program.
    StutteringFlatBasin {
        flat_width: usize,
        orig_to_flat: Vec<usize>,
        phase_one_var: usize,
        phase_active_var: usize,
        flat_cert: BackwardBasinCert,
    },
    /// Path 2: direct depth-1 backward basin `B ⊆ N^width` oblivious to all `CallNode`
    /// `timer`/`counter` variables and backward-closed under every `FlatBlock` and `CallNode` body.
    DirectCallPreservingBasin {
        basin_cert: BackwardBasinCert,
    },
}

/// Independently micro-verifiable Hierarchical Axiom 18 non-termination certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HierBackwardBasinCert {
    pub width: usize,
    pub stop_var: usize,
    pub kind: HierBackwardBasinKind,
}

/// Returns `true` iff `cone` constrains variable `var` via `zero_mask`, `pos_mask`, or any inequality.
#[must_use]
pub(crate) fn cone_mentions_var(cone: &PastCone, var: usize) -> bool {
    if var >= cone.k {
        return false;
    }
    if ((cone.zero_mask >> var) & 1) != 0 || ((cone.pos_mask >> var) & 1) != 0 {
        return true;
    }
    cone.ineqs.iter().any(|&(e, _)| e.c[var] != 0)
}

/// Extract all `FlatBlock` and `CallNode` body op sequences in parent coordinates,
/// together with every `CallNode`'s header `(timer, counter)` coordinates.
pub(crate) fn extract_depth1_item_ops(
    region: &RegionIr,
) -> Option<(Vec<Vec<CompactOp>>, Vec<usize>)> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_PAST_VARS
    {
        return None;
    }
    let mut blocks: Vec<Vec<CompactOp>> = Vec::with_capacity(region.items.len());
    let mut header_vars: Vec<usize> = Vec::new();
    let mut saw_call = false;

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !valid_proof_ops(ops, region.width) {
                    return None;
                }
                if !ops.is_empty() {
                    blocks.push(ops.clone());
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                saw_call = true;
                let t = *timer as usize;
                if t >= region.width
                    || guard.is_some_and(|g| (g as usize) >= region.width)
                    || counter.is_some_and(|c| (c as usize) >= region.width)
                {
                    return None;
                }
                if !header_vars.contains(&t) {
                    header_vars.push(t);
                }
                if let Some(c) = counter.map(|v| v as usize) {
                    if !header_vars.contains(&c) {
                        header_vars.push(c);
                    }
                }
                let body_ops = extract_flat_call_ops(
                    region.width,
                    *timer,
                    *guard,
                    *counter,
                    child,
                    local_to_parent,
                )?;
                if !valid_proof_ops(&body_ops, region.width) {
                    return None;
                }
                if !body_ops.is_empty() {
                    blocks.push(body_ops);
                }
            }
        }
    }

    saw_call.then_some((blocks, header_vars))
}

/// Attempt Path 1 (`StutteringFlatBasin`): flatten single-`CALL` `L1` via `flatten_l1_to_l0`
/// and certify via flat `BackwardBasinSaturation`.
#[must_use]
pub fn try_prove_never_hier_stuttering_basin(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierBackwardBasinCert> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || stop_var >= region.width
        || initial.len() != region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }
    let flat = flatten_l1_to_l0(region)?;
    let flat_init = flat.map_initial(initial)?;
    let flat_sv = *flat.orig_to_flat.get(stop_var)?;
    let flat_cert =
        try_prove_never_backward_basin(&flat.flat_ops, flat.flat_width, &flat_init, flat_sv)?;
    let cert = HierBackwardBasinCert {
        width: region.width,
        stop_var,
        kind: HierBackwardBasinKind::StutteringFlatBasin {
            flat_width: flat.flat_width,
            orig_to_flat: flat.orig_to_flat,
            phase_one_var: flat.phase_one_var,
            phase_active_var: flat.phase_active_var,
            flat_cert,
        },
    };
    verify_hier_backward_basin_cert(region, initial, &cert).then_some(cert)
}

/// Attempt Path 2 (`DirectCallPreservingBasin`): saturate a joint backward basin `B ⊆ N^width`
/// oblivious to all `CallNode` `timer`/`counter` variables and backward-closed under every
/// `FlatBlock` and every `CallNode` body.
#[must_use]
pub fn try_prove_never_hier_direct_basin(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierBackwardBasinCert> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_PAST_VARS
        || stop_var >= region.width
        || initial.len() != region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }
    let (blocks, header_vars) = extract_depth1_item_ops(region)?;
    if header_vars.contains(&stop_var) {
        return None;
    }

    let root = PastCone::with_zero_var(region.width, stop_var);
    let mut cones: Vec<PastCone> = vec![root.clone()];
    let mut frontier: Vec<PastCone> = vec![root];
    let mut layers: usize = 0;

    while layers < BACKWARD_BASIN_MAX_DEPTH && !frontier.is_empty() {
        let mut next_frontier: Vec<PastCone> = Vec::new();
        let pullback_budget = BACKWARD_BASIN_MAX_CONES.saturating_mul(8);
        for ops in &blocks {
            let pulled = pullback_prog(ops, &frontier, pullback_budget)?;
            for cone in pulled {
                if header_vars.iter().any(|&hv| cone_mentions_var(&cone, hv)) {
                    return None;
                }
                if cones.iter().any(|c| cone_subsumes(c, &cone))
                    || next_frontier.iter().any(|c| cone_subsumes(c, &cone))
                {
                    continue;
                }
                let mut relaxed = cone;
                relaxed.pos_mask &= !(1u16 << stop_var);
                if cones.iter().any(|c| cone_subsumes(c, &relaxed))
                    || next_frontier.iter().any(|c| cone_subsumes(c, &relaxed))
                {
                    continue;
                }
                if cones.len() + next_frontier.len() >= BACKWARD_BASIN_MAX_CONES {
                    return None;
                }
                next_frontier.push(relaxed);
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        // Remove any existing cones subsumed by newly added broader cones.
        cones.retain(|old| !next_frontier.iter().any(|n| cone_subsumes(n, old)));
        cones.extend(next_frontier.iter().cloned());
        frontier = next_frontier;
        layers += 1;
    }

    if !frontier.is_empty() && layers >= BACKWARD_BASIN_MAX_DEPTH {
        // Check one more time whether all pullbacks are now subsumed.
        let verify_budget = cones.len().saturating_mul(16).max(256);
        for ops in &blocks {
            let pulled = pullback_prog(ops, &cones, verify_budget)?;
            if !pulled.iter().all(|p| cones.iter().any(|c| cone_subsumes(c, p))) {
                return None;
            }
        }
    }

    if state_in_basin(&cones, initial) {
        return None;
    }

    let basin_cert = BackwardBasinCert {
        stop_var,
        width: region.width,
        layers,
        cones: cones.iter().map(past_cone_to_spec).collect(),
    };
    let cert = HierBackwardBasinCert {
        width: region.width,
        stop_var,
        kind: HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert },
    };
    verify_hier_backward_basin_cert(region, initial, &cert).then_some(cert)
}

/// Attempt to prove non-termination for a depth-1 `CALL` [`RegionIr`] via Hierarchical Axiom 18.
///
/// Tries Path 1 (`StutteringFlatBasin`) and Path 2 (`DirectCallPreservingBasin`), returning
/// only certificates accepted by the independent micro-verifier [`verify_hier_backward_basin_cert`].
#[must_use]
pub fn try_prove_never_hier_backward_basin(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierBackwardBasinCert> {
    if let Some(cert) = try_prove_never_hier_stuttering_basin(region, initial, stop_var) {
        return Some(cert);
    }
    try_prove_never_hier_direct_basin(region, initial, stop_var)
}

/// Independent micro-verifier for [`HierBackwardBasinCert`] (Hierarchical Axiom 18).
#[must_use]
pub fn verify_hier_backward_basin_cert(
    region: &RegionIr,
    initial: &[Nat],
    cert: &HierBackwardBasinCert,
) -> bool {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || cert.width != region.width
        || cert.stop_var >= region.width
        || initial.len() != region.width
        || initial[cert.stop_var].is_zero()
    {
        return false;
    }

    match &cert.kind {
        HierBackwardBasinKind::StutteringFlatBasin {
            flat_width,
            orig_to_flat,
            phase_one_var,
            phase_active_var,
            flat_cert,
        } => {
            let Some(flat) = flatten_l1_to_l0(region) else {
                return false;
            };
            if flat.flat_width != *flat_width
                || flat.orig_to_flat != *orig_to_flat
                || flat.phase_one_var != *phase_one_var
                || flat.phase_active_var != *phase_active_var
            {
                return false;
            }
            let Some(flat_init) = flat.map_initial(initial) else {
                return false;
            };
            let Some(&flat_sv) = flat.orig_to_flat.get(cert.stop_var) else {
                return false;
            };
            flat_cert.stop_var == flat_sv
                && flat_cert.width == flat.flat_width
                && verify_backward_basin_cert(&flat.flat_ops, flat.flat_width, &flat_init, flat_cert)
        }
        HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
            if region.width > MAX_PAST_VARS
                || basin_cert.width != region.width
                || basin_cert.stop_var != cert.stop_var
                || basin_cert.cones.is_empty()
            {
                return false;
            }
            let Some((blocks, header_vars)) = extract_depth1_item_ops(region) else {
                return false;
            };
            let mut cones = Vec::with_capacity(basin_cert.cones.len());
            for spec in &basin_cert.cones {
                let Some(cone) = spec_to_past_cone(spec, region.width) else {
                    return false;
                };
                if header_vars.iter().any(|&hv| cone_mentions_var(&cone, hv)) {
                    return false;
                }
                cones.push(cone);
            }

            // (b) Root coverage: { x[stop_var] == 0 } ⊆ B.
            let root = PastCone::with_zero_var(region.width, cert.stop_var);
            if !cones.iter().any(|c| cone_subsumes(c, &root)) {
                return false;
            }
            // (c) Initial state outside basin: initial ∉ B.
            if state_in_basin(&cones, initial) {
                return false;
            }
            // (d) Joint backward closure under EVERY FlatBlock and EVERY CallNode body.
            let verify_budget = cones.len().saturating_mul(16).max(256);
            for ops in &blocks {
                let Some(pulled) = pullback_prog(ops, &cones, verify_budget) else {
                    return false;
                };
                if !pulled.iter().all(|p| cones.iter().any(|c| cone_subsumes(c, p))) {
                    return false;
                }
            }
            true
        }
    }
}

// ============================================================================
// Zero-Axiom Lean 4.36.0 Emitter for `DirectCallPreservingBasin`
// ============================================================================

use blind_ir::past::PastExpr;
use core::fmt::Write;

use crate::l0::past_basin::BackwardBasinConeSpec;
use crate::proof_cert::hier_past_lean4::{dedup_guards, CompiledItem};
use crate::proof_cert::hier_past_lean4_emit::fmt_add_mult;

fn wrap_disj(inner: &str, idx: usize, total: usize) -> String {
    if total <= 1 {
        return inner.to_string();
    }
    (0..idx).fold(
        if idx + 1 == total { inner.to_string() } else { format!("Or.inl ({inner})") },
        |acc, _| format!("Or.inr ({acc})"),
    )
}

fn and_omega(n: usize) -> String {
    if n <= 1 { "omega".into() } else { format!("exact ⟨{}⟩", vec!["by omega"; n].join(", ")) }
}

fn emit_disj_cases(s: &mut String, hyp: &str, n: usize, arm: impl Fn(usize, &str) -> String) {
    if n == 1 {
        let _ = writeln!(s, "  {}\n", arm(0, hyp));
        return;
    }
    for q in 0..n {
        let ind = " ".repeat(2 + 2 * q);
        if q + 1 < n {
            let _ = writeln!(s, "{ind}cases {hyp} with\n{ind}| inl h{q} => {}\n{ind}| inr {hyp} =>", arm(q, &format!("h{q}")));
        } else {
            let _ = writeln!(s, "{ind}{}\n", arm(q, hyp));
        }
    }
}

fn fmt_int_linexpr(st: &str, terms: &[(usize, i64)]) -> String {
    if terms.is_empty() {
        return "(0 : Int)".into();
    }
    let mut out = String::new();
    for (idx, &(v, c)) in terms.iter().enumerate() {
        let abs = c.unsigned_abs();
        let term = if abs == 1 { format!("({st}.x{v} : Int)") } else { format!("({abs} : Int) * ({st}.x{v} : Int)") };
        if idx == 0 {
            if c < 0 { out.push_str(&format!("-({term})")); } else { out.push_str(&term); }
        } else if c < 0 {
            out.push_str(&format!(" - {term}"));
        } else {
            out.push_str(&format!(" + {term}"));
        }
    }
    out
}

fn format_cone_clauses(st: &str, width: usize, spec: &BackwardBasinConeSpec) -> Vec<String> {
    let mut cl = Vec::new();
    for v in 0..width {
        if (spec.zero_mask >> v) & 1 != 0 { cl.push(format!("{st}.x{v} = 0")); }
        if (spec.pos_mask >> v) & 1 != 0 { cl.push(format!("{st}.x{v} > 0")); }
    }
    for (coeffs, strict) in &spec.ineqs {
        let terms: Vec<(usize, i64)> = coeffs.iter().copied().enumerate().filter(|&(_, c)| c != 0).collect();
        cl.push(format!("{} {} (0 : Int)", fmt_int_linexpr(st, &terms), if *strict { ">" } else { ">=" }));
    }
    if cl.is_empty() { cl.push("True".into()); }
    cl
}

fn fmt_state_update(st: &str, updates: &[(usize, String)]) -> String {
    let body = updates.iter().map(|(v, e)| format!("x{v} := {e}")).collect::<Vec<_>>().join(", ");
    format!("{{ {st} with {body} }}")
}

fn emit_state_op_def(s: &mut String, width: usize, op_idx: usize, op: &CompactOp) {
    let guards = dedup_guards(op);
    let mut mults = vec![0usize; width];
    for &t in op.target_slice() { mults[t as usize] += 1; }
    let _ = writeln!(s, "def stepOp{op_idx} (st : State) : State :=");
    let mut ind = "  ".to_string();
    for &g in &guards {
        let _ = writeln!(s, "{ind}if st.x{g} > 0 then");
        ind.push_str("  ");
    }
    if op.nsrc == 1 {
        let s0 = op.sources[0] as usize;
        let amt = format!("st.x{s0}");
        let ups: Vec<(usize, String)> = (0..width)
            .filter(|&v| v == s0 || mults[v] > 0)
            .map(|v| {
                let base = if v == s0 { "0".into() } else { format!("st.x{v}") };
                (v, fmt_add_mult(&base, &amt, mults[v]))
            })
            .collect();
        let _ = writeln!(s, "{ind}{}", if ups.is_empty() { "st".into() } else { fmt_state_update("st", &ups) });
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let branch = |lo: usize, hi: usize| {
            let amt = format!("st.x{lo}");
            let ups: Vec<(usize, String)> = (0..width)
                .filter(|&v| v == lo || v == hi || mults[v] > 0)
                .map(|v| {
                    let base = if v == lo { "0".into() } else if v == hi { format!("(st.x{hi} - st.x{lo})") } else { format!("st.x{v}") };
                    (v, fmt_add_mult(&base, &amt, mults[v]))
                })
                .collect();
            fmt_state_update("st", &ups)
        };
        let _ = writeln!(s, "{ind}if st.x{a} ≤ st.x{b} then {}\n{ind}else {}", branch(a, b), branch(b, a));
    }
    for depth in (0..guards.len()).rev() {
        let _ = writeln!(s, "{}else st", "  ".repeat(depth + 1));
    }
    let _ = writeln!(s);
}

#[derive(Clone, Copy)]
enum BranchKind {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
}

fn branch_eq_prop(op: &CompactOp, width: usize, prev: &str, next: &str, br: BranchKind) -> String {
    let mut mults = vec![0usize; width];
    for &t in op.target_slice() { mults[t as usize] += 1; }
    (0..width)
        .map(|v| {
            let rhs = match br {
                BranchKind::Unchanged => format!("{prev}.x{v}"),
                BranchKind::FireOne(s0) => {
                    let base = if v == s0 { "0".into() } else { format!("{prev}.x{v}") };
                    fmt_add_mult(&base, &format!("{prev}.x{s0}"), mults[v])
                }
                BranchKind::FireDelta(lo, hi) => {
                    let base = if v == lo { "0".into() } else if v == hi { format!("({prev}.x{hi} - {prev}.x{lo})") } else { format!("{prev}.x{v}") };
                    fmt_add_mult(&base, &format!("{prev}.x{lo}"), mults[v])
                }
            };
            format!("{next}.x{v} = {rhs}")
        })
        .collect::<Vec<_>>()
        .join(" ∧ ")
}

fn classify_leaf(post_cone: &PastCone, pre_cone: &PastCone, vals: &[PastExpr; MAX_PAST_VARS], basin_cones: &[PastCone]) -> Option<Option<usize>> {
    let k = post_cone.k;
    let mut acc = pre_cone.clone();
    for (v, &expr) in vals.iter().enumerate().take(k) {
        if (post_cone.zero_mask >> v) & 1 != 0 {
            match acc.with_eq_zero(expr) { Ok(Some(n)) => acc = n, Ok(None) => return Some(None), Err(_) => return None }
        }
        if (post_cone.pos_mask >> v) & 1 != 0 {
            match acc.with_ineq(expr, true) { Ok(Some(n)) => acc = n, Ok(None) => return Some(None), Err(_) => return None }
        }
    }
    for &(u, strict) in &post_cone.ineqs {
        let mut pulled = PastExpr::ZERO;
        for (v, &expr) in vals.iter().enumerate().take(k) {
            if u.c[v] != 0 { pulled = pulled.add_scaled(&expr, u.c[v], k)?; }
        }
        match acc.with_ineq(pulled, strict) { Ok(Some(n)) => acc = n, Ok(None) => return Some(None), Err(_) => return None }
    }
    basin_cones.iter().position(|c| cone_subsumes(c, &acc)).map(Some)
}

#[allow(clippy::too_many_arguments)]
fn emit_block_branch(
    s: &mut String,
    ops: &[(usize, CompactOp)],
    width: usize,
    q: usize,
    basin_cones: &[PastCone],
    cone_lens: &[usize],
    idx: usize,
    gp: usize,
    pre_cone: &PastCone,
    vals: [PastExpr; MAX_PAST_VARS],
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == ops.len() {
        let n_cones = basin_cones.len();
        let _ = writeln!(s, "{ind}simp only [basinCone{q}] at hpost");
        match classify_leaf(&basin_cones[q], pre_cone, &vals, basin_cones) {
            Some(None) => { let _ = writeln!(s, "{ind}omega"); }
            Some(Some(tgt)) => {
                let prf = format!("by simp only [basinCone{tgt}]; {}", and_omega(cone_lens[tgt]));
                let _ = writeln!(s, "{ind}unfold inBasin\n{ind}exact {}", wrap_disj(&prf, tgt, n_cones));
            }
            None => {
                let mut arms = vec!["(omega)".to_string()];
                for (tgt, &len) in cone_lens.iter().enumerate() {
                    let prf = format!("by simp only [basinCone{tgt}]; {}", and_omega(len));
                    arms.push(format!("(unfold inBasin; exact {})", wrap_disj(&prf, tgt, n_cones)));
                }
                let _ = writeln!(s, "{ind}first | {}", arms.join(" | "));
            }
        }
        return;
    }

    let (op_id, op) = ops[idx];
    let guards = dedup_guards(&op);
    let prev = if idx == 0 { "st".into() } else { format!("s{idx}") };
    let next = format!("s{}", idx + 1);
    if gp == 0 { let _ = writeln!(s, "{ind}unfold stepOp{op_id} at h{idx}"); }
    let rfl_tac = if width <= 1 { "rfl".into() } else { format!("exact ⟨{}⟩", vec!["rfl"; width].join(", ")) };
    let finish = |s: &mut String, pad: &str, br: BranchKind, nc: &PastCone, nv: [PastExpr; MAX_PAST_VARS], ni: usize| {
        let eqs = branch_eq_prop(&op, width, &prev, &next, br);
        let _ = writeln!(s, "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {rfl_tac}\n{pad}clear h{idx}");
        emit_block_branch(s, ops, width, q, basin_cones, cone_lens, idx + 1, 0, nc, nv, ni);
    };

    if gp < guards.len() {
        let g = guards[gp];
        let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
        match pre_cone.with_ineq(vals[g], true) {
            Ok(None) => { let _ = writeln!(s, "{ind}  omega"); }
            Ok(Some(c)) => emit_block_branch(s, ops, width, q, basin_cones, cone_lens, idx, gp + 1, &c, vals, ind_n + 2),
            Err(_) => emit_block_branch(s, ops, width, q, basin_cones, cone_lens, idx, gp + 1, pre_cone, vals, ind_n + 2),
        }
        let _ = writeln!(s, "{ind}·");
        match pre_cone.with_eq_zero(vals[g]) {
            Ok(None) => { let _ = writeln!(s, "{ind}  omega"); }
            Ok(Some(c)) => finish(s, &format!("{ind}  "), BranchKind::Unchanged, &c, vals, ind_n + 2),
            Err(_) => finish(s, &format!("{ind}  "), BranchKind::Unchanged, pre_cone, vals, ind_n + 2),
        }
        return;
    }

    if op.nsrc == 1 {
        let s0 = op.sources[0] as usize;
        let (mut nv, amt) = (vals, vals[s0]);
        nv[s0] = PastExpr::ZERO;
        for &t in op.target_slice() {
            if let Some(sum) = nv[t as usize].add(&amt, width) { nv[t as usize] = sum; }
        }
        finish(s, &ind, BranchKind::FireOne(s0), pre_cone, nv, ind_n);
        return;
    }

    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
    let diff = vals[b].sub(&vals[a], width);
    let _ = writeln!(s, "{ind}split at h{idx}");
    let arms = [
        (a, b, diff.map(|d| pre_cone.with_ineq(d, false))),
        (b, a, diff.and_then(|d| d.neg(width)).map(|nd| pre_cone.with_ineq(nd, true))),
    ];
    for (lo, hi, res) in arms {
        let _ = writeln!(s, "{ind}·");
        let (mut nv, amt) = (vals, vals[lo]);
        nv[lo] = PastExpr::ZERO;
        if let Some(rem) = nv[hi].sub(&amt, width) { nv[hi] = rem; }
        for &t in op.target_slice() {
            if let Some(sum) = nv[t as usize].add(&amt, width) { nv[t as usize] = sum; }
        }
        match res {
            Some(Ok(None)) => { let _ = writeln!(s, "{ind}  omega"); }
            Some(Ok(Some(c))) => finish(s, &format!("{ind}  "), BranchKind::FireDelta(lo, hi), &c, nv, ind_n + 2),
            _ => finish(s, &format!("{ind}  "), BranchKind::FireDelta(lo, hi), pre_cone, nv, ind_n + 2),
        }
    }
}

fn emit_block_closed_lemmas(
    s: &mut String,
    tag: &str,
    fn_name: &str,
    ops: &[(usize, CompactOp)],
    width: usize,
    basin_cones: &[PastCone],
    cone_lens: &[usize],
) {
    let n_cones = basin_cones.len();
    let full = PastCone::full_nonneg(width);
    let mut id_vals = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in id_vals.iter_mut().enumerate().take(width) { *slot = PastExpr::unit(i); }
    for q in 0..n_cones {
        let _ = writeln!(s, "theorem {tag}_back_{q} (st : State) (hpost : basinCone{q} ({fn_name} st)) : inBasin st := by");
        if ops.is_empty() {
            let _ = writeln!(s, "  unfold {fn_name} at hpost\n  unfold inBasin\n  exact {}\n", wrap_disj("hpost", q, n_cones));
        } else {
            let _ = writeln!(s, "  revert hpost\n  unfold {fn_name}");
            for (i, &(op_id, _)) in ops.iter().enumerate() {
                let src = if i == 0 { "st".into() } else { format!("s{i}") };
                let _ = writeln!(s, "  generalize h{i} : stepOp{op_id} {src} = s{}", i + 1);
            }
            let _ = writeln!(s, "  intro hpost");
            emit_block_branch(s, ops, width, q, basin_cones, cone_lens, 0, 0, &full, id_vals, 2);
            let _ = writeln!(s);
        }
    }
    let _ = writeln!(s, "theorem {tag}_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin ({fn_name} st) := by\n  intro hpost\n  apply h\n  simp only [inBasin] at hpost");
    emit_disj_cases(s, "hpost", n_cones, |q, hv| format!("exact {tag}_back_{q} st {hv}"));
}

pub(crate) fn emit_direct_hier_basin_lean4(
    width: usize,
    sv: usize,
    initial: &[Nat],
    compiled: &[CompiledItem],
    basin_cert: &BackwardBasinCert,
    theorem_name: &str,
) -> Option<String> {
    let basin_cones: Vec<PastCone> = basin_cert.cones.iter().map(|spec| spec_to_past_cone(spec, width)).collect::<Option<Vec<_>>>()?;
    let n_cones = basin_cones.len();
    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "-- Blind v2.3.0 Zero-Axiom Lean 4.36.0 Certificate: Hierarchical Axiom 18 (DirectCallPreservingBasin)\n\
         -- Pure Lean 4 core (zero axiom, zero sorry, zero admit, zero Mathlib, zero native_decide).\n\
         namespace BlindHierBasin\n\nset_option linter.unusedVariables false\n\nstructure State where"
    );
    for v in 0..width { let _ = writeln!(s, "  x{v} : Nat"); }
    let init_fields = (0..width).map(|v| format!("x{v} := {}", initial[v].to_decimal_string())).collect::<Vec<_>>().join(", ");
    let _ = writeln!(s, "\ndef initState : State := {{ {init_fields} }}\n");

    let mut item_fns: Vec<String> = Vec::with_capacity(compiled.len());
    for (idx, item) in compiled.iter().enumerate() {
        match item {
            CompiledItem::Flat(ops) => {
                for &(op_id, op) in ops { emit_state_op_def(&mut s, width, op_id, &op); }
                let e = ops.iter().fold("st".to_string(), |acc, &(id, _)| format!("stepOp{id} ({acc})"));
                let fname = format!("stepFlat{idx}");
                let _ = writeln!(s, "def {fname} (st : State) : State :=\n  {e}\n");
                item_fns.push(fname);
            }
            CompiledItem::Call(call) => {
                for &(op_id, op) in &call.body { emit_state_op_def(&mut s, width, op_id, &op); }
                let (cid, t) = (call.id, call.timer);
                let be = call.body.iter().fold("st".to_string(), |acc, &(id, _)| format!("stepOp{id} ({acc})"));
                let _ = writeln!(s, "def stepBody{cid} (st : State) : State :=\n  {be}\n");
                let upd = |base: &str, dn: &str| {
                    let mut u = vec![(t, format!("{base}.x{t} - {dn}"))];
                    if let Some(c) = call.counter { u.push((c, format!("{base}.x{c} + {dn}"))); }
                    fmt_state_update(base, &u)
                };
                if let Some(g) = call.guard {
                    let _ = writeln!(
                        s,
                        "def iterBody{cid} : Nat → Nat → State → State × Nat\n  | 0, done, st => (st, done)\n  | n + 1, done, st => if st.x{g} > 0 then iterBody{cid} n (done + 1) (stepBody{cid} st) else (st, done)\n\ndef stepCall{cid} (st : State) : State :=\n  if st.x{t} > 0 ∧ st.x{g} > 0 then\n    let res := iterBody{cid} st.x{t} 0 st\n    {}\n  else st\n",
                        upd("res.1", "res.2")
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "def iterBody{cid} : Nat → State → State\n  | 0, st => st\n  | n + 1, st => iterBody{cid} n (stepBody{cid} st)\n\ndef stepCall{cid} (st : State) : State :=\n  if st.x{t} > 0 then\n    let res := iterBody{cid} st.x{t} st\n    {}\n  else st\n",
                        upd("res", &format!("st.x{t}"))
                    );
                }
                item_fns.push(format!("stepCall{cid}"));
            }
        }
    }

    let reg_e = item_fns.iter().fold("st".to_string(), |acc, f| format!("{f} ({acc})"));
    let _ = writeln!(s, "def stepRegion (st : State) : State :=\n  {reg_e}\n\ndef runRegion : Nat → State → State\n  | 0, st => st\n  | n + 1, st => runRegion n (stepRegion st)\n");

    let mut cone_lens = Vec::with_capacity(n_cones);
    for (q, spec) in basin_cert.cones.iter().enumerate() {
        let cl = format_cone_clauses("st", width, spec);
        cone_lens.push(cl.len());
        let _ = writeln!(s, "def basinCone{q} (st : State) : Prop :=\n  {}\n", cl.join(" ∧ "));
    }
    let disj = (0..n_cones).map(|q| format!("basinCone{q} st")).collect::<Vec<_>>().join(" ∨ ");
    let _ = writeln!(s, "def inBasin (st : State) : Prop :=\n  {disj}\n");
    let _ = writeln!(s, "theorem init_not_in_basin : ¬ inBasin initState := by\n  intro h\n  simp only [inBasin] at h");
    emit_disj_cases(&mut s, "h", n_cones, |q, hv| format!("simp only [basinCone{q}, initState] at {hv}; omega"));

    let cone_names = (0..n_cones).map(|q| format!("basinCone{q}")).collect::<Vec<_>>().join(", ");
    let mut item_closed: Vec<String> = Vec::with_capacity(compiled.len());
    for (idx, item) in compiled.iter().enumerate() {
        match item {
            CompiledItem::Flat(ops) => {
                let tag = format!("flat{idx}");
                emit_block_closed_lemmas(&mut s, &tag, &format!("stepFlat{idx}"), ops, width, &basin_cones, &cone_lens);
                item_closed.push(format!("{tag}_closed"));
            }
            CompiledItem::Call(call) => {
                let (cid, tag) = (call.id, format!("body{}", call.id));
                emit_block_closed_lemmas(&mut s, &tag, &format!("stepBody{cid}"), &call.body, width, &basin_cones, &cone_lens);
                if call.guard.is_some() {
                    let _ = writeln!(
                        s,
                        "theorem iterBody{cid}_closed (n done : Nat) (st : State) (h : ¬ inBasin st) : ¬ inBasin (iterBody{cid} n done st).1 := by\n  induction n generalizing done st with\n  | zero => exact h\n  | succ m ih =>\n    unfold iterBody{cid}; split\n    · exact ih (done + 1) (stepBody{cid} st) ({tag}_closed st h)\n    · exact h\n\ntheorem stepCall{cid}_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepCall{cid} st) := by\n  unfold stepCall{cid}; split\n  · have hb := iterBody{cid}_closed st.x{} 0 st h\n    intro hpost; apply hb; simpa only [inBasin, {cone_names}] using hpost\n  · exact h\n",
                        call.timer
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "theorem iterBody{cid}_closed (n : Nat) (st : State) (h : ¬ inBasin st) : ¬ inBasin (iterBody{cid} n st) := by\n  induction n generalizing st with\n  | zero => exact h\n  | succ m ih => exact ih (stepBody{cid} st) ({tag}_closed st h)\n\ntheorem stepCall{cid}_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepCall{cid} st) := by\n  unfold stepCall{cid}; split\n  · have hb := iterBody{cid}_closed st.x{} st h\n    intro hpost; apply hb; simpa only [inBasin, {cone_names}] using hpost\n  · exact h\n",
                        call.timer
                    );
                }
                item_closed.push(format!("stepCall{cid}_closed"));
            }
        }
    }

    let _ = writeln!(s, "theorem stepRegion_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepRegion st) := by\n  unfold stepRegion");
    let (mut expr, mut hname) = ("st".to_string(), "h".to_string());
    for (idx, (fname, cname)) in item_fns.iter().zip(&item_closed).enumerate() {
        let next_h = format!("hi{idx}");
        let _ = writeln!(s, "  have {next_h} := {cname} ({expr}) {hname}");
        expr = format!("{fname} ({expr})");
        hname = next_h;
    }
    let _ = writeln!(s, "  exact {hname}\n");

    let root = PastCone::with_zero_var(width, sv);
    let r_idx = basin_cones.iter().position(|c| cone_subsumes(c, &root))?;
    let root_prf = format!("by simp only [basinCone{r_idx}]; {}", and_omega(cone_lens[r_idx]));
    let _ = writeln!(
        s,
        "theorem not_in_basin_runRegion (t : Nat) (st : State) (h : ¬ inBasin st) : ¬ inBasin (runRegion t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepRegion st) (stepRegion_closed st h)\n\ntheorem not_in_basin_implies_pos (st : State) (h : ¬ inBasin st) : st.x{sv} > 0 := by\n  by_cases hz : st.x{sv} = 0\n  · exfalso; apply h; unfold inBasin; exact {}\n  · omega\n\ntheorem {theorem_name} (t : Nat) : (runRegion t initState).x{sv} > 0 :=\n  not_in_basin_implies_pos _ (not_in_basin_runRegion t initState init_not_in_basin)\n\nend BlindHierBasin",
        wrap_disj(&root_prf, r_idx, n_cones)
    );
    Some(s)
}
