//! Row-level parametric certificate caching (`BackwardBasin`, `FarkasDual`,
//! `PositiveRegimeLock`, `ConeRouterLock`, `NoReachableConsumer`) and hypercube
//! disjointness checks for `fate.rs` and `fate_morton.rs`.

use blind_bigint::{Nat, SignedInt};
use blind_core::l0::{ConeRouterCert, PositiveRegimeCert};
use blind_core::literal::{step_ops_nat, try_step_ops_u64};
use blind_core::proof_cert::{ProofAxiom, ProofCertificate};
use blind_ir::past::{compute_backward_basin, state_in_basin, PastCone, MAX_PAST_VARS};
use blind_ir::CompactOp;

use crate::morton::MortonChunk;

const MAX_CACHED_CONES: usize = 4;
const MAX_CACHED_TRANSIENT: u64 = 16;

/// Cached verified `PositiveRegimeLock` certificate reusable across all columns of a row
/// sharing the same non-core guard polarity.
#[derive(Clone, Debug)]
struct CachedPositiveRegime {
    cert: PositiveRegimeCert,
    non_core_guard_mask: u64,
    expected_guard_nz: u64,
}

/// Cached verified `ConeRouterLock` certificate reusable across all columns of a row
/// sharing the same non-core guard polarity.
#[derive(Clone, Debug)]
struct CachedConeRouter {
    cert: ConeRouterCert,
    non_core_guard_mask: u64,
    expected_guard_nz: u64,
}

/// Per-row parametric `ProvedNever` cache amortized across all columns of a row.
#[derive(Default)]
pub struct ParametricRowCache {
    /// Lazily computed exact backward halting basin (`Some(Some(cones))` when saturated).
    backward_basin: Option<Option<Vec<PastCone>>>,
    /// Universal Farkas dual vectors `y` (`y[0] > 0`, `y[1..] <= 0`, `y . delta(op) >= 0`).
    pub(crate) cached_farkas: Vec<Vec<i64>>,
    cached_regimes: Vec<CachedPositiveRegime>,
    cached_routers: Vec<CachedConeRouter>,
}

impl ParametricRowCache {
    /// Lazily compute the bounded backward halting basin once per row (when `width <= 12`).
    pub fn ensure_backward_basin(
        &mut self,
        ops: &[CompactOp],
        width: usize,
    ) -> Option<&[PastCone]> {
        if self.backward_basin.is_none() {
            let computed = if width > 0 && width <= MAX_PAST_VARS && !ops.is_empty() {
                let res = compute_backward_basin(ops, width, 0, 6, 32);
                res.saturated.then_some(res.cones)
            } else {
                None
            };
            self.backward_basin = Some(computed);
        }
        self.backward_basin.as_ref()?.as_deref()
    }

    /// Record any parametric witness from a verified `ProofCertificate`.
    pub fn record_certificate(
        &mut self,
        ops: &[CompactOp],
        width: usize,
        x0: &[Nat],
        cert: &ProofCertificate,
    ) {
        self.record_axiom(ops, width, x0, &cert.axiom);
    }

    fn record_axiom(&mut self, ops: &[CompactOp], width: usize, x0: &[Nat], axiom: &ProofAxiom) {
        match axiom {
            ProofAxiom::FarkasDual { y, .. } => {
                if self.cached_farkas.len() < MAX_CACHED_CONES
                    && !self.cached_farkas.contains(y)
                    && is_universal_farkas(y, ops)
                {
                    self.cached_farkas.push(y.clone());
                }
            }
            ProofAxiom::SinkProjected { kept_vars, inner } => {
                if let ProofAxiom::FarkasDual { y, .. } = inner.as_ref() {
                    if y.len() == kept_vars.len() {
                        let mut full = vec![0i64; width];
                        for (&kv, &yv) in kept_vars.iter().zip(y.iter()) {
                            if kv < width {
                                full[kv] = yv;
                            }
                        }
                        if self.cached_farkas.len() < MAX_CACHED_CONES
                            && !self.cached_farkas.contains(&full)
                            && is_universal_farkas(&full, ops)
                        {
                            self.cached_farkas.push(full);
                        }
                    }
                }
            }
            ProofAxiom::PositiveRegimeLock(reg)
                if width <= 64
                    && reg.stop_var == 0
                    && reg.transient_steps <= MAX_CACHED_TRANSIENT
                    && self.cached_regimes.len() < MAX_CACHED_CONES =>
            {
                let (gm, gnz) = non_core_guard_signature(ops, &reg.core_vars, x0);
                self.cached_regimes.push(CachedPositiveRegime {
                    cert: reg.clone(),
                    non_core_guard_mask: gm,
                    expected_guard_nz: gnz,
                });
            }
            ProofAxiom::ConeRouterLock(cr)
                if width <= 64
                    && cr.stop_var == 0
                    && cr.transient_steps <= MAX_CACHED_TRANSIENT
                    && self.cached_routers.len() < MAX_CACHED_CONES =>
            {
                let (gm, gnz) = non_core_guard_signature(ops, &cr.core_vars, x0);
                self.cached_routers.push(CachedConeRouter {
                    cert: cr.clone(),
                    non_core_guard_mask: gm,
                    expected_guard_nz: gnz,
                });
            }
            ProofAxiom::BackwardBasinSaturation(bb)
                if bb.stop_var == 0 && bb.width == width && self.backward_basin.is_none() =>
            {
                let mut cones = Vec::with_capacity(bb.cones.len());
                let mut ok = true;
                for spec in &bb.cones {
                    let mut cone = PastCone {
                        k: width,
                        zero_mask: spec.zero_mask,
                        pos_mask: spec.pos_mask,
                        ineqs: Default::default(),
                    };
                    for (coeffs, strict) in &spec.ineqs {
                        if coeffs.len() != width {
                            ok = false;
                            break;
                        }
                        cone.ineqs
                            .push((blind_ir::past::PastExpr::from_slice(coeffs), *strict));
                    }
                    if !ok {
                        break;
                    }
                    cones.push(cone);
                }
                if ok && !cones.is_empty() {
                    self.backward_basin = Some(Some(cones));
                }
            }
            _ => {}
        }
    }

    /// O(1) parametric `ProvedNever` check for a `u64` state with `x0[0] > 0`.
    pub fn check_u64(&self, ops: &[CompactOp], width: usize, x0: &[u64]) -> Option<&'static str> {
        debug_assert!(!x0.is_empty() && x0[0] > 0);
        if width <= 64 {
            let nz = nz_mask_u64(x0);
            if !has_reachable_consumer_u64(ops, nz, 0) {
                return Some("NoReachableConsumer");
            }
        }
        for y in &self.cached_farkas {
            if farkas_dot_pos_u64(y, x0) {
                return Some("FarkasDual");
            }
        }
        if let Some(Some(cones)) = &self.backward_basin {
            if !state_in_basin_u64(cones, x0) {
                return Some("BackwardBasin");
            }
        }
        if width <= 64 && (!self.cached_regimes.is_empty() || !self.cached_routers.is_empty()) {
            let nz = nz_mask_u64(x0);
            for cr in &self.cached_regimes {
                if (nz & cr.non_core_guard_mask) == cr.expected_guard_nz
                    && matches_positive_regime_u64(ops, &cr.cert, x0)
                {
                    return Some("PositiveRegimeLock");
                }
            }
            for cr in &self.cached_routers {
                if (nz & cr.non_core_guard_mask) == cr.expected_guard_nz
                    && matches_cone_router_u64(ops, &cr.cert, x0)
                {
                    return Some("ConeRouterLock");
                }
            }
        }
        None
    }

    /// O(1) parametric `ProvedNever` check for an arbitrary-precision `Nat` state with `x0[0] > 0`.
    pub fn check_nat(&self, ops: &[CompactOp], width: usize, x0: &[Nat]) -> Option<&'static str> {
        debug_assert!(!x0.is_empty() && !x0[0].is_zero());
        if width <= 64 {
            let nz = nz_mask_nat(x0);
            if !has_reachable_consumer_u64(ops, nz, 0) {
                return Some("NoReachableConsumer");
            }
        }
        for y in &self.cached_farkas {
            if farkas_dot_pos_nat(y, x0) {
                return Some("FarkasDual");
            }
        }
        if let Some(Some(cones)) = &self.backward_basin {
            if !state_in_basin(cones, x0) {
                return Some("BackwardBasin");
            }
        }
        if width <= 64 && (!self.cached_regimes.is_empty() || !self.cached_routers.is_empty()) {
            let nz = nz_mask_nat(x0);
            for cr in &self.cached_regimes {
                if (nz & cr.non_core_guard_mask) == cr.expected_guard_nz
                    && matches_positive_regime_nat(ops, &cr.cert, x0)
                {
                    return Some("PositiveRegimeLock");
                }
            }
            for cr in &self.cached_routers {
                if (nz & cr.non_core_guard_mask) == cr.expected_guard_nz
                    && matches_cone_router_nat(ops, &cr.cert, x0)
                {
                    return Some("ConeRouterLock");
                }
            }
        }
        None
    }
}

#[inline]
pub(crate) fn is_universal_farkas(y: &[i64], ops: &[CompactOp]) -> bool {
    if y.is_empty() || y[0] <= 0 || y[1..].iter().any(|&v| v > 0) {
        return false;
    }
    for op in ops {
        let mut dot: i128 = 0;
        for &s in op.src_slice() {
            dot -= y[s as usize] as i128;
        }
        for &t in op.target_slice() {
            dot += y[t as usize] as i128;
        }
        if dot < 0 {
            return false;
        }
    }
    true
}

#[inline]
pub(crate) fn farkas_dot_pos_u64(y: &[i64], x: &[u64]) -> bool {
    if y.len() != x.len() {
        return false;
    }
    let mut sum: i128 = 0;
    for (&yi, &xi) in y.iter().zip(x.iter()) {
        if yi == 0 || xi == 0 {
            continue;
        }
        let Some(p) = (yi as i128).checked_mul(xi as i128) else {
            return false;
        };
        let Some(s) = sum.checked_add(p) else {
            return false;
        };
        sum = s;
    }
    sum > 0
}

pub(crate) fn farkas_dot_pos_nat(y: &[i64], x: &[Nat]) -> bool {
    if y.len() != x.len() {
        return false;
    }
    let mut sum = SignedInt::ZERO;
    for (&yi, xi) in y.iter().zip(x.iter()) {
        if yi != 0 && !xi.is_zero() {
            let term = SignedInt::from_i64(yi).mul_ref(&SignedInt::from_nat(xi));
            sum = sum.add_ref(&term);
        }
    }
    sum.is_positive()
}

#[inline]
fn nz_mask_u64(x: &[u64]) -> u64 {
    let mut m = 0u64;
    for (i, &v) in x.iter().enumerate().take(64) {
        if v != 0 {
            m |= 1u64 << i;
        }
    }
    m
}

#[inline]
fn nz_mask_nat(x: &[Nat]) -> u64 {
    let mut m = 0u64;
    for (i, v) in x.iter().enumerate().take(64) {
        if !v.is_zero() {
            m |= 1u64 << i;
        }
    }
    m
}

/// Exact O(|ops|) monotone Boolean reachability: does any reachable op consume `sv`?
#[inline]
pub(crate) fn has_reachable_consumer_u64(ops: &[CompactOp], init_nz: u64, sv: u32) -> bool {
    let mut can_pos = init_nz;
    let mut active = 0u64;
    let n = ops.len();
    if n > 64 {
        return true;
    }
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if (active >> i) & 1 != 0 || op.nsrc == 0 {
                continue;
            }
            let mut req = 0u64;
            for &s in op.src_slice() {
                req |= 1u64 << s;
            }
            for &g in op.guard_slice() {
                req |= 1u64 << g;
            }
            if (can_pos & req) == req {
                if op.src_slice().contains(&sv) {
                    return true;
                }
                active |= 1u64 << i;
                for &t in op.target_slice() {
                    can_pos |= 1u64 << t;
                }
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
}

fn non_core_guard_signature(ops: &[CompactOp], core_vars: &[usize], x0: &[Nat]) -> (u64, u64) {
    let mut core_mask = 0u64;
    for &v in core_vars {
        if v < 64 {
            core_mask |= 1u64 << v;
        }
    }
    let mut guard_mask = 0u64;
    for op in ops {
        for &g in op.guard_slice() {
            let b = 1u64 << g;
            if (core_mask & b) == 0 {
                guard_mask |= b;
            }
        }
    }
    let nz = nz_mask_nat(x0) & guard_mask;
    (guard_mask, nz)
}

#[inline]
fn cone_spec_matches_u64(
    core_vars: &[usize],
    zero_mask: u8,
    pos_mask: u8,
    ineqs: &[(Vec<i64>, bool)],
    state: &[u64],
) -> bool {
    for (ci, &v) in core_vars.iter().enumerate() {
        let val = state[v];
        if ((zero_mask >> ci) & 1 != 0) && val != 0 {
            return false;
        }
        if ((pos_mask >> ci) & 1 != 0) && val == 0 {
            return false;
        }
    }
    for (coeffs, strict) in ineqs {
        let mut dot: i128 = 0;
        let mut overflow = false;
        for (&c, &v) in coeffs.iter().zip(core_vars.iter()) {
            let val = state[v];
            if c == 0 || val == 0 {
                continue;
            }
            if let Some(s) = (c as i128)
                .checked_mul(val as i128)
                .and_then(|p| dot.checked_add(p))
            {
                dot = s;
            } else {
                overflow = true;
                break;
            }
        }
        if overflow {
            let mut sum = SignedInt::ZERO;
            for (&c, &v) in coeffs.iter().zip(core_vars.iter()) {
                if c != 0 && state[v] != 0 {
                    sum = sum.add_ref(
                        &SignedInt::from_i64(c)
                            .mul_ref(&SignedInt::from_nat(&Nat::from_u64(state[v]))),
                    );
                }
            }
            let ok = if *strict {
                sum.is_positive()
            } else {
                !sum.is_negative()
            };
            if !ok {
                return false;
            }
        } else if (*strict && dot <= 0) || (!*strict && dot < 0) {
            return false;
        }
    }
    true
}

fn cone_spec_matches_nat(
    core_vars: &[usize],
    zero_mask: u8,
    pos_mask: u8,
    ineqs: &[(Vec<i64>, bool)],
    state: &[Nat],
) -> bool {
    for (ci, &v) in core_vars.iter().enumerate() {
        let z = state[v].is_zero();
        if ((zero_mask >> ci) & 1 != 0) && !z {
            return false;
        }
        if ((pos_mask >> ci) & 1 != 0) && z {
            return false;
        }
    }
    for (coeffs, strict) in ineqs {
        let mut sum = SignedInt::ZERO;
        for (&c, &v) in coeffs.iter().zip(core_vars.iter()) {
            if c != 0 && !state[v].is_zero() {
                sum = sum.add_ref(&SignedInt::from_i64(c).mul_ref(&SignedInt::from_nat(&state[v])));
            }
        }
        let ok = if *strict {
            sum.is_positive()
        } else {
            !sum.is_negative()
        };
        if !ok {
            return false;
        }
    }
    true
}

fn matches_positive_regime_u64(ops: &[CompactOp], cert: &PositiveRegimeCert, x0: &[u64]) -> bool {
    if cone_spec_matches_u64(
        &cert.core_vars,
        cert.zero_mask,
        cert.pos_mask,
        &cert.ineqs,
        x0,
    ) {
        return true;
    }
    if cert.transient_steps == 0 {
        return false;
    }
    let mut st = x0.to_vec();
    for _ in 0..cert.transient_steps {
        if !try_step_ops_u64(ops, &mut st) || st[0] == 0 {
            return false;
        }
        if cone_spec_matches_u64(
            &cert.core_vars,
            cert.zero_mask,
            cert.pos_mask,
            &cert.ineqs,
            &st,
        ) {
            return true;
        }
    }
    false
}

fn matches_positive_regime_nat(ops: &[CompactOp], cert: &PositiveRegimeCert, x0: &[Nat]) -> bool {
    if cone_spec_matches_nat(
        &cert.core_vars,
        cert.zero_mask,
        cert.pos_mask,
        &cert.ineqs,
        x0,
    ) {
        return true;
    }
    if cert.transient_steps == 0 {
        return false;
    }
    let mut st = x0.to_vec();
    for _ in 0..cert.transient_steps {
        step_ops_nat(ops, &mut st);
        if st[0].is_zero() {
            return false;
        }
        if cone_spec_matches_nat(
            &cert.core_vars,
            cert.zero_mask,
            cert.pos_mask,
            &cert.ineqs,
            &st,
        ) {
            return true;
        }
    }
    false
}

fn matches_cone_router_u64(ops: &[CompactOp], cert: &ConeRouterCert, x0: &[u64]) -> bool {
    let hit = |st: &[u64]| {
        cert.cones.iter().any(|node| {
            cone_spec_matches_u64(
                &cert.core_vars,
                node.zero_mask,
                node.pos_mask,
                &node.ineqs,
                st,
            )
        })
    };
    if hit(x0) {
        return true;
    }
    if cert.transient_steps == 0 {
        return false;
    }
    let mut st = x0.to_vec();
    for _ in 0..cert.transient_steps {
        if !try_step_ops_u64(ops, &mut st) || st[0] == 0 {
            return false;
        }
        if hit(&st) {
            return true;
        }
    }
    false
}

fn matches_cone_router_nat(ops: &[CompactOp], cert: &ConeRouterCert, x0: &[Nat]) -> bool {
    let hit = |st: &[Nat]| {
        cert.cones.iter().any(|node| {
            cone_spec_matches_nat(
                &cert.core_vars,
                node.zero_mask,
                node.pos_mask,
                &node.ineqs,
                st,
            )
        })
    };
    if hit(x0) {
        return true;
    }
    if cert.transient_steps == 0 {
        return false;
    }
    let mut st = x0.to_vec();
    for _ in 0..cert.transient_steps {
        step_ops_nat(ops, &mut st);
        if st[0].is_zero() {
            return false;
        }
        if hit(&st) {
            return true;
        }
    }
    false
}

#[inline]
fn past_cone_contains_u64(cone: &PastCone, x: &[u64]) -> bool {
    let k = cone.k;
    for (i, &v) in x.iter().enumerate().take(k) {
        if ((cone.zero_mask >> i) & 1 != 0) && v != 0 {
            return false;
        }
        if ((cone.pos_mask >> i) & 1 != 0) && v == 0 {
            return false;
        }
    }
    for &(expr, strict) in &cone.ineqs {
        let mut dot: i128 = 0;
        let mut overflow = false;
        for (i, &v) in x.iter().enumerate().take(k) {
            let c = expr.c[i];
            if c == 0 || v == 0 {
                continue;
            }
            if let Some(s) = (c as i128)
                .checked_mul(v as i128)
                .and_then(|p| dot.checked_add(p))
            {
                dot = s;
            } else {
                overflow = true;
                break;
            }
        }
        if overflow {
            let xn: Vec<Nat> = x.iter().copied().map(Nat::from_u64).collect();
            return cone.contains_nat(&xn);
        }
        if (strict && dot <= 0) || (!strict && dot < 0) {
            return false;
        }
    }
    true
}

#[inline]
fn state_in_basin_u64(cones: &[PastCone], x: &[u64]) -> bool {
    cones.iter().any(|c| past_cone_contains_u64(c, x))
}

/// Returns `true` iff EVERY point in `chunk` is strictly disjoint from `cones`.
pub(crate) fn hypercube_disjoint_from_basin(cones: &[PastCone], chunk: &MortonChunk) -> bool {
    cones.iter().all(|c| hypercube_disjoint_from_cone(c, chunk))
}

fn hypercube_disjoint_from_cone(cone: &PastCone, chunk: &MortonChunk) -> bool {
    let k = cone.k.min(chunk.width);
    for i in 0..k {
        if ((cone.zero_mask >> i) & 1 != 0) && !chunk.base[i].is_zero() {
            return true;
        }
        if ((cone.pos_mask >> i) & 1 != 0) && chunk.base[i].is_zero() && chunk.r[i] == 0 {
            return true;
        }
    }
    for &(expr, strict) in &cone.ineqs {
        let mut hi = SignedInt::ZERO;
        for i in 0..k {
            let c = expr.c[i];
            if c == 0 {
                continue;
            }
            let bound_val = if c > 0 {
                chunk.base[i].add_u64(chunk.r[i])
            } else {
                chunk.base[i].clone()
            };
            if !bound_val.is_zero() {
                hi = hi.add_ref(&SignedInt::from_i64(c).mul_ref(&SignedInt::from_nat(&bound_val)));
            }
        }
        if hi.is_negative() || (strict && !hi.is_positive()) {
            return true;
        }
    }
    false
}

pub(crate) fn hypercube_satisfies_farkas(y: &[i64], chunk: &MortonChunk) -> bool {
    if y.len() != chunk.width || y.is_empty() || y[0] <= 0 {
        return false;
    }
    let mut lo = SignedInt::from_i64(y[0]).mul_ref(&SignedInt::from_nat(&chunk.base[0]));
    for i in 1..chunk.width {
        let yi = y[i];
        if yi == 0 {
            continue;
        }
        // Universal Farkas has yi <= 0 for i >= 1; minimize by taking max x_i = base[i] + r[i].
        let val = if yi < 0 {
            chunk.base[i].add_u64(chunk.r[i])
        } else {
            chunk.base[i].clone()
        };
        if !val.is_zero() {
            lo = lo.add_ref(&SignedInt::from_i64(yi).mul_ref(&SignedInt::from_nat(&val)));
        }
    }
    lo.is_positive()
}
