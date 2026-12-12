//! Deterministic parallel execution engine for Brion-Barvinok Ehrhart computations.
//!
//! Uses `std::thread::scope` gated cleanly behind `#[cfg(not(target_arch = "wasm32"))]`
//! with an identical sequential fallback on `wasm32` (zero external crates, zero floats).
//!
//! Guarantees **100% bit-for-bit determinism** (`parallel = true` == `parallel = false`):
//! - Orbit decompositions and unimodular cone lists are reassembled in exact
//!   `(orbit_idx, member_idx, cone_idx)` order.
//! - Fused per-cone Todd product + Laurent extraction sums canonical reduced `Rat`
//!   values (`gcd(|num|, den) == 1, den > 0`) in deterministic chunk index order.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicUsize, Ordering};

use blind_bigint::SignedInt;
use serde::{Deserialize, Serialize};

use crate::barvinok::{
    barvinok_decompose_polar_simplex, eval_cone_chunk, triangulate_polar_cone, UnimodularCone,
};
use crate::polytope::ProjectedPolytope;
use crate::{mat_vec_signed, Rat};

/// Execution options for exact Ehrhart polynomial / quasi-polynomial computation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EhrhartOptions {
    /// Enable deterministic multi-threaded Barvinok decomposition & cone evaluation
    /// on native targets (`wasm32` always uses the identical sequential path).
    pub parallel: bool,
}

impl Default for EhrhartOptions {
    fn default() -> Self {
        Self { parallel: true }
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[inline]
fn cone_worker_count(n_cones: usize, d: usize, parallel: bool) -> usize {
    if !parallel || n_cones < 4 || n_cones.saturating_mul(d * d) < 512 {
        return 1;
    }
    let hw = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1);
    hw.min(n_cones / 4).clamp(1, 8)
}

/// Evaluates `f(0..n)` in parallel when enabled on native targets, preserving exact `0..n` order.
fn par_try_eval_indexed<T, F>(n: usize, parallel: bool, f: F) -> Result<Vec<T>, String>
where
    T: Send,
    F: Fn(usize) -> Result<T, String> + Sync,
{
    if n == 0 {
        return Ok(Vec::new());
    }
    #[cfg(not(target_arch = "wasm32"))]
    if parallel && n >= 2 {
        let nw = std::thread::available_parallelism()
            .map(|p| p.get())
            .unwrap_or(1)
            .min(n)
            .clamp(1, 8);
        if nw > 1 {
            let cursor = AtomicUsize::new(0);
            let mut slots: Vec<Option<Result<T, String>>> = (0..n).map(|_| None).collect();
            let f_ref = &f;
            let cursor_ref = &cursor;
            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(nw);
                for _ in 0..nw {
                    handles.push(s.spawn(move || {
                        let mut local = Vec::new();
                        loop {
                            let idx = cursor_ref.fetch_add(1, Ordering::Relaxed);
                            if idx >= n {
                                break;
                            }
                            local.push((idx, f_ref(idx)));
                        }
                        local
                    }));
                }
                for h in handles {
                    for (idx, val) in h.join().expect("ehrhart worker panicked") {
                        slots[idx] = Some(val);
                    }
                }
            });
            let mut out = Vec::with_capacity(n);
            for slot in slots {
                out.push(slot.expect("all slots populated")?);
            }
            return Ok(out);
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = parallel;

    let mut out = Vec::with_capacity(n);
    for idx in 0..n {
        out.push(f(idx)?);
    }
    Ok(out)
}

/// `(all_cones, cones_per_orbit)` returned by orbit-level unimodular decomposition.
pub(crate) type OrbitCones = (Vec<(usize, UnimodularCone)>, Vec<usize>);

/// Deterministically decomposes all vertex symmetry orbits into signed unimodular primal cones,
/// returning `(all_cones, cones_per_orbit)` in exact `(orbit_idx, member_idx, cone_idx)` order.
pub(crate) fn decompose_orbits_par(
    projected: &ProjectedPolytope,
    parallel: bool,
) -> Result<OrbitCones, String> {
    let d = projected.dim;
    let n_orbits = projected.orbits.len();

    let decompose_one_orbit = |orbit_idx: usize,
                               inner_par: bool|
     -> Result<(usize, Vec<(usize, UnimodularCone)>), String> {
        let orbit = &projected.orbits[orbit_idx];
        let rep = &projected.vertices[orbit.rep];
        let simplices = triangulate_polar_cone(d, &rep.polar_rays)?;
        let decomps = par_try_eval_indexed(
            simplices.len(),
            inner_par && simplices.len() >= 4 && d >= 5,
            |si| barvinok_decompose_polar_simplex(simplices[si].clone()),
        )?;
        let mut rep_unimodular: Vec<UnimodularCone> = Vec::new();
        for dec in decomps {
            rep_unimodular.extend(dec);
        }
        let rep_count = rep_unimodular.len();

        let mut transported = Vec::with_capacity(orbit.members.len() * rep_count);
        for (v_idx, m_mat) in &orbit.members {
            if *v_idx == orbit.rep {
                for cone in &rep_unimodular {
                    transported.push((*v_idx, cone.clone()));
                }
            } else {
                for cone in &rep_unimodular {
                    let mapped_rays: Vec<Vec<SignedInt>> =
                        cone.rays.iter().map(|u| mat_vec_signed(m_mat, u)).collect();
                    transported.push((
                        *v_idx,
                        UnimodularCone {
                            sign: cone.sign,
                            rays: mapped_rays,
                        },
                    ));
                }
            }
        }
        Ok((rep_count, transported))
    };

    let orbit_results = if parallel && n_orbits >= 2 && d >= 4 {
        par_try_eval_indexed(n_orbits, true, |oi| decompose_one_orbit(oi, false))?
    } else {
        let mut res = Vec::with_capacity(n_orbits);
        for oi in 0..n_orbits {
            res.push(decompose_one_orbit(oi, parallel)?);
        }
        res
    };

    let mut cones_per_orbit = Vec::with_capacity(n_orbits);
    let mut all_cones = Vec::new();
    for (rep_count, transported) in orbit_results {
        cones_per_orbit.push(rep_count);
        all_cones.extend(transported);
    }
    Ok((all_cones, cones_per_orbit))
}

/// Fused deterministic parallel Todd product + Laurent extraction across unimodular cones.
#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_cones_par(
    projected: &ProjectedPolytope,
    all_cones: &[(usize, UnimodularCone)],
    vertex_is_int: &[bool],
    q1: usize,
    lambda: &[SignedInt],
    todd: &[Rat],
    inv_fact: &[Rat],
    parallel: bool,
) -> Result<(Vec<Vec<Rat>>, bool), String> {
    let d = projected.dim;
    let neg_one_pow_d = if d % 2 == 1 { -1i64 } else { 1i64 };

    #[cfg(not(target_arch = "wasm32"))]
    let (coeffs_by_r0, polar_by_r0) = {
        let nw = cone_worker_count(all_cones.len(), d, parallel);
        if nw > 1 {
            let chunk_size = all_cones.len().div_ceil(nw).max(1);
            let mut partials = Vec::with_capacity(nw);
            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(nw);
                for chunk in all_cones.chunks(chunk_size) {
                    handles.push(s.spawn(move || {
                        eval_cone_chunk(
                            d,
                            neg_one_pow_d,
                            q1,
                            projected,
                            vertex_is_int,
                            chunk,
                            lambda,
                            todd,
                            inv_fact,
                        )
                    }));
                }
                for h in handles {
                    partials.push(h.join().expect("ehrhart cone worker panicked"));
                }
            });
            let mut total_c = vec![vec![Rat::ZERO; d + 1]; q1];
            let mut total_p = vec![vec![Rat::ZERO; d]; q1];
            for res in partials {
                let (lc, lp) = res?;
                for r0 in 0..q1 {
                    for k in 0..=d {
                        if !lc[r0][k].is_zero() {
                            total_c[r0][k] = total_c[r0][k].add_ref(&lc[r0][k]);
                        }
                    }
                    for deg in 0..d {
                        if !lp[r0][deg].is_zero() {
                            total_p[r0][deg] = total_p[r0][deg].add_ref(&lp[r0][deg]);
                        }
                    }
                }
            }
            (total_c, total_p)
        } else {
            eval_cone_chunk(
                d,
                neg_one_pow_d,
                q1,
                projected,
                vertex_is_int,
                all_cones,
                lambda,
                todd,
                inv_fact,
            )?
        }
    };
    #[cfg(target_arch = "wasm32")]
    let (coeffs_by_r0, polar_by_r0) = {
        let _ = parallel;
        eval_cone_chunk(
            d,
            neg_one_pow_d,
            q1,
            projected,
            vertex_is_int,
            all_cones,
            lambda,
            todd,
            inv_fact,
        )?
    };

    let polar_ok = polar_by_r0.iter().all(|p| p.iter().all(Rat::is_zero));
    Ok((coeffs_by_r0, polar_ok))
}
