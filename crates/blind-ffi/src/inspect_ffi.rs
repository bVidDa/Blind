use blind_bigint::Nat;
use blind_codec::Limits;
use core::ffi::c_char;
use serde::Serialize;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, parse_limits, read_cstr, to_c_string, BlindPool};

#[derive(Serialize)]
struct InspectResp<'a> {
    ok: bool,
    certificate: &'a blind_core::ProgramCertificate,
}

#[derive(Serialize)]
struct ProveNeverResp<'a> {
    ok: bool,
    proven: bool,
    certificate: &'a blind_core::ProofCertificate,
    lean4: Option<String>,
    smt2: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    parametric: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean4_spec: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean4_proof: Option<String>,
}

#[derive(Serialize)]
struct ProgramResp<T> {
    ok: bool,
    program: T,
}

#[derive(Serialize)]
struct BatchResp<T> {
    ok: bool,
    programs: T,
}

#[derive(Serialize)]
struct ReportResp<T> {
    ok: bool,
    report: T,
}

#[derive(Serialize)]
struct SummaryResp<T> {
    ok: bool,
    summary: T,
}

fn serialize_c_json<T: Serialize>(resp: &T) -> *mut c_char {
    match serde_json::to_string(resp) {
        Ok(s) => to_c_string(s),
        Err(e) => err_json(format!("serialize error: {e}")),
    }
}

/// Inspect a PID structurally (simulation-free) via a live `BlindPool` handle.
/// `quotient_budget < 0` uses the default guard-relevant ROBDD variable cap (8).
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer from `blind_pool_new`.
/// `pid_dec` and optional `limits_json` must be valid NUL-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_inspect_json(
    pool_ptr: *mut BlindPool,
    pid_dec: *const c_char,
    limits_json: *const c_char,
    quotient_budget: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let pid_str = match read_cstr(pid_dec) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let pid = match Nat::from_decimal_str(pid_str) {
            Ok(n) if !n.is_zero() => n,
            Ok(_) => return err_json("pid must be >= 1"),
            Err(e) => return err_json(format!("invalid pid: {e}")),
        };
        let limits: Limits = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(&e),
        };
        let qb = (quotient_budget >= 0).then_some(quotient_budget as usize);
        let bp = &mut *pool_ptr;
        match bp.pool.inspect(&pid, &limits, qb) {
            Ok(cert) => {
                let resp = InspectResp {
                    ok: true,
                    certificate: &cert,
                };
                match serde_json::to_string(&resp) {
                    Ok(s) => to_c_string(s),
                    Err(e) => err_json(format!("serialize error: {e}")),
                }
            }
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_pool_inspect_json"))
}

/// Inspect an already-analyzed `program_id` structurally via a live `BlindPool` handle.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer from `blind_pool_new`.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_inspect_program_json(
    pool_ptr: *mut BlindPool,
    program_id: u64,
    quotient_budget: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let bp = &mut *pool_ptr;
        let Some(ir) = bp.programs.resolve(&bp.pool, program_id) else {
            return err_json("unknown program_id");
        };
        let qb = (quotient_budget >= 0).then_some(quotient_budget as usize);
        match bp.pool.inspect_ir(&ir, None, qb) {
            Ok(cert) => {
                let resp = InspectResp {
                    ok: true,
                    certificate: &cert,
                };
                match serde_json::to_string(&resp) {
                    Ok(s) => to_c_string(s),
                    Err(e) => err_json(format!("serialize error: {e}")),
                }
            }
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_pool_inspect_program_json"))
}

/// Emit and verify a formal `StopResult::Never` certificate (optionally with Lean 4 and/or SMT-LIB2 source).
/// `export_flags`: bit 0 (`0x01`) exports Lean 4, bit 1 (`0x02`) exports SMT-LIB2 (`(set-logic LIA)`),
/// bit 2 (`0x04`) enables parametric quantified Lean 4, bit 3 (`0x08`) exports `Comparator`-style spec/proof split.
///
/// # Safety
/// `pid_dec`, `input_json`, and optional `limits_json` must be valid NUL-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_prove_never_json(
    pid_dec: *const c_char,
    input_json: *const c_char,
    stop_variable: u64,
    limits_json: *const c_char,
    export_flags: u8,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let pid_str = match read_cstr(pid_dec) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let pid = match Nat::from_decimal_str(pid_str) {
            Ok(n) if !n.is_zero() => n,
            Ok(_) => return err_json("pid must be >= 1"),
            Err(e) => return err_json(format!("invalid pid: {e}")),
        };
        let inp_str = match read_cstr(input_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let raw_in: Vec<String> = match serde_json::from_str(inp_str) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid input_json: {e}")),
        };
        let mut init = Vec::with_capacity(raw_in.len());
        for s in &raw_in {
            match Nat::from_decimal_str(s) {
                Ok(n) => init.push(n),
                Err(e) => return err_json(format!("invalid input value: {e}")),
            }
        }
        let lim = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(&e),
        };
        let nodes = match blind_codec::decode(&pid, &lim, None) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let ir = match blind_ir::lower_tree(&nodes) {
            Ok(r) => r,
            Err(e) => return err_json(e),
        };
        if init.len() > ir.width {
            return err_json("input length exceeds program width");
        }
        init.resize(ir.width, Nat::ZERO);
        let sv = stop_variable as usize;
        if let Some(cert) =
            blind_core::proof_cert::prove_never_region_certificate(&ir, &init, sv, Some(&pid))
        {
            let want_lean = export_flags & 1 != 0;
            let want_smt2 = export_flags & 2 != 0;
            let want_param = export_flags & 4 != 0;
            let want_split = export_flags & 8 != 0;
            let param_src = if want_param {
                ir.flat_ops().and_then(|ops| {
                    blind_core::lean4_export::export_lean4_parametric_theorem(
                        ops, ir.width, &init, &cert,
                    )
                })
            } else {
                None
            };
            let is_param = param_src.is_some();
            let lean4 = if want_lean {
                Some(param_src.unwrap_or_else(|| {
                    blind_core::proof_cert::export_lean4_region_theorem(&ir, &init, &cert)
                }))
            } else {
                None
            };
            let smt2 = if want_smt2 {
                blind_core::smt2_export::export_smt2_region_theorem(&ir, &init, &cert)
            } else {
                None
            };
            let (lean4_spec, lean4_proof) = if want_split {
                let b = blind_core::lean4_export::export_lean4_split_bundle(
                    &ir, &init, &cert, want_param,
                );
                (Some(b.spec_lean), Some(b.proof_lean))
            } else {
                (None, None)
            };
            let resp = ProveNeverResp {
                ok: true,
                proven: true,
                certificate: &cert,
                lean4,
                smt2,
                parametric: (want_param || want_split).then_some(is_param),
                lean4_spec,
                lean4_proof,
            };
            serialize_c_json(&resp)
        } else {
            to_c_string(
                "{\"ok\":true,\"proven\":false,\"certificate\":null,\"lean4\":null,\"smt2\":null}"
                    .into(),
            )
        }
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_prove_never_json"))
}

fn parse_sequence(terms: Vec<String>) -> Result<Vec<Nat>, String> {
    let mut seq = Vec::with_capacity(terms.len());
    for term in terms {
        seq.push(Nat::from_decimal_str(&term).map_err(|e| format!("invalid sequence term: {e}"))?);
    }
    Ok(seq)
}

/// Algebraically synthesize a verified Blind PID reproducing a decimal integer sequence.
///
/// # Safety
/// `seq_json` must be a valid NUL-terminated JSON array of decimal strings.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_sequence_json(
    seq_json: *const c_char,
    max_order: u32,
    max_ops: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let s = match read_cstr(seq_json) {
            Ok(v) => v,
            Err(e) => return err_json(&e),
        };
        let toks: Vec<String> = match serde_json::from_str(s) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid seq_json: {e}")),
        };
        let seq = match parse_sequence(toks) {
            Ok(seq) => seq,
            Err(e) => return err_json(e),
        };
        let mo = (max_ops >= 0).then_some(max_ops as usize);
        let prog = blind_core::l0::synthesize_program_for_sequence(&seq, max_order as usize, mo);
        serialize_c_json(&ProgramResp {
            ok: true,
            program: prog,
        })
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_sequence_json"))
}

/// Synthesize a batch of sequences with a shared compilation budget in bytes.
/// Each output position contains the corresponding verified program or null.
///
/// # Safety
/// `seqs_json` must be a valid NUL-terminated JSON array of arrays of decimal strings.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_sequences_json(
    seqs_json: *const c_char,
    max_order: u32,
    max_ops: i64,
    max_cache_bytes: usize,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let s = match read_cstr(seqs_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let rows: Vec<Vec<String>> = match serde_json::from_str(s) {
            Ok(rows) => rows,
            Err(e) => return err_json(format!("invalid seqs_json: {e}")),
        };
        let sequences = match rows
            .into_iter()
            .map(parse_sequence)
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(sequences) => sequences,
            Err(e) => return err_json(e),
        };
        let programs = blind_core::l0::synthesize_programs_for_sequences(
            &sequences,
            max_order as usize,
            (max_ops >= 0).then_some(max_ops as usize),
            max_cache_bytes,
        );
        serialize_c_json(&BatchResp { ok: true, programs })
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_sequences_json"))
}

/// Compute exact rational asymptotic cone densities (`ConeDensityReport`) for a flat L0 PID.
///
/// # Safety
/// `pid_dec` and optional `limits_json` must be valid NUL-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_densities_json(
    pid_dec: *const c_char,
    stop_variable: i64,
    limits_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let pid_str = match read_cstr(pid_dec) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let pid = match Nat::from_decimal_str(pid_str) {
            Ok(n) if !n.is_zero() => n,
            Ok(_) => return err_json("pid must be >= 1"),
            Err(e) => return err_json(format!("invalid pid: {e}")),
        };
        let lim = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(&e),
        };
        let nodes = match blind_codec::decode(&pid, &lim, None) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let ir = match blind_ir::lower_tree(&nodes) {
            Ok(r) => r,
            Err(e) => return err_json(e),
        };
        let Some(ops) = ir.flat_ops() else {
            return to_c_string("{\"ok\":true,\"report\":null}".into());
        };
        let sv = (stop_variable >= 0).then_some(stop_variable as usize);
        let rep = blind_core::l0::compute_cone_densities(ops, ir.width, sv);
        serialize_c_json(&ReportResp {
            ok: true,
            report: rep,
        })
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_densities_json"))
}

/// Run the `q`-factored + AVX2 SIMD L0 census over `[start, start + count)`.
///
/// # Safety
/// Caller must free the returned C string with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_simd_census_l0_json(
    start: u64,
    count: u64,
    threads: u32,
    collect_frontier: u8,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let th = (threads > 0).then_some(threads as usize);
        let summary = blind_core::l0::run_l0_simd_census(start, count, th, collect_frontier != 0);
        serialize_c_json(&SummaryResp { ok: true, summary })
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_simd_census_l0_json"))
}

#[derive(Serialize)]
struct LoweredPetriResp {
    ok: bool,
    lowered: blind_core::l0::LoweredPetri,
}

/// Lower a Petri net / SBML reaction network JSON spec into a canonical role-disjoint TIPL `L0` PID.
///
/// # Safety
/// `places_json` (`[[name, decimal_str], ...]`) and `transitions_json` (`[{name, inputs, outputs}, ...]`)
/// must be valid NUL-terminated UTF-8 C strings. Caller must free the result with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_lower_petri_net_json(
    places_json: *const c_char,
    transitions_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let p_str = match read_cstr(places_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let t_str = match read_cstr(transitions_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let raw_places: Vec<(String, String)> = match serde_json::from_str(p_str) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid places_json: {e}")),
        };
        let mut places = Vec::with_capacity(raw_places.len());
        for (name, dec) in raw_places {
            match Nat::from_decimal_str(&dec) {
                Ok(n) => places.push((name, n)),
                Err(e) => return err_json(format!("invalid place marking for '{name}': {e}")),
            }
        }
        let transitions: Vec<blind_core::l0::PetriTransition> = match serde_json::from_str(t_str) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid transitions_json: {e}")),
        };
        match blind_core::l0::lower_petri_net_to_tipl(&places, &transitions) {
            Ok(lowered) => serialize_c_json(&LoweredPetriResp { ok: true, lowered }),
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_lower_petri_net_json"))
}
