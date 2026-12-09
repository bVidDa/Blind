use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::proof_cert::{
    export_lean4_region_theorem, export_lean4_theorem, prove_growth_certificate,
    prove_never_region_certificate, verify_proof_certificate, verify_proof_region_certificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_core::{Pool, PoolConfig};
use clap::Args;
use std::path::PathBuf;

use crate::search_cmd::parse_nat_list;

#[derive(Args)]
pub(crate) struct ProveArgs {
    /// Program ID (decimal)
    pub(crate) pid: String,
    /// Initial state vector (comma or space separated, e.g. "10,2,0,3")
    #[arg(long)]
    pub(crate) input: Option<String>,
    /// 0-based stop variable to prove `Never`
    #[arg(long)]
    pub(crate) stop: Option<usize>,
    /// Emit exact semigroup growth certificate instead of `Never` proof
    #[arg(long)]
    pub(crate) growth: bool,
    /// Restrict decoding to flat L0 (`max_depth=0`)
    #[arg(long)]
    pub(crate) l0: bool,
    /// Restrict decoding to flat D0 (`max_depth=0, max_deltas=0`)
    #[arg(long)]
    pub(crate) d0: bool,
    /// Emit structured JSON certificate
    #[arg(long)]
    pub(crate) json: bool,
    /// Export a self-contained Lean 4 theorem module to this path (or `-` for stdout)
    #[arg(long)]
    pub(crate) lean4: Option<PathBuf>,
    /// Export a self-contained SMT-LIB2 (`(set-logic LIA)`) proof module to this path (or `-` for stdout)
    #[arg(long)]
    pub(crate) smt2: Option<PathBuf>,
}

fn write_export(path: &PathBuf, content: String, label: &str) -> Result<(), String> {
    if path.as_os_str() == "-" {
        println!("{content}");
    } else {
        std::fs::write(path, content)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
        println!("Wrote verified {label} certificate to {}", path.display());
    }
    Ok(())
}

pub(crate) fn run_prove_cmd(args: ProveArgs) -> Result<(), String> {
    let pid = Nat::from_decimal_str(&args.pid).map_err(|e| format!("invalid PID: {e}"))?;
    let limits = if args.d0 {
        Limits::d0()
    } else if args.l0 {
        Limits::l0()
    } else {
        Limits::default()
    };
    let mut pool = Pool::new(PoolConfig::default());
    let ir = pool
        .analyze(&pid, &limits, None)
        .map_err(|e| format!("analyze failed: {e}"))?;

    if args.growth {
        let Some(ops) = ir.flat_ops() else {
            return Err("`blind prove --growth` requires a flat D0 region".to_string());
        };
        let cert = prove_growth_certificate(ops, ir.width, Some(&pid)).ok_or_else(|| {
            "program is not delta-free D0 for semigroup growth witness".to_string()
        })?;
        verify_proof_certificate(ops, ir.width, &[], &cert)
            .map_err(|e| format!("self-verification failed: {e}"))?;
        let mut exported = false;
        if let Some(lean_path) = &args.lean4 {
            let lean_src = export_lean4_theorem(ops, ir.width, &[], &cert);
            write_export(lean_path, lean_src, "Lean 4")?;
            exported = true;
        }
        if let Some(smt2_path) = &args.smt2 {
            let smt2_src = export_smt2_theorem(ops, ir.width, &[], &cert);
            write_export(smt2_path, smt2_src, "SMT-LIB2")?;
            exported = true;
        }
        if exported {
            return Ok(());
        }
        if args.json {
            println!(
                "{}",
                serde_json::to_string_pretty(&cert).map_err(|e| e.to_string())?
            );
        } else {
            println!(
                "VERIFIED growth certificate for PID {}: {:?}",
                args.pid, cert.axiom
            );
        }
        return Ok(());
    }

    let sv = args
        .stop
        .ok_or_else(|| "specify `--stop <VAR>` (or `--growth`)".to_string())?;
    let raw_in = args
        .input
        .as_deref()
        .ok_or_else(|| "specify `--input <v0,v1,...>`".to_string())?;
    let mut init = parse_nat_list(raw_in)?;
    if init.len() > ir.width {
        return Err(format!(
            "input length {} exceeds program width {}",
            init.len(),
            ir.width
        ));
    }
    init.resize(ir.width, Nat::ZERO);

    let cert = prove_never_region_certificate(&ir, &init, sv, Some(&pid)).ok_or_else(|| {
        format!(
            "no certified Never proof found for PID {} stop_var={sv}",
            args.pid
        )
    })?;
    // Mandatory independent micro-verification before emitting anything!
    verify_proof_region_certificate(&ir, &init, &cert)
        .map_err(|e| format!("independent verification failed: {e}"))?;

    let mut exported = false;
    if let Some(lean_path) = &args.lean4 {
        let lean_src = export_lean4_region_theorem(&ir, &init, &cert);
        write_export(lean_path, lean_src, "Lean 4")?;
        exported = true;
    }
    if let Some(smt2_path) = &args.smt2 {
        let Some(ops) = ir.flat_ops() else {
            return Err(
                "SMT-LIB2 export currently requires a flat L0/D0 region; use `--lean4` for hierarchical CALL regions"
                    .to_string(),
            );
        };
        let smt2_src = export_smt2_theorem(ops, ir.width, &init, &cert);
        write_export(smt2_path, smt2_src, "SMT-LIB2")?;
        exported = true;
    }
    if exported {
        return Ok(());
    }

    if args.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&cert).map_err(|e| e.to_string())?
        );
    } else {
        println!(
            "VERIFIED Never certificate for PID {} (width={}, stop_var={sv}): {:?}",
            args.pid, ir.width, cert.axiom
        );
    }
    Ok(())
}
