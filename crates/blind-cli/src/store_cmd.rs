//! CLI subcommands for `blind store build-succinct` and `blind store lookup-succinct`,
//! plus shared JSON lookup helper for the MCP `lookup_succinct_store` tool.

use std::path::{Path, PathBuf};
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_store::{
    behavioral_hash_program, build_succinct_store_from_range, engine_tag_name, hash16_hex,
    parse_hash16_hex, SuccinctCluster, SuccinctQuotientStore,
};
use clap::{Args, Subcommand};
use serde_json::{json, Value};

#[derive(Args)]
pub(crate) struct StoreArgs {
    #[command(subcommand)]
    pub(crate) command: StoreCommands,
}

#[derive(Subcommand)]
pub(crate) enum StoreCommands {
    /// Sweep a PID range and build an immutable `BLNDSUCC` v1 snapshot (`behavioral` or `quotient`)
    BuildSuccinct(BuildSuccinctArgs),
    /// Open a `BLNDSUCC` v1 snapshot via zero-copy mmap and query by hash, PID, or cluster id
    LookupSuccinct(LookupSuccinctArgs),
}

#[derive(Args)]
pub(crate) struct BuildSuccinctArgs {
    #[arg(long, default_value = "1")]
    pub(crate) start: String,
    #[arg(long, default_value_t = 10_000)]
    pub(crate) count: u64,
    #[arg(long)]
    pub(crate) out: PathBuf,
    #[arg(long, default_value = "behavioral")]
    pub(crate) mode: String,
    #[arg(long)]
    pub(crate) l0: bool,
    #[arg(long)]
    pub(crate) d0: bool,
    #[arg(long)]
    pub(crate) depth: Option<u64>,
    #[arg(long)]
    pub(crate) deltas: Option<u64>,
    #[arg(long)]
    pub(crate) json: bool,
}

#[derive(Args)]
pub(crate) struct LookupSuccinctArgs {
    #[arg(long, alias = "path")]
    pub(crate) store: PathBuf,
    #[arg(long)]
    pub(crate) hash: Option<String>,
    #[arg(long)]
    pub(crate) pid: Option<String>,
    #[arg(long)]
    pub(crate) cid: Option<usize>,
    #[arg(long)]
    pub(crate) l0: bool,
    #[arg(long)]
    pub(crate) d0: bool,
    #[arg(long)]
    pub(crate) depth: Option<u64>,
    #[arg(long)]
    pub(crate) deltas: Option<u64>,
    #[arg(long)]
    pub(crate) json: bool,
}

fn build_limits(
    l0: bool,
    d0: bool,
    depth: Option<u64>,
    deltas: Option<u64>,
) -> Result<Limits, String> {
    let lim = Limits {
        max_depth: depth.or_else(|| l0.then_some(0)),
        max_deltas: deltas.or_else(|| d0.then_some(0)),
        ..Limits::default()
    };
    lim.validate().map_err(|e| e.to_string())?;
    Ok(lim)
}

pub(crate) fn succinct_cluster_to_json(c: &SuccinctCluster) -> Value {
    json!({
        "quotient_hash": hash16_hex(&c.quotient_hash),
        "min_pid": c.min_pid,
        "pid_count": c.pid_count,
        "weight_mantissa": c.weight.weight_mantissa.to_string(),
        "weight_exp_shift": c.weight.weight_exp_shift,
        "weight_ratio": c.weight.to_ratio_string(),
        "width": c.width,
        "engine_tag": c.engine_tag,
        "engine_class": engine_tag_name(c.engine_tag),
    })
}

pub(crate) fn lookup_succinct_query(
    path: &Path,
    hash: Option<&str>,
    pid: Option<&str>,
    cid: Option<usize>,
    limits: &Limits,
) -> Result<Value, String> {
    let t_open = Instant::now();
    let store = SuccinctQuotientStore::open(path).map_err(|e| e.to_string())?;
    let open_us = t_open.elapsed().as_secs_f64() * 1_000_000.0;

    let (query_hash, cluster, lookup_us) = if let Some(h) = hash {
        let key = parse_hash16_hex(h).map_err(|e| e.to_string())?;
        let t_q = Instant::now();
        let hit = store.lookup_hash(&key);
        let elapsed_us = t_q.elapsed().as_secs_f64() * 1_000_000.0;
        (Some(hash16_hex(&key)), hit, Some(elapsed_us))
    } else if let Some(pid_s) = pid {
        let pid_nat =
            Nat::from_decimal_str(pid_s.trim()).map_err(|e| format!("invalid pid: {e}"))?;
        let key = behavioral_hash_program(&pid_nat, limits).map_err(|e| e.to_string())?;
        let t_q = Instant::now();
        let hit = store.lookup_hash(&key);
        let elapsed_us = t_q.elapsed().as_secs_f64() * 1_000_000.0;
        (Some(hash16_hex(&key)), hit, Some(elapsed_us))
    } else if let Some(idx) = cid {
        let t_q = Instant::now();
        let hit = store.get(idx);
        let elapsed_us = t_q.elapsed().as_secs_f64() * 1_000_000.0;
        let qh = hit.as_ref().map(|c| hash16_hex(&c.quotient_hash));
        (qh, hit, Some(elapsed_us))
    } else {
        (None, None, None)
    };

    Ok(json!({
        "path": path.display().to_string(),
        "clusters": store.len(),
        "file_bytes": store.file_bytes(),
        "open_us": open_us,
        "lookup_us": lookup_us,
        "query_hash": query_hash,
        "found": cluster.is_some(),
        "cluster": cluster.as_ref().map(succinct_cluster_to_json),
    }))
}

pub(crate) fn run_store_cmd(args: StoreArgs) -> Result<(), Box<dyn std::error::Error>> {
    match args.command {
        StoreCommands::BuildSuccinct(a) => {
            let lim = build_limits(a.l0, a.d0, a.depth, a.deltas)?;
            let start = Nat::from_decimal_str(a.start.trim())?;
            let t0 = Instant::now();
            let stats = build_succinct_store_from_range(&a.out, &start, a.count, &lim, &a.mode)?;
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;
            if a.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({
                        "path": a.out.display().to_string(),
                        "indexed_pids": stats.indexed_pids,
                        "skipped_pids": stats.skipped_pids,
                        "clusters": stats.clusters,
                        "file_bytes": stats.file_bytes,
                        "mode": stats.mode.as_str(),
                        "elapsed_ms": elapsed_ms,
                    }))?
                );
            } else {
                println!(
                    "BLNDSUCC ({}) written to {}: indexed={} skipped={} -> {} clusters ({} bytes, {:.2} ms)",
                    stats.mode.as_str(),
                    a.out.display(),
                    stats.indexed_pids,
                    stats.skipped_pids,
                    stats.clusters,
                    stats.file_bytes,
                    elapsed_ms,
                );
            }
        }
        StoreCommands::LookupSuccinct(a) => {
            let lim = build_limits(a.l0, a.d0, a.depth, a.deltas)?;
            let out =
                lookup_succinct_query(&a.store, a.hash.as_deref(), a.pid.as_deref(), a.cid, &lim)?;
            if a.json {
                println!("{}", serde_json::to_string_pretty(&out)?);
            } else {
                println!(
                    "store={} clusters={} file_bytes={} open_us={:.1} found={}",
                    out["path"].as_str().unwrap_or(""),
                    out["clusters"],
                    out["file_bytes"],
                    out["open_us"].as_f64().unwrap_or(0.0),
                    out["found"],
                );
                if let Some(c) = out.get("cluster").filter(|v| !v.is_null()) {
                    println!(
                        "  hash={} min_pid={} pid_count={} width={} weight={} engine={}",
                        c["quotient_hash"].as_str().unwrap_or(""),
                        c["min_pid"],
                        c["pid_count"],
                        c["width"],
                        c["weight_ratio"].as_str().unwrap_or(""),
                        c["engine_class"].as_str().unwrap_or(""),
                    );
                }
            }
        }
    }
    Ok(())
}
