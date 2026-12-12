use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::synthesize_program_for_sequence;
use blind_core::{Pool, PoolConfig};
use blind_store::{hash16_hex, ClusterMatch, IoSearchResult, OrbitSearchResult, SequenceAtlas};
use clap::Args;
use serde_json::{json, Value};

#[derive(Args)]
pub(crate) struct SearchSeqArgs {
    /// Start PID (decimal) for indexing
    #[arg(long, default_value = "1")]
    pub(crate) start: String,
    /// Number of consecutive PIDs to index
    #[arg(long, default_value_t = 1000)]
    pub(crate) count: u64,
    /// Restrict to flat depth-0 (L0) sublanguage
    #[arg(long)]
    pub(crate) l0: bool,
    /// Restrict to delta-free (D0) sublanguage
    #[arg(long)]
    pub(crate) d0: bool,
    /// Explicit max_depth limit
    #[arg(long)]
    pub(crate) depth: Option<u64>,
    /// Explicit max_deltas limit
    #[arg(long)]
    pub(crate) deltas: Option<u64>,
    /// Orbit mode: initial seed vector (comma or space separated, e.g. "1,1")
    #[arg(long)]
    pub(crate) seed: Option<String>,
    /// Orbit mode: observed variable index (0-based)
    #[arg(long, default_value_t = 0)]
    pub(crate) var: usize,
    /// Orbit mode: observed values at steps 1..=k (comma or space separated, e.g. "2,3,5")
    #[arg(long)]
    pub(crate) prefix: Option<String>,
    /// I/O mode: semicolon-separated pairs "in->out;in2->out2" (e.g. "1,1->2,1;2,1->3,2")
    #[arg(long)]
    pub(crate) io: Option<String>,
    /// I/O mode: step count at which I/O pairs are evaluated
    #[arg(long, default_value = "1")]
    pub(crate) steps: String,
    /// I/O mode: optional probe input vector for divergence predictions
    #[arg(long)]
    pub(crate) probe: Option<String>,
    /// Maximum ranked clusters to display
    #[arg(long, default_value_t = 10)]
    pub(crate) limit: usize,
    /// Maximum RAM budget in MiB for the evaluation Pool
    #[arg(long, default_value_t = 256)]
    pub(crate) max_ram_mb: usize,
    /// Direct algebraic synthesis mode: comma/space-separated sequence (e.g. "1,1,2,3,5,8,13,21")
    #[arg(long)]
    pub(crate) synthesize: Option<String>,
    /// Emit structured JSON output
    #[arg(long)]
    pub(crate) json: bool,
}

pub(crate) fn parse_nat_list(raw: &str) -> Result<Vec<Nat>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed
        .split(|c: char| c == ',' || c.is_ascii_whitespace())
        .filter(|tok| !tok.is_empty())
        .map(|tok| Nat::from_decimal_str(tok).map_err(|e| format!("invalid integer {tok:?}: {e}")))
        .collect()
}

pub(crate) type IoPair = (Vec<Nat>, Vec<Nat>);

pub(crate) fn parse_io_pairs(raw: &str) -> Result<Vec<IoPair>, String> {
    let mut pairs = Vec::new();
    for part in raw.split(';').map(str::trim).filter(|s| !s.is_empty()) {
        let (lhs, rhs) = part
            .split_once("->")
            .ok_or_else(|| format!("expected 'in->out' pair, got {part:?}"))?;
        let inp = parse_nat_list(lhs)?;
        let out = parse_nat_list(rhs)?;
        if out.is_empty() {
            return Err(format!("expected non-empty output in pair {part:?}"));
        }
        pairs.push((inp, out));
    }
    if pairs.is_empty() {
        return Err("expected at least one 'in->out' pair".to_string());
    }
    Ok(pairs)
}

fn match_to_json(m: &ClusterMatch) -> Value {
    let next = m.predicted_next.as_ref().map(|v| {
        v.iter()
            .map(Nat::to_decimal_string)
            .collect::<Vec<String>>()
    });
    json!({
        "quotient_hash": hash16_hex(&m.quotient_hash),
        "min_pid": m.min_pid.to_decimal_string(),
        "pid_count": m.pid_count,
        "weight_mantissa": m.weight.weight_mantissa.to_string(),
        "weight_exp_shift": m.weight.weight_exp_shift,
        "weight_ratio": m.weight.to_ratio_string(),
        "weight_decimal": m.weight.to_decimal_string(8),
        "posterior_decimal": m.posterior_decimal,
        "width": m.width,
        "engine_class": m.engine_class.label(),
        "predicted_next": next,
    })
}

pub(crate) fn orbit_result_to_json(res: &OrbitSearchResult) -> Value {
    let matches: Vec<Value> = res.matches.iter().map(match_to_json).collect();
    let preds: Vec<Value> = res
        .next_predictions
        .iter()
        .map(|p| {
            json!({
                "value": p.value.to_decimal_string(),
                "cluster_count": p.cluster_count,
                "pid_count": p.pid_count,
                "weight_mantissa": p.weight.weight_mantissa.to_string(),
                "weight_exp_shift": p.weight.weight_exp_shift,
                "weight_ratio": p.weight.to_ratio_string(),
                "posterior_decimal": p.posterior_decimal,
                "example_min_pid": p.example_min_pid.to_decimal_string(),
            })
        })
        .collect();
    json!({
        "mode": "orbit",
        "total_indexed_pids": res.total_indexed_pids,
        "total_clusters": res.total_clusters,
        "matching_clusters": res.matching_clusters,
        "matching_pids": res.matching_pids,
        "matching_weight_mantissa": res.matching_weight.weight_mantissa.to_string(),
        "matching_weight_exp_shift": res.matching_weight.weight_exp_shift,
        "matching_weight_ratio": res.matching_weight.to_ratio_string(),
        "matches": matches,
        "next_predictions": preds,
    })
}

pub(crate) fn io_result_to_json(res: &IoSearchResult) -> Value {
    let matches: Vec<Value> = res.matches.iter().map(match_to_json).collect();
    let preds: Vec<Value> = res
        .probe_predictions
        .iter()
        .map(|p| {
            let out: Vec<String> = p.output.iter().map(Nat::to_decimal_string).collect();
            json!({
                "output": out,
                "cluster_count": p.cluster_count,
                "pid_count": p.pid_count,
                "weight_mantissa": p.weight.weight_mantissa.to_string(),
                "weight_exp_shift": p.weight.weight_exp_shift,
                "weight_ratio": p.weight.to_ratio_string(),
                "posterior_decimal": p.posterior_decimal,
                "example_min_pid": p.example_min_pid.to_decimal_string(),
            })
        })
        .collect();
    json!({
        "mode": "io",
        "total_indexed_pids": res.total_indexed_pids,
        "total_clusters": res.total_clusters,
        "matching_clusters": res.matching_clusters,
        "matching_pids": res.matching_pids,
        "matching_weight_mantissa": res.matching_weight.weight_mantissa.to_string(),
        "matching_weight_exp_shift": res.matching_weight.weight_exp_shift,
        "matching_weight_ratio": res.matching_weight.to_ratio_string(),
        "matches": matches,
        "probe_predictions": preds,
    })
}

fn print_clusters_table(matches: &[ClusterMatch]) {
    println!("| Rank | Min PID | Clones | Dyadic Weight | Posterior | Width | Engine | Next |");
    println!("|---:|---:|---:|---|---:|---:|---|---|");
    for (idx, m) in matches.iter().enumerate() {
        let next = m.predicted_next.as_ref().map_or_else(
            || "-".to_string(),
            |v| {
                v.iter()
                    .map(Nat::to_decimal_string)
                    .collect::<Vec<_>>()
                    .join(",")
            },
        );
        println!(
            "| {} | {} | {} | {} | {} | {} | {} | {} |",
            idx + 1,
            m.min_pid.to_decimal_string(),
            m.pid_count,
            m.weight.to_ratio_string(),
            m.posterior_decimal,
            m.width,
            m.engine_class.label(),
            next
        );
    }
}

pub(crate) fn run_search_seq(a: SearchSeqArgs) -> Result<(), Box<dyn std::error::Error>> {
    if let Some(ref seq_raw) = a.synthesize {
        let seq = parse_nat_list(seq_raw)?;
        let res = synthesize_program_for_sequence(&seq, 5, None)
            .ok_or("could not algebraically synthesize a verified program for this sequence")?;
        if a.json {
            println!("{}", serde_json::to_string_pretty(&res)?);
        } else {
            println!(
                "Synthesized {} PID={} (width={}, ops={}, out_var={}, method={:?}, verified_terms={})\ninit=[{}]",
                if res.limits_mode == "d0" {
                    "D0"
                } else {
                    &res.limits_mode
                },
                res.pid,
                res.width,
                res.ops_count,
                res.output_var,
                res.method,
                res.verified_prefix_len,
                res.initial_state.join(", ")
            );
        }
        return Ok(());
    }
    let lim = Limits {
        max_depth: a.depth.or_else(|| a.l0.then_some(0)),
        max_deltas: a.deltas.or_else(|| a.d0.then_some(0)),
        ..Limits::default()
    };
    lim.validate()?;
    let start = Nat::from_decimal_str(&a.start)?;
    let cfg = PoolConfig {
        max_ram_bytes: a.max_ram_mb * 1024 * 1024,
        ..PoolConfig::default()
    };
    let mut pool = Pool::new(cfg);
    let mut atlas = SequenceAtlas::new(lim);
    atlas.index_range(&mut pool, &start, a.count);

    if let Some(ref io_raw) = a.io {
        let pairs = parse_io_pairs(io_raw)?;
        let steps = Nat::from_decimal_str(&a.steps)?;
        let probe = a.probe.as_deref().map(parse_nat_list).transpose()?;
        let res = atlas.query_io(&mut pool, &pairs, &steps, probe.as_deref(), a.limit);
        if a.json {
            println!(
                "{}",
                serde_json::to_string_pretty(&io_result_to_json(&res))?
            );
        } else {
            println!(
                "SequenceAtlas (I/O): indexed={} PIDs -> {} clusters; matched={} clusters ({} PIDs, weight={})\n",
                res.total_indexed_pids,
                res.total_clusters,
                res.matching_clusters,
                res.matching_pids,
                res.matching_weight.to_ratio_string()
            );
            print_clusters_table(&res.matches);
            if !res.probe_predictions.is_empty() {
                println!("\n| Probe Output | Clusters | Clones | Posterior | Example PID |");
                println!("|---|---:|---:|---:|---:|");
                for p in res.probe_predictions.iter().take(a.limit.max(10)) {
                    let out = p
                        .output
                        .iter()
                        .map(Nat::to_decimal_string)
                        .collect::<Vec<_>>()
                        .join(",");
                    println!(
                        "| [{}] | {} | {} | {} | {} |",
                        out,
                        p.cluster_count,
                        p.pid_count,
                        p.posterior_decimal,
                        p.example_min_pid.to_decimal_string()
                    );
                }
            }
        }
        return Ok(());
    }

    let seed = parse_nat_list(a.seed.as_deref().unwrap_or("1,1"))?;
    let prefix = parse_nat_list(a.prefix.as_deref().unwrap_or(""))?;
    let res = atlas.query_orbit(&mut pool, &seed, a.var, &prefix, a.limit);
    if a.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&orbit_result_to_json(&res))?
        );
    } else {
        println!(
            "SequenceAtlas (Orbit): indexed={} PIDs -> {} clusters; matched={} clusters ({} PIDs, weight={})\n",
            res.total_indexed_pids,
            res.total_clusters,
            res.matching_clusters,
            res.matching_pids,
            res.matching_weight.to_ratio_string()
        );
        print_clusters_table(&res.matches);
        if !res.next_predictions.is_empty() {
            println!("\n| Next Value | Clusters | Clones | Posterior | Example PID |");
            println!("|---:|---:|---:|---:|---:|");
            for p in res.next_predictions.iter().take(a.limit.max(10)) {
                println!(
                    "| {} | {} | {} | {} | {} |",
                    p.value.to_decimal_string(),
                    p.cluster_count,
                    p.pid_count,
                    p.posterior_decimal,
                    p.example_min_pid.to_decimal_string()
                );
            }
        }
    }
    Ok(())
}
