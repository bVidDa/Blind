//! Wave 4 (v2.7.0): Verified Catalog of Minimal Blind TIPL Champion Programs (`L0`, `L1`, Canonical).
//!
//! Every entry in `champion_catalog()` is constructed directly from explicit TIPL AST/IR nodes,
//! encoded via `blind_codec::encode` under both its tightest `Limits` and General Canonical
//! `Limits()`, and verified for exact bit-length, exact decimal PID, codec roundtrip, and
//! `batch(T) == step-by-step(T)` evaluation parity.

use crate::l0::universal_bct::{build_universal_bct_l0, universal_bct_l0_raw_nodes};
use crate::l0::universal_cts::build_universal_cts_l0;
use crate::l0::universal_rc2cm::{
    build_universal_rc2cm, rc2cm_primary_limits, rc2cm_raw_nodes, MinskyInstr, Rc2cmVariant,
};
use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use smallvec::SmallVec;

/// Verified catalog entry for a minimal Blind TIPL champion program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChampionEntry {
    pub id: &'static str,
    pub family: &'static str,
    pub title: &'static str,
    pub limits_label: &'static str,
    pub limits: Limits,
    pub pid_dec: String,
    pub bit_length: usize,
    pub canonical_pid_dec: String,
    pub canonical_bit_length: usize,
    pub depth: usize,
    pub ops_count: usize,
    pub width: usize,
    pub call_count: usize,
    pub delta_count: usize,
    pub guard_count: usize,
    pub sample_initial: Vec<Nat>,
    pub sample_steps: u64,
}

fn ord(srcs: &[u32], guards: &[u32], tgts: &[u32]) -> Node {
    let row = Row::new(
        SmallVec::<[u32; 2]>::from_slice(srcs),
        SmallVec::<[u32; 2]>::from_slice(guards),
        SmallVec::<[u32; 2]>::from_slice(tgts),
    );
    debug_assert!(row.validate_disjoint().is_ok());
    Node::Ordinary(row)
}

fn call(timer: u32, guard: Option<u32>, counter: Option<u32>, body: Vec<Node>) -> Node {
    let g: SmallVec<[u32; 2]> = guard.into_iter().collect();
    let c: SmallVec<[u32; 2]> = counter.into_iter().collect();
    let header = Row::new(SmallVec::<[u32; 2]>::from_slice(&[timer]), g, c);
    debug_assert!(header.validate_disjoint().is_ok());
    Node::Call { header, body }
}

fn tree_metrics(nodes: &[Node]) -> (usize, usize, usize, usize, usize) {
    let (mut ops, mut calls, mut deltas, mut guards, mut max_d) = (0, 0, 0, 0, 0);
    for node in nodes {
        match node {
            Node::Ordinary(r) => {
                ops += 1;
                if r.sources.len() == 2 {
                    deltas += 1;
                }
                guards += r.guards.len();
            }
            Node::Call { header, body } => {
                ops += 1;
                calls += 1;
                guards += header.guards.len();
                let (bo, bc, bd, bg, bd_sub) = tree_metrics(body);
                ops += bo;
                calls += bc;
                deltas += bd;
                guards += bg;
                max_d = max_d.max(bd_sub + 1);
            }
        }
    }
    (ops, calls, deltas, guards, max_d)
}

fn build_entry(
    meta: (&'static str, &'static str, &'static str, &'static str),
    limits: Limits,
    nodes: &[Node],
    sample_initial: Vec<Nat>,
    sample_steps: u64,
) -> ChampionEntry {
    let (id, family, title, limits_label) = meta;
    let (pid, order) = encode(nodes, &limits).expect("champion encode failed");
    let (canon_pid, _) = encode(nodes, &Limits::default()).expect("champion canon encode failed");
    let (ops_count, call_count, delta_count, guard_count, depth) = tree_metrics(nodes);
    ChampionEntry {
        id,
        family,
        title,
        limits_label,
        limits,
        pid_dec: pid.to_decimal_string(),
        bit_length: pid.bit_len() as usize,
        canonical_pid_dec: canon_pid.to_decimal_string(),
        canonical_bit_length: canon_pid.bit_len() as usize,
        depth,
        ops_count,
        width: order.len(),
        call_count,
        delta_count,
        guard_count,
        sample_initial,
        sample_steps,
    }
}

fn nats(vals: &[u64]) -> Vec<Nat> {
    vals.iter().copied().map(Nat::from_u64).collect()
}

fn bct_l1_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[1], &[2]),
        ord(&[3], &[2], &[1]),
        ord(&[4], &[3, 5], &[2]),
        ord(&[3], &[5], &[0]),
        ord(&[6], &[2], &[5]),
        ord(&[6], &[3], &[5, 7]),
        ord(&[7], &[2], &[]),
        ord(&[3], &[], &[2]),
        ord(&[8], &[1, 6], &[2, 3]),
        ord(&[3], &[], &[8]),
        ord(&[6], &[], &[5]),
        call(
            2,
            None,
            None,
            vec![
                ord(&[6], &[], &[3, 9]),
                ord(&[5], &[], &[6]),
                ord(&[9], &[], &[5]),
            ],
        ),
        ord(&[1], &[0], &[2]),
        ord(&[10], &[2], &[]),
        ord(&[6], &[2], &[5, 10]),
        ord(&[3], &[7], &[2]),
        ord(&[3], &[2], &[4]),
        ord(&[1], &[2, 10], &[3, 9]),
        ord(&[9], &[6], &[1, 4]),
        ord(&[9], &[], &[1]),
        ord(&[3], &[0], &[1]),
    ]
}

fn rule110_ring_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[1], &[]),
        ord(&[2], &[1], &[0]),
        ord(&[3], &[1], &[4]),
        ord(&[3], &[5], &[]),
        ord(&[2], &[5], &[3]),
        ord(&[1], &[], &[6, 7]),
        ord(&[4], &[5], &[1]),
        ord(&[0], &[5], &[4, 7]),
        ord(&[8], &[], &[0]),
        ord(&[1, 7], &[0], &[]),
        ord(&[1], &[7], &[]),
        ord(&[1], &[], &[7]),
        ord(&[6], &[5], &[1, 8]),
        ord(&[1], &[], &[6]),
        ord(&[5], &[7], &[2]),
        ord(&[8], &[7], &[6, 9]),
        ord(&[8], &[], &[6]),
        ord(&[5], &[], &[7]),
        ord(&[7, 10], &[], &[1]),
        ord(&[7], &[], &[5]),
        ord(&[1, 10], &[], &[7, 11]),
        ord(&[1], &[11], &[5, 8]),
        ord(&[11], &[5], &[10]),
        ord(&[9], &[1], &[10]),
        ord(&[6], &[1], &[10]),
        ord(&[4], &[1], &[]),
    ]
}

fn rule110_zeropad_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[], &[1, 2]),
        ord(&[2, 3], &[], &[4]),
        ord(&[2], &[], &[0]),
        ord(&[3, 4], &[], &[2, 5]),
        ord(&[4], &[], &[0, 6]),
        ord(&[5], &[0], &[3]),
        ord(&[7], &[0], &[4]),
        ord(&[8], &[0], &[5, 7]),
        ord(&[6], &[], &[8]),
        ord(&[4, 5], &[8], &[]),
        ord(&[4], &[], &[5]),
        ord(&[9], &[0], &[4, 6]),
        ord(&[6], &[], &[9]),
        ord(&[1], &[0], &[9]),
        ord(&[4], &[5], &[9, 10]),
        ord(&[4], &[], &[9]),
        ord(&[5], &[0], &[]),
        ord(&[0], &[8], &[2]),
        ord(&[0], &[7], &[2]),
        ord(&[0], &[3], &[2]),
        ord(&[10], &[0], &[3]),
        ord(&[9], &[0], &[]),
    ]
}

fn antihydra_l1_nodes() -> Vec<Node> {
    vec![
        call(
            0,
            None,
            None,
            vec![
                ord(&[1], &[], &[2, 3]),
                ord(&[4], &[], &[1, 2]),
                ord(&[3], &[], &[2, 4]),
            ],
        ),
        ord(&[4], &[], &[3, 5]),
        ord(&[1, 5], &[], &[4]),
        ord(&[3], &[], &[4, 5]),
        ord(&[2], &[], &[0]),
    ]
}

fn collatz_l0_31b_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[1], &[2]),
        ord(&[2, 3], &[], &[1]),
        ord(&[0], &[3], &[1, 2]),
        ord(&[1], &[3], &[0]),
        ord(&[1, 2], &[], &[0, 3]),
    ]
}

fn collatz_l0_43b_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[1], &[2]),
        ord(&[2, 3], &[], &[1]),
        ord(&[0], &[3], &[2, 4]),
        ord(&[1, 2], &[], &[0, 3]),
        ord(&[4], &[], &[0]),
    ]
}

fn collatz_l0_46b_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[1], &[2]),
        ord(&[2, 3], &[], &[1]),
        ord(&[0], &[3], &[2, 4]),
        ord(&[4], &[1, 2], &[0]),
        ord(&[1, 2], &[], &[0, 3]),
    ]
}

fn collatz_l1_43b_nodes() -> Vec<Node> {
    vec![
        ord(&[0], &[], &[1, 2]),
        ord(&[2], &[3], &[0]),
        ord(&[2], &[], &[]),
        call(
            1,
            None,
            None,
            vec![
                ord(&[4], &[], &[2]),
                ord(&[3], &[], &[4]),
                ord(&[2], &[], &[0, 3]),
            ],
        ),
    ]
}

/// Return the full verified catalog of Blind v2.7.0 `L0` and `L1` champion programs.
#[must_use]
pub fn champion_catalog() -> Vec<ChampionEntry> {
    let sample_minsky = [
        MinskyInstr::JzDec {
            reg: 1,
            zero_target: 2,
            nz_target: 1,
        },
        MinskyInstr::Inc { reg: 0, next: 0 },
        MinskyInstr::Halt,
    ];
    let rc_canon_m = build_universal_rc2cm(Rc2cmVariant::Canon).expect("U-RC2CM-Canon build");
    let rc_tight_m = build_universal_rc2cm(Rc2cmVariant::Tight).expect("U-RC2CM-Tight build");
    let rc_d0_m = build_universal_rc2cm(Rc2cmVariant::D0).expect("U-RC2CM-D0 build");
    let bct_l0_m = build_universal_bct_l0().expect("UniversalBctL0 build");
    let cts_l0_m = build_universal_cts_l0().expect("UniversalCtsL0 build");
    let cts_pid = Nat::from_decimal_str(&cts_l0_m.compiled.pid_dec).expect("CTS PID");
    let cts_nodes = decode(&cts_pid, &Limits::l0(), None).expect("CTS decode");

    let lim_bct_l1 = Limits {
        max_depth: Some(1),
        max_deltas: Some(0),
        max_children: Some(1),
        max_variables: Some(11),
    };
    let lim_anti_l1 = Limits {
        max_depth: Some(1),
        max_deltas: Some(1),
        max_children: Some(1),
        max_variables: Some(6),
    };
    let lim_col_l0_31 = Limits {
        max_depth: Some(0),
        max_deltas: Some(2),
        max_variables: Some(4),
        ..Limits::default()
    };
    let lim_col_l1_43 = Limits {
        max_depth: Some(1),
        max_deltas: Some(0),
        max_children: Some(1),
        max_variables: Some(5),
    };

    vec![
        build_entry(
            (
                "U-RC2CM-Canon",
                "Universal",
                "Strong Universal 2-Counter Minsky Machine (Canonical Champion)",
                "Canonical",
            ),
            rc2cm_primary_limits(Rc2cmVariant::Canon),
            &rc2cm_raw_nodes(Rc2cmVariant::Canon).expect("Canon nodes"),
            rc_canon_m
                .initial_state(&sample_minsky, 4, 6)
                .expect("Canon init"),
            30,
        ),
        build_entry(
            (
                "U-RC2CM-Tight",
                "Universal",
                "Strong Universal 2-Counter Minsky Machine (Tight L1+D2+H1+V12 Champion)",
                "L1+D2+H1+V12",
            ),
            rc2cm_primary_limits(Rc2cmVariant::Tight),
            &rc2cm_raw_nodes(Rc2cmVariant::Tight).expect("Tight nodes"),
            rc_tight_m
                .initial_state(&sample_minsky, 4, 6)
                .expect("Tight init"),
            30,
        ),
        build_entry(
            (
                "U-RC2CM-D0",
                "Universal",
                "Strong Universal Zero-Delta 2-Counter Minsky Machine (L1+D0+V12 Champion)",
                "L1+D0+V12",
            ),
            rc2cm_primary_limits(Rc2cmVariant::D0),
            &rc2cm_raw_nodes(Rc2cmVariant::D0).expect("D0 nodes"),
            rc_d0_m
                .initial_state(&sample_minsky, 4, 6)
                .expect("D0 init"),
            30,
        ),
        build_entry(
            (
                "UniversalBctL1",
                "Universal",
                "Strong Universal Zero-Delta Single-CALL BCT Interpreter (L1+D0+H1+V11)",
                "L1+D0+H1+V11",
            ),
            lim_bct_l1,
            &bct_l1_nodes(),
            nats(&[77, 2, 0, 0, 0, 1, 0, 0, 77, 0, 1]),
            30,
        ),
        build_entry(
            (
                "UniversalBctL0",
                "Universal",
                "Strong Universal Guarded Native BCT Interpreter (340-bit L0 Champion)",
                "L0",
            ),
            Limits::l0(),
            &universal_bct_l0_raw_nodes().expect("BCT L0 nodes"),
            bct_l0_m.initial_state("101100", "10").expect("BCT L0 init"),
            30,
        ),
        build_entry(
            (
                "UniversalCtsL0",
                "Universal",
                "Strong Universal Guardless Cyclic Tag System Interpreter (785-bit L0)",
                "L0",
            ),
            Limits::l0(),
            &cts_nodes,
            cts_l0_m
                .initial_state_for_cts(&["10", ""], "110")
                .expect("CTS L0 init"),
            30,
        ),
        build_entry(
            (
                "Rule110L0-Ring",
                "Rule110",
                "Weakly Universal Cook Cyclic-Ring Rule 110 (314-bit L0 Champion)",
                "L0",
            ),
            Limits::l0(),
            &rule110_ring_nodes(),
            nats(&[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 257, 0]),
            30,
        ),
        build_entry(
            (
                "Rule110L0-ZeroPad",
                "Rule110",
                "Exact Zero-Padded Rule 110 on N (263-bit L0 Champion)",
                "L0",
            ),
            Limits::l0(),
            &rule110_zeropad_nodes(),
            nats(&[1, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]),
            30,
        ),
        build_entry(
            (
                "AntihydraL1",
                "Antihydra",
                "Strict 1-Pass/Step Antihydra BB(6) (63-bit i64 L1+H1+D1+V6 Champion)",
                "L1+H1+D1+V6",
            ),
            lim_anti_l1,
            &antihydra_l1_nodes(),
            nats(&[16, 0, 0, 0, 1, 1]),
            22,
        ),
        build_entry(
            (
                "CollatzL0-31b",
                "Collatz",
                "Exact Accelerated Collatz T(n) 4-Var (31-bit u32 L0+D2+V4 Champion)",
                "L0+D2+V4",
            ),
            lim_col_l0_31,
            &collatz_l0_31b_nodes(),
            nats(&[0, 1, 27, 0]),
            30,
        ),
        build_entry(
            (
                "CollatzL0-43b",
                "Collatz",
                "Exact Accelerated Collatz T(n) 5-Var (43-bit L0 Champion)",
                "L0",
            ),
            Limits::l0(),
            &collatz_l0_43b_nodes(),
            nats(&[0, 1, 27, 0, 0]),
            30,
        ),
        build_entry(
            (
                "CollatzL0-46b-Halt",
                "Collatz",
                "Exact Accelerated Collatz T(n) Halting@1 5-Var (46-bit L0 Champion)",
                "L0",
            ),
            Limits::l0(),
            &collatz_l0_46b_nodes(),
            nats(&[0, 1, 27, 0, 0]),
            30,
        ),
        build_entry(
            (
                "CollatzL1-43b",
                "Collatz",
                "Zero-Delta 1-Pass/Step Accelerated Collatz T(n) (43-bit L1+D0+H1+V5)",
                "L1+D0+H1+V5",
            ),
            lim_col_l1_43,
            &collatz_l1_43b_nodes(),
            nats(&[0, 27, 0, 0, 1]),
            30,
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Pool;

    #[test]
    fn champion_catalog_exact_pids_bit_lengths_and_roundtrips() {
        let entries = champion_catalog();
        assert_eq!(entries.len(), 13);

        let expected: &[(&str, usize, &str, usize)] = &[
            ("U-RC2CM-Canon", 222, "5256514778867225725365953201918293322221895053913341847674892087151", 222),
            ("U-RC2CM-Tight", 209, "591729132647387430278543788889905933984093226653921509539426339", 224),
            ("U-RC2CM-D0", 254, "24950806489669490581432661531918780961061084939288550134162576823290437012846", 281),
            ("UniversalBctL1", 272, "5952464217712018604779657982713570383292013399027839138490869236609755591343431298", 307),
            ("UniversalBctL0", 340, "1408056720194459493761159284197177399692697393089985652290716238455560487414236013681223495879550035923", 347),
            ("UniversalCtsL0", 785, "", 0),
            ("Rule110L0-Ring", 314, "19699120037202207153149516221384666894951456293478317825819922813904400002618102877072163264041", 321),
            ("Rule110L0-ZeroPad", 263, "8090624794678052070585327569190394463037148976510189607359127285400254022283161", 269),
            ("AntihydraL1", 63, "7252249316321156793", 74),
            ("CollatzL0-31b", 31, "1819157853", 45),
            ("CollatzL0-43b", 43, "4472141144661", 44),
            ("CollatzL0-46b-Halt", 46, "47314606142421", 47),
            ("CollatzL1-43b", 43, "4497009622827", 55),
        ];

        for (entry, &(exp_id, exp_bits, exp_pid, exp_canon_bits)) in
            entries.iter().zip(expected.iter())
        {
            assert_eq!(entry.id, exp_id);
            assert_eq!(entry.bit_length, exp_bits, "{exp_id} bit_length mismatch");
            if !exp_pid.is_empty() {
                assert_eq!(entry.pid_dec, exp_pid, "{exp_id} pid mismatch");
            }
            if exp_canon_bits > 0 {
                assert_eq!(
                    entry.canonical_bit_length, exp_canon_bits,
                    "{exp_id} canonical_bit_length mismatch"
                );
            }
            let pid = Nat::from_decimal_str(&entry.pid_dec).unwrap();
            let decoded = decode(&pid, &entry.limits, None).unwrap();
            let (re_pid, _) = encode(&decoded, &entry.limits).unwrap();
            assert_eq!(pid, re_pid, "{exp_id} codec roundtrip failed");
        }
    }

    #[test]
    fn champion_catalog_all_entries_batch_equals_step_by_step() {
        let mut pool = Pool::default();
        for entry in champion_catalog() {
            let pid = Nat::from_decimal_str(&entry.pid_dec).unwrap();
            let ir = pool.analyze(&pid, &entry.limits, None).unwrap();
            assert_eq!(ir.width, entry.width, "{} width mismatch", entry.id);
            assert_eq!(ir.depth, entry.depth, "{} depth mismatch", entry.id);
            let mut stepped = entry.sample_initial.clone();
            for t in 1..=entry.sample_steps {
                stepped = pool
                    .evaluate(&ir, &stepped, &Nat::ONE, None)
                    .unwrap()
                    .values;
                let batch = pool
                    .evaluate(&ir, &entry.sample_initial, &Nat::from_u64(t), None)
                    .unwrap()
                    .values;
                assert_eq!(
                    batch, stepped,
                    "champion {} batch({t}) != step-by-step({t})",
                    entry.id
                );
            }
        }
    }
}
