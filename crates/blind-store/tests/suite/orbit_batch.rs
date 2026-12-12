use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{census::EngineClass, Pool, PoolConfig};
use blind_ir::{region_from_flat_ops, CompactOp};
use blind_store::{
    seq_search::OrbitBatch, DyadicWeight, QuotientCluster, QuotientMode, SequenceAtlas,
};

#[test]
fn orbit_batch_matches_individual_queries_including_tails() {
    let prefixes = [
        vec![],
        vec![Nat::ONE],
        vec![Nat::ZERO, Nat::ONE],
        vec![Nat::ZERO],
        vec![Nat::ZERO; 6],
        vec![Nat::from_u64(99)],
        vec![Nat::ONE, Nat::from_u64(2)],
        vec![Nat::ONE],
    ];
    let mut pool = Pool::new(PoolConfig {
        max_ram_bytes: 32 * 1024,
        ..PoolConfig::default()
    });
    for (limits, mode) in [
        (Limits::l0(), QuotientMode::Syntactic),
        (
            Limits::d0(),
            QuotientMode::Behavioral {
                observable_ports: 2,
            },
        ),
        (Limits::default(), QuotientMode::Syntactic),
    ] {
        let mut atlas = SequenceAtlas::new_with_mode(limits, mode);
        assert_eq!(atlas.index_range(&mut pool, &Nat::ONE, 240), 240);
        assert!(atlas.cluster_count() > 32);
        for (seed, var, len, cap) in [
            (vec![], 0, 0, 1),
            (vec![Nat::ONE], 0, 1, 1),
            (vec![Nat::ONE, Nat::ONE], 0, 33, 5),
            (vec![Nat::ONE], 1, 35, 32),
            (vec![Nat::ONE; 8], 0, 6, 5),
            (vec![], usize::MAX, 2, 1),
            (vec![Nat::from_le_bytes(&[255; 24])], 0, 8, 1),
            (vec![Nat::ONE], 0, 6, 0),
            (vec![Nat::ONE, Nat::ONE], 0, 4, usize::MAX),
        ] {
            let qs: Vec<_> = prefixes.iter().cycle().take(len).cloned().collect();
            let expected: Vec<_> = qs
                .iter()
                .map(|q| atlas.query_orbit(&mut pool, &seed, var, q, cap))
                .collect();
            assert_eq!(
                atlas.query_orbit_batch(&mut pool, &seed, var, &qs, cap),
                expected
            );
        }
    }
}

fn doubling_cluster() -> QuotientCluster {
    let ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[], &[0, 1]),
            CompactOp::from_slices(&[1], &[], &[0]),
        ],
        2,
    );
    QuotientCluster {
        quotient_hash: [0; 16],
        weight: DyadicWeight::from_parts(1, 64),
        pid_count: 1,
        min_pid: Nat::ONE,
        width: ir.width,
        engine_class: EngineClass::PureD0Unguarded,
        ir,
    }
}

#[test]
fn orbit_batch_retains_short_predictions_before_a_failed_step_and_stable_ties() {
    let mut config = PoolConfig::default();
    config.bit_budget.max_value_bits = Some(2);
    let mut pool = Pool::new(config);
    let seed = [Nat::ONE];
    let qs = [vec![], vec![Nat::from_u64(2)], vec![Nat::ZERO]];
    let mut batch = OrbitBatch::new(&seed, 0, &qs, 1).unwrap();
    let mut c = doubling_cluster();
    assert!(batch.push(&mut pool, &c));
    c.quotient_hash = [1; 16];
    assert!(batch.push(&mut pool, &c));
    let out = batch.finish();
    assert_eq!(out[0].matches.len(), 1);
    assert_eq!(out[0].matches[0].quotient_hash, [0; 16]);
    assert_eq!(out[0].matches[0].posterior_decimal, "0.500000");
    assert_eq!(out[0].next_predictions[0].value, Nat::from_u64(2));
    assert_eq!(
        out[0].next_predictions[0].weight,
        DyadicWeight::from_parts(1, 63)
    );
    assert_eq!(out[0].matching_clusters, 2);
    assert_eq!(out[1].matching_clusters, 0);
    assert_eq!(out[2].matching_clusters, 0);
}

#[test]
fn orbit_batch_rejects_unbounded_or_inexact_streams() {
    let qs = [vec![], vec![Nat::ONE]];
    assert!(OrbitBatch::new(&[], 0, &qs[..1], 1).is_none());
    assert!(OrbitBatch::new(&[], 0, &qs, 0).is_none());
    assert!(OrbitBatch::new(&[], 0, &qs, 33).is_none());
    let mut pool = Pool::default();
    let mut c = doubling_cluster();
    let mut batch = OrbitBatch::new(&[], 0, &qs, 1).unwrap();
    c.weight = DyadicWeight::from_parts(1, 65);
    assert!(!batch.push(&mut pool, &c));
    c.weight = DyadicWeight::from_parts(3, 1);
    assert!(!batch.push(&mut pool, &c));
    c.pid_count = u64::MAX;
    assert!(batch.push(&mut pool, &c));
    assert!(!batch.push(&mut pool, &c));
}
