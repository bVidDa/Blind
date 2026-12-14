use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use blind_bigint::Nat;
use blind_core::pool::Limits;
use blind_core::Pool;
use blind_ir::past::{compute_backward_basin, PastCone, PastExpr};
use blind_ir::IrHash;
use blind_store::{
    ConeIneqRecord, ConeRecord, DiskStore, PastForestRecord, PhaseAtlasRecord, PhaseDensityRecord,
    PhaseRegionRecord, PrimeAtlas, QuotientRecord, SCHEMA_VERSION, SENTINEL_GLOBAL_HASH,
    SLOT_PAST_FOREST, SLOT_PHASE_ATLAS, SLOT_PRIME_ATLAS, SLOT_QUOTIENT_FORWARD,
    SLOT_QUOTIENT_REVERSE,
};

fn tmp_db(tag: &str) -> PathBuf {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "blind_w72_{tag}_{}_{stamp}.sqlite",
        std::process::id()
    ))
}

fn rm_db(path: &Path) {
    for ext in ["", "-wal", "-shm"] {
        let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
    }
}

#[test]
fn schema_version_remains_five_and_slot_constants_match_spec() {
    assert_eq!(SCHEMA_VERSION, 5);
    assert_eq!(SENTINEL_GLOBAL_HASH, [0u8; 16]);
    assert_eq!(SLOT_PAST_FOREST, 110);
    assert_eq!(SLOT_PHASE_ATLAS, 111);
    assert_eq!(SLOT_QUOTIENT_FORWARD, 112);
    assert_eq!(SLOT_QUOTIENT_REVERSE, 113);
    assert_eq!(SLOT_PRIME_ATLAS, 114);
}

#[test]
fn preexisting_v5_db_roundtrips_all_slots_110_through_114_without_breaking_pool_load() {
    let path = tmp_db("all_slots");

    // Step 1: Create a pure pre-existing v5 DB with normal Pool facts and close it.
    let (ir7_hash, ir1771_hash, ir1771_cones) = {
        let mut pool = Pool::default();
        let ir7 = pool
            .analyze(&Nat::from_u64(7), &Limits::default(), None)
            .unwrap();
        let _ = pool
            .evaluate(
                &ir7,
                &[Nat::from_u64(3), Nat::from_u64(4)],
                &Nat::from_u64(10),
                Some(0),
            )
            .unwrap();
        let ir1771 = pool
            .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
            .unwrap();
        let basin = compute_backward_basin(ir1771.flat_ops().unwrap(), ir1771.width, 0, 4, 16);
        let cone_recs: Vec<ConeRecord> = basin.cones.iter().map(ConeRecord::from).collect();
        // Verify lossless PastCone <-> ConeRecord roundtrip on real basin cones.
        for (orig, rec) in basin.cones.iter().zip(&cone_recs) {
            let back = PastCone::try_from(rec).unwrap();
            assert_eq!(&back, orig);
        }

        let mut store = DiskStore::open(&path).unwrap();
        assert_eq!(store.schema_version().unwrap(), 5);
        assert!(store.save_pool(&mut pool).unwrap() >= 3);
        (ir7.ir_hash, ir1771.ir_hash, cone_recs)
    };

    // Build expected records for all 5 new slots 110..114.
    let forest_rec = PastForestRecord {
        width: 3,
        exact_goe_num: Nat::from_decimal_str("123456789012345678901234567890").unwrap(),
        exact_goe_den: Nat::from_decimal_str("987654321098765432109876543210").unwrap(),
        in_degree_counts: vec![(0, 17), (1, 42), (2, 9), (u32::MAX, 3)],
        saturated_basin_cones: Some(ir1771_cones.clone()),
    };

    let atlas_sv0 = PhaseAtlasRecord {
        width: 3,
        stop_var: 0,
        regions: vec![
            PhaseRegionRecord {
                zero_mask: 0b001,
                pos_mask: 0b110,
                ineqs: vec![
                    ConeIneqRecord {
                        coeffs: vec![0, 1, -2],
                        strict: false,
                    },
                    ConeIneqRecord {
                        coeffs: vec![i64::MIN, 0, i64::MAX],
                        strict: true,
                    },
                ],
                phase_tag: 1,
                phase_param: 0,
                cert_tag: 2,
                density_num: Nat::from_u64(1),
                density_den: Nat::from_u64(4),
                arith_filter: None,
            },
            PhaseRegionRecord {
                zero_mask: 0b000,
                pos_mask: 0b111,
                ineqs: vec![ConeIneqRecord {
                    coeffs: vec![3, -1, 1],
                    strict: true,
                }],
                phase_tag: 3,
                phase_param: 99,
                cert_tag: 5,
                density_num: Nat::from_u64(3),
                density_den: Nat::from_u64(4),
                arith_filter: None,
            },
        ],
        aggregate_densities: vec![
            PhaseDensityRecord {
                phase_tag: 1,
                num: Nat::from_u64(1),
                den: Nat::from_u64(4),
            },
            PhaseDensityRecord {
                phase_tag: 3,
                num: Nat::from_u64(3),
                den: Nat::from_u64(4),
            },
        ],
        backward_basin_cones: Some(ir1771_cones),
    };

    let atlas_sv2 = PhaseAtlasRecord {
        width: 3,
        stop_var: 2,
        regions: vec![],
        aggregate_densities: vec![PhaseDensityRecord {
            phase_tag: 2,
            num: Nat::ONE,
            den: Nat::ONE,
        }],
        backward_basin_cones: None,
    };

    let bhash_colliding: [u8; 16] = [
        0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xA0, 0xB0, 0xC0, 0xD0, 0xE0, 0xF0,
        0x01,
    ];
    let bhash_neighbor: [u8; 16] = [
        0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xA0, 0xB0, 0xC0, 0xD0, 0xE0, 0xF0,
        0x02,
    ];
    let bhash_max: [u8; 16] = [0xFF; 16];

    let ir_c1 = IrHash([0x01; 16]);
    let ir_c2 = IrHash([0x02; 16]);
    let ir_c3 = IrHash([0x03; 16]);
    let ir_nb = IrHash([0x04; 16]);
    let ir_mx = IrHash([0x05; 16]);

    let q_c1 = QuotientRecord {
        behavioral_hash: bhash_colliding,
        level: 2,
        width: 3,
        pid_dec: "101".to_string(),
        limits_tag: 0,
    };
    let q_c2 = QuotientRecord {
        behavioral_hash: bhash_colliding,
        level: 2,
        width: 3,
        pid_dec: "202".to_string(),
        limits_tag: 0,
    };
    let q_c3 = QuotientRecord {
        behavioral_hash: bhash_colliding,
        level: 2,
        width: 3,
        pid_dec: "303".to_string(),
        limits_tag: 1,
    };
    let q_nb = QuotientRecord {
        behavioral_hash: bhash_neighbor,
        level: 1,
        width: 2,
        pid_dec: "404".to_string(),
        limits_tag: 0,
    };
    let q_mx = QuotientRecord {
        behavioral_hash: bhash_max,
        level: 3,
        width: 4,
        pid_dec: "99999999999999999999999999".to_string(),
        limits_tag: 2,
    };

    let prime_atlas_l0 = PrimeAtlas::build_range(1, 200, "l0");
    assert!(!prime_atlas_l0.is_empty());
    let prime_atlas_d0 = PrimeAtlas::build_range(1, 50, "d0");

    // Step 2: Reopen pre-existing v5 DB, write all 5 slots 110..114, and close.
    {
        let mut store = DiskStore::open(&path).unwrap();
        assert_eq!(store.schema_version().unwrap(), 5);

        assert!(store.save_past_forest(&ir1771_hash, &forest_rec).unwrap() > 0);
        assert!(store.save_phase_atlas(&ir1771_hash, &atlas_sv0).unwrap() > 0);
        assert!(store.save_phase_atlas(&ir1771_hash, &atlas_sv2).unwrap() > 0);

        // Write colliding quotients + neighbor + 0xFF..FF boundary hash.
        assert!(store.save_quotient(&ir_c1, &q_c1).unwrap() > 0);
        assert!(
            store
                .save_quotient_batch(&[
                    (ir_c2, q_c2.clone()),
                    (ir_c3, q_c3.clone()),
                    (ir_nb, q_nb.clone()),
                    (ir_mx, q_mx.clone()),
                ])
                .unwrap()
                > 0
        );

        // Save two distinct PrimeAtlas snapshots under different Limits keys.
        let t_save = Instant::now();
        assert!(
            store
                .save_prime_atlas(&Limits::l0(), &Nat::ONE, 200, &prime_atlas_l0)
                .unwrap()
                > 0
        );
        let save_ms = t_save.elapsed().as_millis();
        assert!(
            save_ms < 500,
            "save_prime_atlas unexpectedly slow: {save_ms} ms"
        );

        assert!(
            store
                .save_prime_atlas(&Limits::d0(), &Nat::ONE, 50, &prime_atlas_d0)
                .unwrap()
                > 0
        );

        assert_eq!(store.schema_version().unwrap(), 5);
    }

    // Step 3: Reopen (readonly AND readwrite) and verify exact round-trip of all 5 slots + Pool!
    for readonly in [true, false] {
        let store = if readonly {
            DiskStore::open_readonly(&path).unwrap()
        } else {
            DiskStore::open(&path).unwrap()
        };
        assert_eq!(store.schema_version().unwrap(), 5);

        // Existing Pool facts still load cleanly without choking on slots 110..114.
        let mut pool2 = Pool::default();
        assert!(store.load_into_pool(&mut pool2).unwrap() >= 3);
        assert!(pool2.get_ir(&ir7_hash).is_some());
        assert!(pool2.get_ir(&ir1771_hash).is_some());

        // Slot 110: PastForestRecord exact round-trip.
        assert_eq!(
            store.load_past_forest(&ir1771_hash).unwrap(),
            Some(forest_rec.clone())
        );
        assert_eq!(store.load_past_forest(&ir7_hash).unwrap(), None);

        // Slot 111: PhaseAtlasRecord exact round-trip for multiple stop_vars.
        assert_eq!(
            store.load_phase_atlas(&ir1771_hash, 0).unwrap(),
            Some(atlas_sv0.clone())
        );
        assert_eq!(
            store.load_phase_atlas(&ir1771_hash, 2).unwrap(),
            Some(atlas_sv2.clone())
        );
        assert_eq!(store.load_phase_atlas(&ir1771_hash, 1).unwrap(), None);

        // Slot 112: Forward QuotientRecord lookup.
        assert_eq!(store.load_quotient(&ir_c1).unwrap(), Some(q_c1.clone()));
        assert_eq!(store.load_quotient(&ir_c2).unwrap(), Some(q_c2.clone()));
        assert_eq!(store.load_quotient(&ir_mx).unwrap(), Some(q_mx.clone()));
        assert_eq!(store.load_quotient(&ir7_hash).unwrap(), None);

        // Slot 113: O(log N) reverse prefix lookup across colliding PIDs!
        let colliding = store.lookup_quotient_by_hash(bhash_colliding).unwrap();
        assert_eq!(colliding, vec![q_c1.clone(), q_c2.clone(), q_c3.clone()]);
        assert_eq!(
            store.lookup_quotient_by_hash(bhash_neighbor).unwrap(),
            vec![q_nb.clone()]
        );
        assert_eq!(
            store.lookup_quotient_by_hash(bhash_max).unwrap(),
            vec![q_mx.clone()]
        );
        assert!(store
            .lookup_quotient_by_hash([0x42; 16])
            .unwrap()
            .is_empty());

        // Slot 114: PrimeAtlas exact entry-for-entry equality + fast load.
        let t_load = Instant::now();
        let loaded_l0 = store
            .load_prime_atlas(&Limits::l0(), &Nat::ONE, 200)
            .unwrap()
            .expect("PrimeAtlas L0 must exist");
        let load_us = t_load.elapsed().as_micros();
        assert_eq!(loaded_l0, prime_atlas_l0);
        assert_eq!(loaded_l0.entries(), prime_atlas_l0.entries());
        assert_eq!(
            store
                .load_prime_atlas(&Limits::d0(), &Nat::ONE, 50)
                .unwrap(),
            Some(prime_atlas_d0.clone())
        );
        // Different count or p0 must miss cleanly.
        assert_eq!(
            store
                .load_prime_atlas(&Limits::l0(), &Nat::ONE, 201)
                .unwrap(),
            None
        );
        assert_eq!(
            store
                .load_prime_atlas(&Limits::l0(), &Nat::from_u64(2), 200)
                .unwrap(),
            None
        );
        // Sanity check that load is fast (generous bound for debug mode on CI/Windows).
        assert!(
            load_us < 50_000,
            "load_prime_atlas took {load_us} us (expected sub-ms in release)"
        );
    }

    // Step 4: Updating an ir_hash's behavioral_hash cleans up its stale reverse index entry.
    {
        let mut store = DiskStore::open(&path).unwrap();
        let updated_c2 = QuotientRecord {
            behavioral_hash: bhash_neighbor,
            level: 2,
            width: 3,
            pid_dec: "202".to_string(),
            limits_tag: 0,
        };
        store.save_quotient(&ir_c2, &updated_c2).unwrap();

        let remaining = store.lookup_quotient_by_hash(bhash_colliding).unwrap();
        assert_eq!(remaining, vec![q_c1, q_c3]);
        let moved = store.lookup_quotient_by_hash(bhash_neighbor).unwrap();
        assert_eq!(moved, vec![updated_c2.clone(), q_nb]);
        assert_eq!(store.load_quotient(&ir_c2).unwrap(), Some(updated_c2));
    }

    rm_db(&path);
}

#[test]
fn cone_record_bridge_rejects_invalid_dimensions() {
    let valid = PastCone {
        k: 2,
        zero_mask: 1,
        pos_mask: 2,
        ineqs: smallvec::smallvec![(PastExpr::from_slice(&[1, -1]), true)],
    };
    let rec = ConeRecord::from(&valid);
    assert_eq!(PastCone::try_from(&rec).unwrap(), valid);

    let too_wide = ConeRecord {
        width: 99,
        zero_mask: 0,
        pos_mask: 0,
        ineqs: vec![],
    };
    assert!(PastCone::try_from(&too_wide).is_err());
}
