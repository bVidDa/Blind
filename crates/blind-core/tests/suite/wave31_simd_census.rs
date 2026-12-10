use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::census::run_census_with_options;
use blind_core::l0::run_l0_simd_census;
use std::collections::BTreeMap;

#[test]
fn wave31_simd_census_exact_parity_100k_and_32b_tail() {
    let lim = Limits::l0();

    // 1. Exact bit-for-bit parity on 1..=100,000 (crossing unaligned + aligned q-blocks)!
    let ref_rep = run_census_with_options(&Nat::from_u64(1), 100_000, &lim, 0, Some(4), false);
    let simd_rep = run_l0_simd_census(1, 100_000, Some(4), true);
    assert_eq!(simd_rep.count, 100_000);
    let ref_map: BTreeMap<String, u64> = ref_rep
        .classes
        .iter()
        .map(|c| (c.class.label(), c.count))
        .collect();
    let simd_map: BTreeMap<String, u64> = simd_rep.class_counts.iter().cloned().collect();
    assert_eq!(
        simd_map, ref_map,
        "SIMD L0 census MUST match standard census 100.0000% on 1..100k!"
    );

    // 2. Unaligned sub-block range starting mid-q-block (start = 7, count = 5_003)!
    let ref_u = run_census_with_options(&Nat::from_u64(7), 5_003, &lim, 0, Some(2), false);
    let simd_u = run_l0_simd_census(7, 5_003, Some(2), false);
    let ref_u_map: BTreeMap<String, u64> = ref_u
        .classes
        .iter()
        .map(|c| (c.class.label(), c.count))
        .collect();
    let simd_u_map: BTreeMap<String, u64> = simd_u.class_counts.iter().cloned().collect();
    assert_eq!(simd_u_map, ref_u_map);

    // 3. 32-bit tail parity (`4,293,967,296`, 25,000 PIDs) + frontier collection!
    let start32 = 4_293_967_296u64;
    let ref_32 = run_census_with_options(&Nat::from_u64(start32), 25_000, &lim, 0, Some(4), false);
    let simd_32 = run_l0_simd_census(start32, 25_000, Some(4), true);
    let ref_32_map: BTreeMap<String, u64> = ref_32
        .classes
        .iter()
        .map(|c| (c.class.label(), c.count))
        .collect();
    let simd_32_map: BTreeMap<String, u64> = simd_32.class_counts.iter().cloned().collect();
    assert_eq!(
        simd_32_map, ref_32_map,
        "SIMD L0 census MUST match standard census 100.0000% on 32b tail!"
    );
    assert!(
        !simd_32.frontier_pids.is_empty(),
        "32b tail must collect non-empty frontier PIDs"
    );
}
