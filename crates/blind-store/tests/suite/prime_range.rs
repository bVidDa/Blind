use blind_store::PrimeAtlas;

#[test]
fn prime_scan_counts_only_representable_positive_pids() {
    let last = u128::MAX;
    for (p0, count, scanned) in [
        (last, 0, 0),
        (last, 1, 1),
        (last - 1, 2, 2),
        (last, 2, 1),
        (last - 1, 4096, 2),
        (0, 3, 2),
    ] {
        assert_eq!(
            PrimeAtlas::validate_range(p0, count).is_ok(),
            count == scanned
        );
        let atlas = PrimeAtlas::build_range(p0, count, "l0");
        assert_eq!(atlas.scanned_pids(), scanned);
        assert_eq!(atlas, PrimeAtlas::build_range(p0.max(1), scanned, "l0"));
    }
}
