use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{Pool, PoolConfig};
use blind_store::{
    CompactMphf, DyadicWeight, EliasFanoVec, SequenceAtlas, SuccinctCluster,
    SuccinctQuotientBuilder, SuccinctQuotientStore,
};
use std::time::{SystemTime, UNIX_EPOCH};

fn temp_path(tag: &str) -> std::path::PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!("blind_w30_{tag}_{nanos}.succ"))
}

#[test]
fn wave30_elias_fano_and_mphf_exact_roundtrip_50k() {
    // 1. Elias-Fano exact random access across 50,000 monotone u64 values with varying gaps!
    let mut vals = Vec::with_capacity(50_000);
    let mut cur = 1u64;
    for i in 0..50_000u64 {
        vals.push(cur);
        cur += 1 + (i.wrapping_mul(2654435761) >> 24);
    }
    let ef = EliasFanoVec::from_sorted(&vals).unwrap();
    assert_eq!(ef.len(), vals.len());
    for (i, &v) in vals.iter().enumerate() {
        assert_eq!(ef.get(i), Some(v), "EliasFano mismatch at idx={i}");
    }
    assert_eq!(ef.get(vals.len()), None);
    // Exact Elias-Fano compression (`~2 + log2(avg_gap)` bits/item vs 8 bytes/u64 raw = 400,000 B)!
    assert!(
        ef.encoded_bytes() < (vals.len() * 7) / 2,
        "expected < 3.5 bytes/item, got {} bytes",
        ef.encoded_bytes()
    );
    // Byte serialization roundtrip!
    let mut buf = Vec::new();
    ef.write_to(&mut buf);
    let (ef2, used) = EliasFanoVec::read_from(&buf).unwrap();
    assert_eq!(used, buf.len());
    assert_eq!(ef, ef2);

    // 2. CompactMphf zero-collision bijection on 20,000 128-bit keys!
    let mut keys = Vec::with_capacity(20_000);
    for i in 0..20_000u64 {
        let mut k = [0u8; 16];
        k[0..8].copy_from_slice(&i.wrapping_mul(0x9e37_79b9_7f4a_7c15).to_le_bytes());
        k[8..16].copy_from_slice(&i.wrapping_mul(0xbf58_476d_1ce4_e5b9).to_le_bytes());
        keys.push(k);
    }
    let mphf = CompactMphf::build(&keys).unwrap();
    let mut seen = vec![false; keys.len()];
    for k in &keys {
        let slot = mphf.slot(k).expect("key must map to slot");
        assert!(slot < keys.len());
        assert!(!seen[slot], "MPHF collision at slot {slot}!");
        seen[slot] = true;
    }
    assert!(seen.iter().all(|&b| b));
}

#[test]
fn wave30_succinct_quotient_store_mmap_atlas_roundtrip_and_checksum() {
    let mut pool = Pool::new(PoolConfig::default());
    let mut atlas = SequenceAtlas::new(Limits::l0());
    atlas.index_range(&mut pool, &Nat::from_u64(1), 2000);
    assert!(atlas.cluster_count() > 50);

    let path = temp_path("atlas_2k");
    let builder = SuccinctQuotientBuilder::from_sequence_atlas(&atlas);
    let bytes_written = builder.build_to_file(&path).unwrap();
    assert!(bytes_written > 0);

    let store = SuccinctQuotientStore::open(&path).unwrap();
    assert_eq!(store.len(), atlas.cluster_count());
    assert_eq!(store.file_bytes(), bytes_written);

    // Every cluster in the original SequenceAtlas must resolve in O(1) with exact fields!
    for c in atlas.clusters() {
        let got = store
            .lookup_hash(&c.quotient_hash)
            .expect("cluster must exist in SuccinctQuotientStore");
        assert_eq!(got.quotient_hash, c.quotient_hash);
        assert_eq!(got.min_pid, c.min_pid.to_u64().unwrap());
        assert_eq!(got.pid_count, c.pid_count);
        assert_eq!(got.weight, c.weight);
        assert_eq!(got.width as usize, c.width);
    }

    // Absent random hash must return None (zero false positives)!
    assert!(store.lookup_hash(&[0xaa; 16]).is_none());
    assert!(store.lookup_hash(&[0x55; 16]).is_none());

    // Drop mmap before modifying/unlinking on Windows!
    drop(store);

    // Tamper 1 byte -> checksum verification MUST reject the corrupted file!
    let mut raw = std::fs::read(&path).unwrap();
    let last = raw.len() - 1;
    raw[last] ^= 0x01;
    let bad_path = temp_path("corrupt");
    std::fs::write(&bad_path, &raw).unwrap();
    assert!(SuccinctQuotientStore::open(&bad_path).is_err());

    let _ = std::fs::remove_file(&path);
    let _ = std::fs::remove_file(&bad_path);

    // Also test synthetic 10,000-cluster succinct snapshot compactness & O(1) lookup!
    let big_path = temp_path("10k");
    let mut b = SuccinctQuotientBuilder::new();
    for i in 1..=10_000u64 {
        let mut h = [0u8; 16];
        h[0..8].copy_from_slice(&i.to_le_bytes());
        h[8..16].copy_from_slice(&(i * 7 + 3).to_le_bytes());
        b.push(SuccinctCluster {
            quotient_hash: h,
            min_pid: i * 13,
            pid_count: (i % 9) + 1,
            weight: DyadicWeight::from_parts(1, (i % 32) as u32 + 1),
            width: ((i % 12) + 1) as u16,
            engine_tag: (i % 5) as u8,
        });
    }
    let big_bytes = b.build_to_file(&big_path).unwrap();
    let big_store = SuccinctQuotientStore::open(&big_path).unwrap();
    assert_eq!(big_store.len(), 10_000);
    // ~55 bytes/cluster total including Elias-Fano + MPHF + 48B full payload!
    assert!(big_bytes < 10_000 * 65);
    let mut probe = [0u8; 16];
    probe[0..8].copy_from_slice(&7777u64.to_le_bytes());
    probe[8..16].copy_from_slice(&(7777u64 * 7 + 3).to_le_bytes());
    let hit = big_store.lookup_hash(&probe).unwrap();
    assert_eq!(hit.min_pid, 7777 * 13);
    drop(big_store);
    let _ = std::fs::remove_file(&big_path);
}
