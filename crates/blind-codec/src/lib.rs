pub mod alphabet;
pub mod codec;
pub mod l1h1_d0_fast;

pub use alphabet::{build_alphabet, shape_id, shape_of, CALL_SHAPES, FORMAT_ID, ORDINARY_SHAPES};
pub use codec::{
    decode, decode_events_with, encode, translate, CodecError, Event, Limits, Node, Row,
};
pub use l1h1_d0_fast::{
    decode_l1h1_d0_u64, DecodedL1H1D0, FastCallHeader, FastD0Row, MAX_FAST_L1H1_D0_ROWS,
};

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::Nat;
    use smallvec::smallvec;

    fn ord_single(v: u32) -> Node {
        Node::Ordinary(Row::new(smallvec![v], smallvec![], smallvec![]))
    }

    fn call_timer(t: u32, body: Vec<Node>) -> Node {
        Node::Call {
            header: Row::new(smallvec![t], smallvec![], smallvec![]),
            body,
        }
    }

    #[test]
    fn canonical_vectors_from_format_spec() {
        let unlimited = Limits::default();
        assert_eq!(
            decode(&Nat::from_u64(1), &unlimited, None).unwrap(),
            vec![ord_single(0)]
        );
        assert_eq!(
            decode(&Nat::from_u64(19), &unlimited, None).unwrap(),
            vec![call_timer(0, vec![ord_single(1)])]
        );
        assert_eq!(
            decode(&Nat::from_u64(415), &unlimited, None).unwrap(),
            vec![call_timer(0, vec![call_timer(1, vec![ord_single(2)])])]
        );
        assert_eq!(
            decode(&Nat::from_u64(11151), &unlimited, None).unwrap(),
            vec![call_timer(0, vec![ord_single(1)]), ord_single(2)]
        );
        assert_eq!(
            decode(&Nat::from_u64(245319), &unlimited, None).unwrap(),
            vec![call_timer(
                0,
                vec![call_timer(1, vec![ord_single(2)]), ord_single(3)]
            )]
        );
        assert_eq!(
            decode(&Nat::from_u64(5633207), &unlimited, None).unwrap(),
            vec![
                call_timer(0, vec![call_timer(1, vec![ord_single(2)])]),
                ord_single(3)
            ]
        );
    }

    #[test]
    fn roundtrip_and_translate_vectors() {
        let l0 = Limits::l0();
        let unlimited = Limits::default();
        assert_eq!(
            translate(&Nat::from_u64(343), &l0, &unlimited).unwrap(),
            Nat::from_u64(507)
        );
        assert_eq!(
            translate(&Nat::from_u64(507), &unlimited, &l0).unwrap(),
            Nat::from_u64(343)
        );

        for pid in 1u64..=2000 {
            let n = Nat::from_u64(pid);
            let tree = decode(&n, &unlimited, None).unwrap();
            let (reencoded, _) = encode(&tree, &unlimited).unwrap();
            assert_eq!(reencoded, n, "failed canonical roundtrip at PID {pid}");
        }

        let spaces = [
            Limits::l0(),
            Limits::d0(),
            Limits {
                max_depth: Some(1),
                max_deltas: Some(0),
                max_variables: Some(4),
                max_children: Some(1),
            },
            Limits {
                max_depth: Some(2),
                max_deltas: Some(2),
                max_variables: Some(3),
                max_children: Some(2),
            },
        ];
        for lim in spaces {
            for pid in 1u64..=300 {
                let n = Nat::from_u64(pid);
                let tree = decode(&n, &lim, None).unwrap();
                let (reencoded, _) = encode(&tree, &lim).unwrap();
                assert_eq!(reencoded, n, "failed roundtrip for {lim:?} at PID {pid}");
                let canonical = translate(&n, &lim, &unlimited).unwrap();
                let back = translate(&canonical, &unlimited, &lim).unwrap();
                assert_eq!(back, n);
            }
        }
    }

    #[test]
    fn v1_materialization_guard_and_deep_nesting() {
        let v1 = Limits {
            max_variables: Some(1),
            ..Limits::default()
        };
        let huge = Nat::from_u64(1_000_000_000);
        let err = decode(&huge, &v1, Some(100)).unwrap_err();
        assert_eq!(err, CodecError::InstructionLimitExceeded);

        // Build a 120-level deep tree and roundtrip it
        let mut node = ord_single(120);
        for level in (0u32..120).rev() {
            node = call_timer(level, vec![node]);
        }
        let (pid, _) = encode(&[node.clone()], &Limits::default()).unwrap();
        let decoded = decode(&pid, &Limits::default(), None).unwrap();
        assert_eq!(decoded, vec![node]);
    }
}
