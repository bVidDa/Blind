//! Zero-allocation stack decoder for the `L1H1-D0` sublanguage (`Limits::l1h1_d0()`).
//!
//! Mirrors `EventDecodeState::step` in `codec.rs` for:
//! - `max_depth = Some(1)`
//! - `max_deltas = Some(0)`
//! - `max_variables = None`
//! - `max_children = Some(1)`
//!
//! Returns `Copy` stack structs without heap allocation or any dependency on `blind-ir`.

use crate::alphabet::shape_of;

/// Maximum total ordinary rows (pre + body + post) held in [`DecodedL1H1D0`].
pub const MAX_FAST_L1H1_D0_ROWS: usize = 32;

/// Stack-allocated delta-free (`nsrc == 1`) ordinary instruction row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct FastD0Row {
    pub source: u32,
    pub guards: [u32; 2],
    pub targets: [u32; 2],
    pub nguard: u8,
    pub ntarget: u8,
}

impl FastD0Row {
    #[inline]
    #[must_use]
    pub fn guard_slice(&self) -> &[u32] {
        &self.guards[..self.nguard as usize]
    }

    #[inline]
    #[must_use]
    pub fn target_slice(&self) -> &[u32] {
        &self.targets[..self.ntarget as usize]
    }
}

/// Stack-allocated `CALL` header (`timer`, optional `guard`, optional `counter`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FastCallHeader {
    pub timer: u32,
    pub guard: Option<u32>,
    pub counter: Option<u32>,
}

/// Zero-allocation decoded representation of a `u64` PID under `Limits::l1h1_d0()`.
///
/// Ordinary rows are packed contiguously in `rows[0..total_rows()]`:
/// - `pre_rows()`  = `&rows[..pre_len]`
/// - `body_rows()` = `&rows[pre_len..pre_len + body_len]`
/// - `post_rows()` = `&rows[pre_len + body_len..pre_len + body_len + post_len]`
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DecodedL1H1D0 {
    pub width: u32,
    pub rows: [FastD0Row; MAX_FAST_L1H1_D0_ROWS],
    pub pre_len: u8,
    pub call: Option<FastCallHeader>,
    pub body_len: u8,
    pub post_len: u8,
}

impl DecodedL1H1D0 {
    #[inline]
    #[must_use]
    pub fn pre_rows(&self) -> &[FastD0Row] {
        &self.rows[..self.pre_len as usize]
    }

    #[inline]
    #[must_use]
    pub fn body_rows(&self) -> &[FastD0Row] {
        let start = self.pre_len as usize;
        &self.rows[start..start + self.body_len as usize]
    }

    #[inline]
    #[must_use]
    pub fn post_rows(&self) -> &[FastD0Row] {
        let start = (self.pre_len as usize) + (self.body_len as usize);
        &self.rows[start..start + self.post_len as usize]
    }

    #[inline]
    #[must_use]
    pub const fn total_rows(&self) -> usize {
        (self.pre_len as usize) + (self.body_len as usize) + (self.post_len as usize)
    }

    #[inline]
    #[must_use]
    pub const fn has_call(&self) -> bool {
        self.call.is_some()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DecodePhase {
    PreCall,
    CallFirst,
    CallRest,
    PostCall,
}

#[inline]
fn bisect_left_small(slice: &[u32], val: u32) -> usize {
    let mut i = 0;
    while i < slice.len() && slice[i] < val {
        i += 1;
    }
    i
}

#[inline]
fn insert_sorted_fixed<const N: usize>(buf: &mut [u32; N], len: &mut usize, val: u32) {
    let mut pos = *len;
    while pos > 0 && buf[pos - 1] > val {
        buf[pos] = buf[pos - 1];
        pos -= 1;
    }
    buf[pos] = val;
    *len += 1;
}

#[inline]
fn select_var_fast(mut rank: u32, blocked: &[u32], previous: &[u32]) -> u32 {
    for &variable in previous {
        let pos = variable - bisect_left_small(blocked, variable) as u32;
        if pos > rank {
            break;
        }
        rank += 1;
    }
    let mut low = 0usize;
    let mut high = blocked.len();
    while low < high {
        let mid = (low + high) / 2;
        if blocked[mid] - (mid as u32) <= rank {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    rank + (low as u32)
}

#[inline]
fn read_roles_u64(
    cursor: &mut u64,
    shape: (u8, u8, u8),
    mut total: u32,
    blocked: &[u32],
) -> (FastD0Row, u32) {
    let mut available = total - (blocked.len() as u32);
    let mut previous = [0u32; 6];
    let mut prev_len = 0usize;
    let counts = [shape.0 as usize, shape.1 as usize, shape.2 as usize];
    let mut groups = [[0u32; 2]; 3];
    let mut group_lens = [0u8; 3];

    for (gi, &count) in counts.iter().enumerate() {
        let mut old = [0u32; 2];
        let mut old_len = 0usize;
        let mut start: u32 = 0;
        for _ in 0..count {
            if start == available {
                break;
            }
            let radix = u64::from(available - start + 1);
            let choice = *cursor % radix;
            *cursor /= radix;
            if choice == 0 {
                break;
            }
            start += choice as u32;
            let mut variable = start - 1;
            if !blocked.is_empty() {
                variable = select_var_fast(variable, blocked, &previous[..prev_len]);
            } else {
                for &gap in &previous[..prev_len] {
                    if gap > variable {
                        break;
                    }
                    variable += 1;
                }
            }
            old[old_len] = variable;
            old_len += 1;
        }
        let fresh = (count - old_len) as u32;
        let mut g_idx = 0usize;
        for &v in &old[..old_len] {
            groups[gi][g_idx] = v;
            g_idx += 1;
        }
        for offset in 0..fresh {
            groups[gi][g_idx] = total + offset;
            g_idx += 1;
        }
        group_lens[gi] = g_idx as u8;
        total += fresh;
        available -= old_len as u32;
        for &v in &old[..old_len] {
            insert_sorted_fixed(&mut previous, &mut prev_len, v);
        }
    }

    debug_assert_eq!(group_lens[0], 1);
    (
        FastD0Row {
            source: groups[0][0],
            guards: groups[1],
            targets: groups[2],
            nguard: group_lens[1],
            ntarget: group_lens[2],
        },
        total,
    )
}

/// Zero-allocation stack decoder for a `u64` PID under `Limits::l1h1_d0()`.
///
/// Returns `None` if `pid == 0` or if the decoded program exceeds [`MAX_FAST_L1H1_D0_ROWS`]
/// ordinary instructions.
#[must_use]
pub fn decode_l1h1_d0_u64(pid: u64) -> Option<DecodedL1H1D0> {
    if pid == 0 {
        return None;
    }
    let mut cursor = pid;
    let mut total: u32 = 0;
    let mut phase = DecodePhase::PreCall;
    let mut blocked = [0u32; 2];
    let mut nblocked = 0usize;

    let mut rows = [FastD0Row::default(); MAX_FAST_L1H1_D0_ROWS];
    let mut row_count = 0usize;
    let mut pre_len = 0u8;
    let mut call: Option<FastCallHeader> = None;
    let mut body_len = 0u8;
    let mut post_len = 0u8;

    while cursor != 0 || phase == DecodePhase::CallFirst {
        match phase {
            DecodePhase::PreCall => {
                cursor -= 1;
                let choice = (cursor % 13) as u8;
                cursor /= 13;
                if choice < 9 {
                    if row_count == MAX_FAST_L1H1_D0_ROWS {
                        return None;
                    }
                    let sid = choice * 2;
                    let (row, next_total) = read_roles_u64(&mut cursor, shape_of(sid), total, &[]);
                    total = next_total;
                    rows[row_count] = row;
                    row_count += 1;
                    pre_len += 1;
                } else {
                    let sid = 18 + (choice - 9);
                    let (hdr, next_total) = read_roles_u64(&mut cursor, shape_of(sid), total, &[]);
                    total = next_total;
                    let timer = hdr.source;
                    let guard = (hdr.nguard == 1).then_some(hdr.guards[0]);
                    let counter = (hdr.ntarget == 1).then_some(hdr.targets[0]);
                    nblocked = 0;
                    insert_sorted_fixed(&mut blocked, &mut nblocked, timer);
                    if let Some(c) = counter {
                        insert_sorted_fixed(&mut blocked, &mut nblocked, c);
                    }
                    call = Some(FastCallHeader {
                        timer,
                        guard,
                        counter,
                    });
                    phase = DecodePhase::CallFirst;
                }
            }
            DecodePhase::CallFirst => {
                let choice = (cursor % 9) as u8;
                cursor /= 9;
                if row_count == MAX_FAST_L1H1_D0_ROWS {
                    return None;
                }
                let sid = choice * 2;
                let (row, next_total) =
                    read_roles_u64(&mut cursor, shape_of(sid), total, &blocked[..nblocked]);
                total = next_total;
                rows[row_count] = row;
                row_count += 1;
                body_len += 1;
                phase = DecodePhase::CallRest;
            }
            DecodePhase::CallRest => {
                cursor -= 1;
                let choice = (cursor % 10) as u8;
                cursor /= 10;
                if choice == 9 {
                    nblocked = 0;
                    cursor += 1;
                    phase = DecodePhase::PostCall;
                } else {
                    if row_count == MAX_FAST_L1H1_D0_ROWS {
                        return None;
                    }
                    let sid = choice * 2;
                    let (row, next_total) =
                        read_roles_u64(&mut cursor, shape_of(sid), total, &blocked[..nblocked]);
                    total = next_total;
                    rows[row_count] = row;
                    row_count += 1;
                    body_len += 1;
                }
            }
            DecodePhase::PostCall => {
                cursor -= 1;
                let choice = (cursor % 9) as u8;
                cursor /= 9;
                if row_count == MAX_FAST_L1H1_D0_ROWS {
                    return None;
                }
                let sid = choice * 2;
                let (row, next_total) = read_roles_u64(&mut cursor, shape_of(sid), total, &[]);
                total = next_total;
                rows[row_count] = row;
                row_count += 1;
                post_len += 1;
            }
        }
    }

    Some(DecodedL1H1D0 {
        width: total,
        rows,
        pre_len,
        call,
        body_len,
        post_len,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::{decode, Limits, Node, Row};
    use blind_bigint::Nat;

    fn assert_row_eq(fast: &FastD0Row, slow: &Row, pid: u64) {
        assert_eq!(slow.sources.as_slice(), &[fast.source], "PID {pid} sources");
        assert_eq!(
            slow.guards.as_slice(),
            fast.guard_slice(),
            "PID {pid} guards"
        );
        assert_eq!(
            slow.targets.as_slice(),
            fast.target_slice(),
            "PID {pid} targets"
        );
    }

    fn assert_parity(pid: u64) {
        let fast = decode_l1h1_d0_u64(pid).unwrap_or_else(|| panic!("fast decode None at {pid}"));
        let slow = decode(&Nat::from_u64(pid), &Limits::l1h1_d0(), None)
            .unwrap_or_else(|e| panic!("slow decode err at {pid}: {e}"));

        let mut slow_pre = Vec::new();
        let mut slow_call: Option<(&Row, &[Node])> = None;
        let mut slow_post = Vec::new();
        let mut max_var: Option<u32> = None;
        let mut touch_row = |r: &Row| {
            for &v in r
                .sources
                .iter()
                .chain(r.guards.iter())
                .chain(r.targets.iter())
            {
                max_var = Some(max_var.map_or(v, |m| m.max(v)));
            }
        };

        for node in &slow {
            match node {
                Node::Ordinary(r) => {
                    touch_row(r);
                    if slow_call.is_none() {
                        slow_pre.push(r);
                    } else {
                        slow_post.push(r);
                    }
                }
                Node::Call { header, body } => {
                    assert!(slow_call.is_none(), "PID {pid} multiple calls");
                    touch_row(header);
                    for bn in body {
                        if let Node::Ordinary(br) = bn {
                            touch_row(br);
                        } else {
                            panic!("PID {pid} nested call");
                        }
                    }
                    slow_call = Some((header, body.as_slice()));
                }
            }
        }

        let expected_width = max_var.map_or(0, |m| m + 1);
        assert_eq!(fast.width, expected_width, "PID {pid} width");
        assert_eq!(fast.pre_rows().len(), slow_pre.len(), "PID {pid} pre_len");
        for (fr, sr) in fast.pre_rows().iter().zip(slow_pre.iter()) {
            assert_row_eq(fr, sr, pid);
        }
        match (fast.call, slow_call) {
            (None, None) => {
                assert_eq!(fast.body_len, 0);
                assert_eq!(fast.post_len, 0);
            }
            (Some(fc), Some((sh, sb))) => {
                assert_eq!(sh.sources.as_slice(), &[fc.timer], "PID {pid} call timer");
                assert_eq!(sh.guards.first().copied(), fc.guard, "PID {pid} call guard");
                assert_eq!(
                    sh.targets.first().copied(),
                    fc.counter,
                    "PID {pid} call counter"
                );
                assert_eq!(fast.body_rows().len(), sb.len(), "PID {pid} body_len");
                for (fr, bn) in fast.body_rows().iter().zip(sb.iter()) {
                    let Node::Ordinary(br) = bn else {
                        unreachable!();
                    };
                    assert_row_eq(fr, br, pid);
                }
                assert_eq!(
                    fast.post_rows().len(),
                    slow_post.len(),
                    "PID {pid} post_len"
                );
                for (fr, sr) in fast.post_rows().iter().zip(slow_post.iter()) {
                    assert_row_eq(fr, sr, pid);
                }
            }
            (a, b) => panic!("PID {pid} call presence mismatch: fast={a:?}, slow={b:?}"),
        }
    }

    #[test]
    fn differential_parity_1_to_50000_and_boundaries() {
        assert!(decode_l1h1_d0_u64(0).is_none());
        let mut saw_pre_call_post = false;
        let mut saw_cursor_zero_at_call_first = false;

        for pid in 1u64..=50_000 {
            assert_parity(pid);
            let d = decode_l1h1_d0_u64(pid).unwrap();
            if d.pre_len > 0 && d.call.is_some() && d.post_len > 0 {
                saw_pre_call_post = true;
            }
            if d.call.is_some() && d.body_len == 1 && d.post_len == 0 && pid <= 14 {
                saw_cursor_zero_at_call_first = true;
            }
        }
        assert!(
            saw_pre_call_post,
            "expected pre+call+post programs in 1..=50_000"
        );
        assert!(
            saw_cursor_zero_at_call_first,
            "expected cursor==0 at CallFirst in 1..=14"
        );

        let mut boundaries: Vec<u64> = vec![
            10,
            11,
            12,
            13,
            14,
            128,
            154,
            401,
            2_468,
            6_718,
            806_998,
            1_046_536,
            1_099_147,
            1_130_737,
            377_922_256,
            4_213_046_536,
            u64::MAX - 13,
            u64::MAX - 1,
            u64::MAX,
        ];
        for base in [9u64, 10, 13] {
            let mut p = base;
            while let Some(next) = p.checked_mul(base) {
                for delta in [-1i64, 0, 1, 9, 10, 13] {
                    if let Ok(v) = u64::try_from((p as i128) + i128::from(delta)) {
                        if v >= 1 {
                            boundaries.push(v);
                        }
                    }
                }
                p = next;
            }
        }
        for pid in boundaries {
            assert_parity(pid);
        }
    }
}
