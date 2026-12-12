//! Exact integer cell transition classification and fast deterministic hashing.

use blind_bigint::Nat;
use core::hash::{BuildHasherDefault, Hasher};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// Cell code for `TableMode::OneStep` and `TableMode::Horizon`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum CellCode {
    Identity = 0,
    Grow = 1,
    Shrink = 2,
    BalancedShift = 3,
    HaltOrZero = 4,
}

impl CellCode {
    #[inline]
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }
}

/// Fast non-cryptographic Fx-style hasher (zero external dependencies).
#[derive(Default)]
pub struct FastHasher {
    hash: u64,
}

impl FastHasher {
    const K: u64 = 0x517c_c1b7_2722_0a95;

    #[inline]
    fn add_word(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(Self::K);
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let chunk = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
            self.add_word(chunk);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let chunk = u32::from_ne_bytes(bytes[..4].try_into().unwrap()) as u64;
            self.add_word(chunk);
            bytes = &bytes[4..];
        }
        for &b in bytes {
            self.add_word(b as u64);
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_word(i as u64);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_word(i as u64);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_word(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_word(i as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub type FastHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;
pub type FastHashSet<K> = HashSet<K, BuildHasherDefault<FastHasher>>;

#[inline]
#[must_use]
pub const fn mag_u128(v: u128) -> u8 {
    if v == 0 {
        0
    } else {
        (128 - v.leading_zeros()) as u8
    }
}

#[inline]
#[must_use]
pub fn mag_nat(v: &Nat) -> u8 {
    v.bit_len().min(255) as u8
}

/// Exact classification of `x -> y` on `u64` slices.
#[inline]
#[must_use]
pub fn classify_transition_u64(x: &[u64], y: &[u64]) -> (u8, u8) {
    debug_assert_eq!(x.len(), y.len());
    let mut is_id = true;
    let mut all_zero_out = true;
    let mut pos_sum: u128 = 0;
    let mut neg_sum: u128 = 0;
    let mut sum_in: u128 = 0;
    for (&xi, &yi) in x.iter().zip(y.iter()) {
        sum_in += xi as u128;
        if yi != 0 {
            all_zero_out = false;
        }
        if xi != yi {
            is_id = false;
            if yi > xi {
                pos_sum += (yi - xi) as u128;
            } else {
                neg_sum += (xi - yi) as u128;
            }
        }
    }
    if is_id {
        return (CellCode::Identity.as_u8(), 0);
    }
    if all_zero_out {
        return (CellCode::HaltOrZero.as_u8(), mag_u128(sum_in));
    }
    if pos_sum > neg_sum {
        (CellCode::Grow.as_u8(), mag_u128(pos_sum - neg_sum))
    } else if neg_sum > pos_sum {
        (CellCode::Shrink.as_u8(), mag_u128(neg_sum - pos_sum))
    } else {
        (CellCode::BalancedShift.as_u8(), mag_u128(pos_sum))
    }
}

/// Exact classification of `x -> y` on `u128` slices (falls back to `Nat` only if sum overflows `u128`).
#[inline]
#[must_use]
pub fn classify_transition_u128(x: &[u128], y: &[u128]) -> (u8, u8) {
    debug_assert_eq!(x.len(), y.len());
    let mut is_id = true;
    let mut all_zero_out = true;
    let mut pos_sum: u128 = 0;
    let mut neg_sum: u128 = 0;
    let mut sum_in: u128 = 0;
    let mut overflow = false;
    for (&xi, &yi) in x.iter().zip(y.iter()) {
        if let Some(s) = sum_in.checked_add(xi) {
            sum_in = s;
        } else {
            overflow = true;
        }
        if yi != 0 {
            all_zero_out = false;
        }
        if xi != yi {
            is_id = false;
            if yi > xi {
                if let Some(s) = pos_sum.checked_add(yi - xi) {
                    pos_sum = s;
                } else {
                    overflow = true;
                }
            } else if let Some(s) = neg_sum.checked_add(xi - yi) {
                neg_sum = s;
            } else {
                overflow = true;
            }
        }
    }
    if overflow {
        let xn: Vec<Nat> = x.iter().copied().map(Nat::from_u128).collect();
        let yn: Vec<Nat> = y.iter().copied().map(Nat::from_u128).collect();
        return classify_transition_nat(&xn, &yn);
    }
    if is_id {
        return (CellCode::Identity.as_u8(), 0);
    }
    if all_zero_out {
        return (CellCode::HaltOrZero.as_u8(), mag_u128(sum_in));
    }
    if pos_sum > neg_sum {
        (CellCode::Grow.as_u8(), mag_u128(pos_sum - neg_sum))
    } else if neg_sum > pos_sum {
        (CellCode::Shrink.as_u8(), mag_u128(neg_sum - pos_sum))
    } else {
        (CellCode::BalancedShift.as_u8(), mag_u128(pos_sum))
    }
}

/// Exact classification of `x -> y` on arbitrary-precision `Nat` slices.
#[must_use]
pub fn classify_transition_nat(x: &[Nat], y: &[Nat]) -> (u8, u8) {
    debug_assert_eq!(x.len(), y.len());
    let mut is_id = true;
    let mut all_zero_out = true;
    let mut pos_sum = Nat::ZERO;
    let mut neg_sum = Nat::ZERO;
    let mut sum_in = Nat::ZERO;
    for (xi, yi) in x.iter().zip(y.iter()) {
        sum_in.add_assign_owned(xi);
        if !yi.is_zero() {
            all_zero_out = false;
        }
        if xi != yi {
            is_id = false;
            if yi > xi {
                pos_sum.add_assign_val(yi.sub_checked(xi).unwrap());
            } else {
                neg_sum.add_assign_val(xi.sub_checked(yi).unwrap());
            }
        }
    }
    if is_id {
        return (CellCode::Identity.as_u8(), 0);
    }
    if all_zero_out {
        return (CellCode::HaltOrZero.as_u8(), mag_nat(&sum_in));
    }
    match pos_sum.cmp(&neg_sum) {
        core::cmp::Ordering::Greater => {
            let diff = pos_sum.sub_checked(&neg_sum).unwrap();
            (CellCode::Grow.as_u8(), mag_nat(&diff))
        }
        core::cmp::Ordering::Less => {
            let diff = neg_sum.sub_checked(&pos_sum).unwrap();
            (CellCode::Shrink.as_u8(), mag_nat(&diff))
        }
        core::cmp::Ordering::Equal => (CellCode::BalancedShift.as_u8(), mag_nat(&pos_sum)),
    }
}
