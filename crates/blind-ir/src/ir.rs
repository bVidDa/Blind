use serde::Serialize;
use std::sync::Arc;

use crate::hash::IrHash;

/// Cache-friendly compact ordinary instruction (32 bytes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct CompactOp {
    pub sources: [u32; 2],
    pub guards: [u32; 2],
    pub targets: [u32; 2],
    pub nsrc: u8,
    pub nguard: u8,
    pub ntarget: u8,
}

impl CompactOp {
    #[inline]
    #[must_use]
    pub fn from_slices(sources: &[u32], guards: &[u32], targets: &[u32]) -> Self {
        let mut s = [0u32; 2];
        let mut g = [0u32; 2];
        let mut t = [0u32; 2];
        for (i, &v) in sources.iter().enumerate() {
            s[i] = v;
        }
        for (i, &v) in guards.iter().enumerate() {
            g[i] = v;
        }
        for (i, &v) in targets.iter().enumerate() {
            t[i] = v;
        }
        Self {
            sources: s,
            guards: g,
            targets: t,
            nsrc: sources.len() as u8,
            nguard: guards.len() as u8,
            ntarget: targets.len() as u8,
        }
    }

    #[inline]
    #[must_use]
    pub fn src_slice(&self) -> &[u32] {
        &self.sources[..self.nsrc as usize]
    }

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

    #[inline]
    #[must_use]
    pub const fn is_delta(&self) -> bool {
        self.nsrc == 2
    }

    #[must_use]
    pub fn remap(&self, map: &[u32]) -> Self {
        let mut s = [0u32; 2];
        let mut g = [0u32; 2];
        let mut t = [0u32; 2];
        for i in 0..self.nsrc as usize {
            s[i] = map[self.sources[i] as usize];
        }
        for i in 0..self.nguard as usize {
            g[i] = map[self.guards[i] as usize];
        }
        for i in 0..self.ntarget as usize {
            t[i] = map[self.targets[i] as usize];
        }
        if self.nsrc == 2 && s[0] > s[1] {
            s.swap(0, 1);
        }
        if self.nguard == 2 && g[0] > g[1] {
            g.swap(0, 1);
        }
        if self.ntarget == 2 && t[0] > t[1] {
            t.swap(0, 1);
        }
        Self {
            sources: s,
            guards: g,
            targets: t,
            nsrc: self.nsrc,
            nguard: self.nguard,
            ntarget: self.ntarget,
        }
    }
}

/// Variable access summary of a region or call body. Canonical regions of up
/// to 64 coordinates store only masks, wider regions store only lists.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortSignature {
    /// Inline bitmasks valid whenever `width <= 64` (zero when `width > 64`).
    pub reads_mask: u64,
    pub consumes_mask: u64,
    pub writes_mask: u64,
    pub write_only_mask: u64,
    lists: Option<Box<PortLists>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PortLists {
    ids: Box<[u32]>,
    // Reads, consumes, writes, write-only in the order used by the disk codec.
    ends: [usize; 3],
}

/// Remaining coordinates of a port set. Iteration is ascending for canonical IR.
#[derive(Debug, Clone)]
pub enum PortIds<'a> {
    Mask(u64),
    List(&'a [u32]),
}

impl PortIds<'_> {
    #[inline]
    #[must_use]
    pub fn contains(&self, v: &u32) -> bool {
        match self {
            Self::Mask(bits) => *v < 64 && bits & (1u64 << v) != 0,
            Self::List(ids) => ids.contains(v),
        }
    }
}

impl Iterator for PortIds<'_> {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        match self {
            Self::Mask(0) => None,
            Self::Mask(bits) => {
                let v = bits.trailing_zeros();
                *bits &= *bits - 1;
                Some(v)
            }
            Self::List(ids) => {
                let (&v, rest) = ids.split_first()?;
                *ids = rest;
                Some(v)
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = match self {
            Self::Mask(bits) => bits.count_ones() as usize,
            Self::List(ids) => ids.len(),
        };
        (n, Some(n))
    }
}

impl ExactSizeIterator for PortIds<'_> {}

impl PortSignature {
    /// Variables read by sources, guards or call timers.
    #[inline]
    pub fn reads(&self) -> PortIds<'_> {
        match &self.lists {
            None => PortIds::Mask(self.reads_mask),
            Some(l) => PortIds::List(&l.ids[..l.ends[0]]),
        }
    }

    /// Variables subtracted from by ordinary sources or call timers.
    #[inline]
    pub fn consumes(&self) -> PortIds<'_> {
        match &self.lists {
            None => PortIds::Mask(self.consumes_mask),
            Some(l) => PortIds::List(&l.ids[l.ends[0]..l.ends[1]]),
        }
    }

    /// Variables mutated by sources, targets, call timers or counters.
    #[inline]
    pub fn writes(&self) -> PortIds<'_> {
        match &self.lists {
            None => PortIds::Mask(self.writes_mask),
            Some(l) => PortIds::List(&l.ids[l.ends[1]..l.ends[2]]),
        }
    }

    /// Targets or counters never read or consumed.
    #[inline]
    pub fn write_only(&self) -> PortIds<'_> {
        match &self.lists {
            None => PortIds::Mask(self.write_only_mask),
            Some(l) => PortIds::List(&l.ids[l.ends[2]..]),
        }
    }

    #[must_use]
    pub const fn from_masks(
        reads_mask: u64,
        consumes_mask: u64,
        writes_mask: u64,
        write_only_mask: u64,
    ) -> Self {
        Self {
            reads_mask,
            consumes_mask,
            writes_mask,
            write_only_mask,
            lists: None,
        }
    }

    /// Preserve the order and multiplicity of noncanonical lists supplied by
    /// callers or legacy data, even when their coordinates fit inline.
    #[must_use]
    pub fn from_vecs(
        width: usize,
        mut reads: Vec<u32>,
        consumes: Vec<u32>,
        writes: Vec<u32>,
        write_only: Vec<u32>,
    ) -> Self {
        let mut masks = [0; 4];
        if width <= 64 {
            let mut canonical = true;
            for (mask, ids) in masks
                .iter_mut()
                .zip([&reads, &consumes, &writes, &write_only])
            {
                for &v in ids {
                    if v >= 64 {
                        canonical = false;
                        continue;
                    }
                    let bit = 1u64 << v;
                    canonical &= *mask < bit;
                    *mask |= bit;
                }
            }
            if canonical {
                let [r, c, w, o] = masks;
                return Self::from_masks(r, c, w, o);
            }
        }
        let r = reads.len();
        let c = r + consumes.len();
        let w = c + writes.len();
        reads.reserve_exact(w + write_only.len() - r);
        reads.extend(consumes);
        reads.extend(writes);
        reads.extend(write_only);
        Self::packed(masks, reads, [r, c, w])
    }

    pub(crate) fn packed([r, c, w, o]: [u64; 4], ids: Vec<u32>, ends: [usize; 3]) -> Self {
        let mut ports = Self::from_masks(r, c, w, o);
        ports.lists = Some(Box::new(PortLists {
            ids: ids.into_boxed_slice(),
            ends,
        }));
        ports
    }

    fn heap_bytes(&self) -> usize {
        self.lists
            .as_ref()
            .map_or(0, |l| size_of::<PortLists>() + size_of_val(&*l.ids))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegionItem {
    FlatBlock(Vec<CompactOp>),
    CallNode {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
        child: Arc<RegionIr>,
        /// Maps child coordinate `0..child.width` -> parent coordinate.
        local_to_parent: Vec<u32>,
    },
}

/// Canonical, normalized intermediate representation of a root or CALL body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionIr {
    pub ir_hash: IrHash,
    pub width: usize,
    pub depth: usize,
    pub has_deltas: bool,
    pub has_guards: bool,
    pub has_calls: bool,
    pub items: Vec<RegionItem>,
    pub ports: PortSignature,
}

impl RegionIr {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let mut total = core::mem::size_of::<Self>()
            + self.items.capacity() * core::mem::size_of::<RegionItem>()
            + self.ports.heap_bytes();
        for item in &self.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    total += ops.capacity() * core::mem::size_of::<CompactOp>();
                }
                RegionItem::CallNode {
                    child,
                    local_to_parent,
                    ..
                } => {
                    total += local_to_parent.capacity() * 4 + child.approx_bytes();
                }
            }
        }
        total
    }

    #[must_use]
    pub fn flat_ops(&self) -> Option<&[CompactOp]> {
        if self.has_calls {
            return None;
        }
        match self.items.as_slice() {
            [RegionItem::FlatBlock(ops)] => Some(ops.as_slice()),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::region_from_flat_ops;

    #[test]
    fn port_storage_and_membership_across_word_boundaries() {
        #[cfg(target_pointer_width = "64")]
        {
            assert!(size_of::<PortSignature>() <= 40);
            assert!(size_of::<RegionIr>() <= 104);
        }
        for width in [63, 64, 65, 66, 127, 128, 129, 1_000_001] {
            let last = (width - 1) as u32;
            let ops = vec![CompactOp::from_slices(&[0, last], &[1], &[2, 3])];
            let ir = region_from_flat_ops(ops, width);
            let p = &ir.ports;
            assert_eq!(p.reads().len(), 3);
            assert!(p.reads().eq([0, 1, last]));
            assert!(p.writes().eq([0, 2, 3, last]));
            assert!(p.consumes().eq([0, last]));
            assert!(p.write_only().eq([2, 3]));
            let mut ids = p.consumes();
            assert!(ids.contains(&last));
            assert!(!ids.contains(&u32::MAX));
            assert_eq!(ids.next(), Some(0));
            assert!(!ids.contains(&0));
            assert_eq!(ids.len(), 1);
            let extra = if width <= 64 {
                0
            } else {
                size_of::<PortLists>() + 11 * size_of::<u32>()
            };
            assert_eq!(p.heap_bytes(), extra);
            assert_eq!(
                ir.approx_bytes(),
                size_of::<RegionIr>() + size_of::<RegionItem>() + size_of::<CompactOp>() + extra
            );
            assert_eq!(
                *p,
                PortSignature::from_vecs(
                    width,
                    vec![0, 1, last],
                    vec![0, last],
                    vec![0, 2, 3, last],
                    vec![2, 3]
                )
            );
        }
    }

    #[test]
    fn ports_remap_wide_child_and_merge_sibling_access() {
        let child = region_from_flat_ops(vec![CompactOp::from_slices(&[64], &[0], &[63])], 65);
        let items = [
            RegionItem::CallNode {
                timer: 0,
                guard: Some(1),
                counter: Some(2),
                child,
                local_to_parent: (64..=128).rev().collect(),
            },
            RegionItem::FlatBlock(vec![CompactOp::from_slices(&[65], &[], &[129])]),
        ];
        let p = PortSignature::from_items(130, &items);
        assert!(p.reads().eq([0, 1, 64, 65, 128]));
        assert!(p.consumes().eq([0, 64, 65]));
        assert!(p.writes().eq([0, 2, 64, 65, 129]));
        assert!(p.write_only().eq([2, 129]));
    }
}
