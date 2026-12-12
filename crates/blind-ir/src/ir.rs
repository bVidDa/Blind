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

/// Variable access summary of a region or call body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortSignature {
    /// Any variable whose value is read (sources, guards, call timers/guards).
    pub reads: Vec<u32>,
    /// Variables subtracted from (ordinary sources or call timers).
    pub consumes: Vec<u32>,
    /// Variables mutated (sources, targets, call timers/counters).
    pub writes: Vec<u32>,
    /// Variables that are written (targets/counters) and NEVER read or consumed.
    pub write_only: Vec<u32>,
    /// Inline bitmasks valid whenever `width <= 64` (zero when `width > 64`).
    pub reads_mask: u64,
    pub consumes_mask: u64,
    pub writes_mask: u64,
    pub write_only_mask: u64,
}

impl PortSignature {
    #[must_use]
    pub fn from_vecs(
        width: usize,
        reads: Vec<u32>,
        consumes: Vec<u32>,
        writes: Vec<u32>,
        write_only: Vec<u32>,
    ) -> Self {
        let to_mask = |v: &[u32]| -> u64 {
            if width <= 64 {
                v.iter().fold(0u64, |m, &x| m | (1u64 << x))
            } else {
                0
            }
        };
        let (reads_mask, consumes_mask, writes_mask, write_only_mask) = (
            to_mask(&reads),
            to_mask(&consumes),
            to_mask(&writes),
            to_mask(&write_only),
        );
        Self {
            reads,
            consumes,
            writes,
            write_only,
            reads_mask,
            consumes_mask,
            writes_mask,
            write_only_mask,
        }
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
            + (self.ports.reads.capacity()
                + self.ports.consumes.capacity()
                + self.ports.writes.capacity()
                + self.ports.write_only.capacity())
                * 4;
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
