//! Ephemeral (non-persisted) per-`IrHash` hierarchy dispatch/aux metadata stored in `HierEntry`.

use super::evict::HierEntry;
use super::Pool;
use blind_ir::IrHash;

#[allow(dead_code)]
pub(crate) const DISPATCH_NO_PAYMENT: u32 = 1 << 0;
#[allow(dead_code)]
pub(crate) const DISPATCH_NO_L1H1_D0: u32 = 1 << 1;
#[allow(dead_code)]
pub(crate) const DISPATCH_NO_SUMMARY: u32 = 1 << 2;

/// Non-persisted auxiliary cache data attached lazily to `HierEntry`.
#[derive(Clone, Debug, Default)]
pub(crate) struct HierAux {
    pub(crate) dispatch_mask: u32,
}

impl HierAux {
    #[inline]
    #[must_use]
    pub(crate) const fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
    }
}

impl HierEntry {
    #[inline]
    #[must_use]
    #[allow(dead_code)]
    pub(crate) fn dispatch_mask(&self) -> u32 {
        self.aux.as_deref().map_or(0, |a| a.dispatch_mask)
    }

    #[inline]
    #[allow(dead_code)]
    pub(crate) fn aux_mut(&mut self) -> &mut HierAux {
        self.aux.get_or_insert_with(Default::default)
    }

    #[inline]
    #[must_use]
    pub(crate) fn has_persisted_data(&self) -> bool {
        self.stop.is_some() || self.payment.is_some() || !self.child_orbits.is_empty()
    }
}

impl Pool {
    #[inline]
    #[must_use]
    #[allow(dead_code)]
    pub(crate) fn hier_dispatch_mask(&self, h: IrHash) -> u32 {
        self.hier_cache
            .get(&h)
            .map_or(0, |e| e.value.dispatch_mask())
    }

    #[allow(dead_code)]
    pub(crate) fn set_hier_dispatch_flag(&mut self, h: IrHash, flag: u32) {
        self.touch_hier_entry(h, |he| {
            he.aux_mut().dispatch_mask |= flag;
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_ir::{region_from_flat_ops, CompactOp};

    #[test]
    fn hier_aux_is_ephemeral_and_accounted() {
        let ir = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1])], 2);
        let mut pool = Pool::default();
        pool.register_canonical_tree(&ir);
        assert_eq!(pool.hier_dispatch_mask(ir.ir_hash), 0);

        pool.set_hier_dispatch_flag(ir.ir_hash, DISPATCH_NO_L1H1_D0 | DISPATCH_NO_PAYMENT);
        assert_eq!(
            pool.hier_dispatch_mask(ir.ir_hash),
            DISPATCH_NO_L1H1_D0 | DISPATCH_NO_PAYMENT
        );
        assert!(pool.dirty_hier_entries().next().is_none());
        assert!(!pool.has_dirty());

        let base = HierEntry::default().approx_bytes();
        let mut he = HierEntry::default();
        he.aux_mut().dispatch_mask = DISPATCH_NO_SUMMARY;
        assert!(!he.has_persisted_data());
        assert_eq!(he.approx_bytes(), base + core::mem::size_of::<HierAux>());
    }
}
