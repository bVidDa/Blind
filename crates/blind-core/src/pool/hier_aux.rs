//! Ephemeral (non-persisted) per-`IrHash` hierarchy dispatch/aux metadata stored in `HierEntry`.

use std::sync::Arc;

use super::evict::HierEntry;
use super::Pool;
use crate::hierarchy::region_summary::RegionSummary;
use blind_ir::{IrHash, RegionIr};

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
    pub(crate) region_summary: Option<Arc<RegionSummary>>,
}

impl HierAux {
    #[inline]
    #[must_use]
    pub(crate) fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + self
                .region_summary
                .as_ref()
                .map_or(0, |s| s.approx_bytes_cached)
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

    #[inline]
    #[must_use]
    pub(crate) fn cached_region_summary(&self, h: IrHash) -> Option<Arc<RegionSummary>> {
        self.hier_cache
            .get(&h)
            .and_then(|e| e.value.aux.as_deref()?.region_summary.clone())
    }

    pub(crate) fn store_region_summary(&mut self, h: IrHash, summary: Arc<RegionSummary>) {
        self.touch_hier_entry(h, |he| {
            he.aux_mut().region_summary = Some(summary);
        });
    }

    #[allow(dead_code)]
    pub(crate) fn get_or_build_region_summary(&mut self, region: &RegionIr) -> Arc<RegionSummary> {
        crate::hierarchy::region_summary::get_or_build_region_summary(self, region)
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

        let sum = pool.get_or_build_region_summary(&ir);
        assert!(pool.dirty_hier_entries().next().is_none());
        assert!(!pool.has_dirty());
        he.aux_mut().region_summary = Some(Arc::clone(&sum));
        assert!(!he.has_persisted_data());
        assert_eq!(
            he.approx_bytes(),
            base + core::mem::size_of::<HierAux>() + sum.approx_bytes_cached
        );
    }
}
