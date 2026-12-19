//! Ephemeral (non-persisted) per-`IrHash` hierarchy dispatch/aux metadata stored inline in
//! `IrEntry::dispatch_mask` (zero extra RAM for top-level IRs) or lazily in `HierEntry::aux`.

use std::sync::Arc;

use super::evict::HierEntry;
use super::Pool;
use crate::hierarchy::l1h1_d0::L1H1D0Plan;
use crate::hierarchy::region_summary::RegionSummary;
use blind_ir::{IrHash, RegionIr};

pub(crate) const DISPATCH_NO_PAYMENT: u32 = 1 << 0;
pub(crate) const DISPATCH_NO_L1H1_D0: u32 = 1 << 1;
#[allow(dead_code)]
pub(crate) const DISPATCH_NO_SUMMARY: u32 = 1 << 2;
pub(crate) const DISPATCH_NO_DAG_SPLIT: u32 = 1 << 3;
pub(crate) const DISPATCH_NO_FEEDBACK_SPLIT: u32 = 1 << 4;
pub(crate) const DISPATCH_NO_EARLY_SPLIT: u32 = 1 << 5;
pub(crate) const DISPATCH_NO_AUTO_CALLS: u32 = 1 << 6;
pub(crate) const DISPATCH_NO_PARTIAL_AUTO: u32 = 1 << 7;
pub(crate) const DISPATCH_NO_COUPLED_SIBLINGS: u32 = 1 << 8;
pub(crate) const DISPATCH_NO_L1_RESOURCE: u32 = 1 << 9;
pub(crate) const DISPATCH_NO_PATH_EXPR: u32 = 1 << 10;
pub(crate) const DISPATCH_NO_FINITE_PREFIX_FAST: u32 = 1 << 11;

/// Non-persisted auxiliary cache data attached lazily to `HierEntry`.
#[derive(Clone, Debug, Default)]
pub(crate) struct HierAux {
    pub(crate) dispatch_mask: u32,
    pub(crate) l1h1_d0: Option<Arc<L1H1D0Plan>>,
    pub(crate) region_summary: Option<Arc<RegionSummary>>,
}

impl HierAux {
    #[inline]
    #[must_use]
    pub(crate) fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + self.l1h1_d0.as_ref().map_or(0, |p| p.approx_bytes())
            + self
                .region_summary
                .as_ref()
                .map_or(0, |s| s.approx_bytes_cached)
    }
}

impl HierEntry {
    #[inline]
    #[must_use]
    pub(crate) fn dispatch_mask(&self) -> u32 {
        self.aux.as_deref().map_or(0, |a| a.dispatch_mask)
    }

    #[inline]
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
    pub(crate) fn hier_dispatch_mask(&self, h: IrHash) -> u32 {
        if let Some(e) = self.ir_cache.get(&h) {
            return e.value.dispatch_mask;
        }
        self.hier_cache
            .get(&h)
            .map_or(0, |e| e.value.dispatch_mask())
    }

    pub(crate) fn set_hier_dispatch_flag(&mut self, h: IrHash, flag: u32) {
        if let Some(e) = self.ir_cache.get_mut(&h) {
            e.value.dispatch_mask |= flag;
            return;
        }
        self.touch_hier_entry_aux(h, |he| {
            he.aux_mut().dispatch_mask |= flag;
        });
    }

    /// Look up or lazily compile the cached [`L1H1D0Plan`] for `region`, using
    /// `DISPATCH_NO_L1H1_D0` as an ephemeral negative cache.
    pub(crate) fn get_or_compile_l1h1_d0(&mut self, region: &RegionIr) -> Option<Arc<L1H1D0Plan>> {
        if region.depth != 1 || region.has_deltas || region.width == 0 || region.width > 64 {
            return None;
        }
        let h = region.ir_hash;
        if (self.hier_dispatch_mask(h) & DISPATCH_NO_L1H1_D0) != 0 {
            return None;
        }
        if let Some(entry) = self.hier_cache.get(&h) {
            if let Some(plan) = entry.value.aux.as_deref().and_then(|a| a.l1h1_d0.as_ref()) {
                return Some(Arc::clone(plan));
            }
        }
        if let Some(plan) = L1H1D0Plan::compile(region) {
            let arc = Arc::new(plan);
            self.touch_hier_entry_aux(h, |he| {
                he.aux_mut().l1h1_d0 = Some(Arc::clone(&arc));
            });
            Some(arc)
        } else {
            self.set_hier_dispatch_flag(h, DISPATCH_NO_L1H1_D0);
            None
        }
    }

    #[inline]
    #[must_use]
    pub(crate) fn cached_region_summary(&self, h: IrHash) -> Option<Arc<RegionSummary>> {
        self.hier_cache
            .get(&h)
            .and_then(|e| e.value.aux.as_deref()?.region_summary.clone())
    }

    pub(crate) fn store_region_summary(&mut self, h: IrHash, summary: Arc<RegionSummary>) {
        self.touch_hier_entry_aux(h, |he| {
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
