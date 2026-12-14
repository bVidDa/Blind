//! Lossless typed bridge between `blind_core::l0::phase_atlas::PhaseAtlas` and `PhaseAtlasRecord`
//! for `DiskStore v5` slot `111` (`SLOT_PHASE_ATLAS`).

use blind_bigint::Nat;
use blind_core::l0::past_basin::{BackwardBasinCert, BackwardBasinConeSpec};
use blind_core::l0::phase_atlas::{PhaseAtlas, PhaseCertKind, PhaseKind, PhaseRegion};
use blind_ir::past::PastCone;
use blind_ir::IrHash;

use super::{ConeIneqRecord, ConeRecord, PhaseAtlasRecord, PhaseDensityRecord, PhaseRegionRecord};
use crate::{DiskStore, StoreError};

const AGG_TAG_BASIN_LAYERS: u8 = 0xFF;

#[inline]
const fn encode_phase_kind(phase: PhaseKind) -> (u8, u64) {
    match phase {
        PhaseKind::Halts { exact_bound: None } => (0, 0),
        PhaseKind::Halts {
            exact_bound: Some(b),
        } => (1, b),
        PhaseKind::Periodic { period } => (2, period),
        PhaseKind::Diverges { growth_degree } => (3, growth_degree as u64),
        PhaseKind::NeverHalt => (4, 0),
        PhaseKind::Open => (5, 0),
    }
}

fn decode_phase_kind(tag: u8, param: u64) -> Result<PhaseKind, String> {
    match tag {
        0 => Ok(PhaseKind::Halts { exact_bound: None }),
        1 => Ok(PhaseKind::Halts {
            exact_bound: Some(param),
        }),
        2 => Ok(PhaseKind::Periodic { period: param }),
        3 => Ok(PhaseKind::Diverges {
            growth_degree: u8::try_from(param)
                .map_err(|_| format!("invalid Diverges growth_degree {param}"))?,
        }),
        4 => Ok(PhaseKind::NeverHalt),
        5 => Ok(PhaseKind::Open),
        other => Err(format!("unknown PhaseKind tag {other}")),
    }
}

#[inline]
const fn encode_cert_kind(kind: PhaseCertKind) -> u8 {
    match kind {
        PhaseCertKind::LinearMatrix => 0,
        PhaseCertKind::CyclicCone => 1,
        PhaseCertKind::TransientSubCone => 2,
        PhaseCertKind::EuclideanReflect => 3,
        PhaseCertKind::BackwardBasin => 4,
        PhaseCertKind::Open => 5,
        PhaseCertKind::ArithModSubCone => 6,
    }
}

fn decode_cert_kind(tag: u8) -> Result<PhaseCertKind, String> {
    match tag {
        0 => Ok(PhaseCertKind::LinearMatrix),
        1 => Ok(PhaseCertKind::CyclicCone),
        2 => Ok(PhaseCertKind::TransientSubCone),
        3 => Ok(PhaseCertKind::EuclideanReflect),
        4 => Ok(PhaseCertKind::BackwardBasin),
        5 => Ok(PhaseCertKind::Open),
        6 => Ok(PhaseCertKind::ArithModSubCone),
        other => Err(format!("unknown PhaseCertKind tag {other}")),
    }
}

impl From<&PhaseAtlas> for PhaseAtlasRecord {
    fn from(atlas: &PhaseAtlas) -> Self {
        let regions = atlas
            .regions
            .iter()
            .map(|r| {
                let cr = ConeRecord::from(&r.cone);
                let (phase_tag, phase_param) = encode_phase_kind(r.phase);
                PhaseRegionRecord {
                    zero_mask: cr.zero_mask,
                    pos_mask: cr.pos_mask,
                    ineqs: cr.ineqs,
                    phase_tag,
                    phase_param,
                    cert_tag: encode_cert_kind(r.cert_kind),
                    density_num: r.density_num.clone(),
                    density_den: r.density_den.clone(),
                    arith_filter: r.arith_filter.clone(),
                }
            })
            .collect();
        let mut aggregate_densities = vec![
            PhaseDensityRecord {
                phase_tag: 0,
                num: atlas.halt_density.0.clone(),
                den: atlas.halt_density.1.clone(),
            },
            PhaseDensityRecord {
                phase_tag: 2,
                num: atlas.cycle_density.0.clone(),
                den: atlas.cycle_density.1.clone(),
            },
            PhaseDensityRecord {
                phase_tag: 3,
                num: atlas.div_density.0.clone(),
                den: atlas.div_density.1.clone(),
            },
            PhaseDensityRecord {
                phase_tag: 4,
                num: atlas.never_density.0.clone(),
                den: atlas.never_density.1.clone(),
            },
            PhaseDensityRecord {
                phase_tag: 5,
                num: atlas.open_density.0.clone(),
                den: atlas.open_density.1.clone(),
            },
        ];
        let backward_basin_cones = atlas.backward_basin.as_ref().map(|bb| {
            aggregate_densities.push(PhaseDensityRecord {
                phase_tag: AGG_TAG_BASIN_LAYERS,
                num: Nat::from_u64(bb.layers as u64),
                den: Nat::ONE,
            });
            bb.cones
                .iter()
                .map(|spec| ConeRecord {
                    width: bb.width as u32,
                    zero_mask: spec.zero_mask,
                    pos_mask: spec.pos_mask,
                    ineqs: spec
                        .ineqs
                        .iter()
                        .map(|(c, strict)| ConeIneqRecord {
                            coeffs: c.clone(),
                            strict: *strict,
                        })
                        .collect(),
                })
                .collect()
        });
        Self {
            width: atlas.width as u32,
            stop_var: atlas.stop_var as u32,
            regions,
            aggregate_densities,
            backward_basin_cones,
        }
    }
}

impl TryFrom<&PhaseAtlasRecord> for PhaseAtlas {
    type Error = String;

    fn try_from(rec: &PhaseAtlasRecord) -> Result<Self, Self::Error> {
        let width = rec.width as usize;
        let stop_var = rec.stop_var as usize;
        let mut regions = Vec::with_capacity(rec.regions.len());
        for r in &rec.regions {
            let cr = ConeRecord {
                width: rec.width,
                zero_mask: r.zero_mask,
                pos_mask: r.pos_mask,
                ineqs: r.ineqs.clone(),
            };
            regions.push(PhaseRegion {
                cone: PastCone::try_from(&cr)?,
                phase: decode_phase_kind(r.phase_tag, r.phase_param)?,
                density_num: r.density_num.clone(),
                density_den: r.density_den.clone(),
                cert_kind: decode_cert_kind(r.cert_tag)?,
                arith_filter: r.arith_filter.clone(),
            });
        }
        let z = || (Nat::ZERO, Nat::ONE);
        let (mut halt_d, mut cycle_d, mut div_d, mut never_d, mut open_d) =
            (z(), z(), z(), z(), z());
        let mut basin_layers = 0usize;
        for d in &rec.aggregate_densities {
            match d.phase_tag {
                0 | 1 => halt_d = (d.num.clone(), d.den.clone()),
                2 => cycle_d = (d.num.clone(), d.den.clone()),
                3 => div_d = (d.num.clone(), d.den.clone()),
                4 => never_d = (d.num.clone(), d.den.clone()),
                5 => open_d = (d.num.clone(), d.den.clone()),
                AGG_TAG_BASIN_LAYERS => basin_layers = d.num.to_u64().unwrap_or(0) as usize,
                _ => {}
            }
        }
        let backward_basin = rec
            .backward_basin_cones
            .as_ref()
            .map(|cones| BackwardBasinCert {
                stop_var,
                width,
                layers: basin_layers,
                cones: cones
                    .iter()
                    .map(|c| BackwardBasinConeSpec {
                        zero_mask: c.zero_mask,
                        pos_mask: c.pos_mask,
                        ineqs: c
                            .ineqs
                            .iter()
                            .map(|i| (i.coeffs.clone(), i.strict))
                            .collect(),
                    })
                    .collect(),
            });
        Ok(Self {
            width,
            stop_var,
            regions,
            backward_basin,
            halt_density: halt_d,
            cycle_density: cycle_d,
            div_density: div_d,
            never_density: never_d,
            open_density: open_d,
        })
    }
}

impl DiskStore {
    /// Persist a typed [`PhaseAtlas`] directly to slot `111` (`SLOT_PHASE_ATLAS`).
    pub fn save_phase_atlas_typed(
        &mut self,
        ir_hash: &IrHash,
        atlas: &PhaseAtlas,
    ) -> Result<usize, StoreError> {
        self.save_phase_atlas(ir_hash, &PhaseAtlasRecord::from(atlas))
    }

    /// Load a typed [`PhaseAtlas`] for `(ir_hash, stop_var)` directly from slot `111`.
    pub fn load_phase_atlas_typed(
        &self,
        ir_hash: &IrHash,
        stop_var: u32,
    ) -> Result<Option<PhaseAtlas>, StoreError> {
        self.load_phase_atlas(ir_hash, stop_var)?
            .map(|rec| PhaseAtlas::try_from(&rec).map_err(StoreError::Decode))
            .transpose()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_core::l0::phase_atlas::build_phase_atlas;
    use blind_core::pool::Limits;
    use blind_core::Pool;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn typed_phase_atlas_disk_roundtrip_is_lossless() {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("blind_w72_typed_pa_{stamp}.sqlite"));
        let mut pool = Pool::default();
        let mut store = DiskStore::open(&path).unwrap();
        assert_eq!(store.schema_version().unwrap(), crate::SCHEMA_VERSION);
        assert_eq!(crate::SCHEMA_VERSION, 5);

        for pid in [7u64, 1771, 4688, 6399, 7622, 9226] {
            let ir = pool
                .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
                .unwrap();
            let atlas = build_phase_atlas(ir.flat_ops().unwrap(), ir.width, 0).unwrap();
            let rec = PhaseAtlasRecord::from(&atlas);
            let blob = super::super::encode_phase_atlas(&rec);
            if matches!(pid, 4688 | 7622 | 9226) {
                assert_eq!(blob[0], 2, "PID {pid} must encode as CODEC_VERSION_V2");
            } else {
                assert_eq!(blob[0], 1, "PID {pid} without ArithFilter stays V1");
            }
            let written = store.save_phase_atlas_typed(&ir.ir_hash, &atlas).unwrap();
            assert!(written > 0);
            let loaded = store
                .load_phase_atlas_typed(&ir.ir_hash, 0)
                .unwrap()
                .unwrap();
            assert_eq!(loaded, atlas, "lossless roundtrip mismatch on PID {pid}");
        }

        use blind_core::l0::phase_atlas_arith::ArithFilter;
        use smallvec::smallvec;
        let synth_filter = ArithFilter::And(vec![
            ArithFilter::LinearCongruence {
                coeffs: smallvec![1, -2, 3],
                modulus: 6,
                remainder: 5,
                negated: false,
            },
            ArithFilter::LinearDivisibility {
                dividend: smallvec![-1, 1, 0],
                divisor: smallvec![2, 0, 2],
                negated: true,
            },
            ArithFilter::ModBound {
                dividend: smallvec![0, -1, 1, -1],
                divisor: smallvec![0, 1, 0, 1],
                bound: smallvec![-1, 1, 1, 0],
                strict_lo: true,
                negated: false,
            },
        ]);
        let mk_rec = |w, tag, af| PhaseAtlasRecord {
            width: w,
            stop_var: 0,
            regions: vec![PhaseRegionRecord {
                zero_mask: 0,
                pos_mask: (1u16 << w) - 1,
                ineqs: vec![],
                phase_tag: 0,
                phase_param: 0,
                cert_tag: tag,
                density_num: Nat::ONE,
                density_den: Nat::ONE,
                arith_filter: af,
            }],
            aggregate_densities: vec![],
            backward_basin_cones: None,
        };
        let rec_v2 = mk_rec(4, 6, Some(synth_filter));
        let blob_v2 = super::super::encode_phase_atlas(&rec_v2);
        assert_eq!(blob_v2[0], 2);
        assert_eq!(super::super::decode_phase_atlas(&blob_v2).unwrap(), rec_v2);

        let rec_v1 = mk_rec(3, 0, None);
        let blob_v1 = super::super::encode_phase_atlas(&rec_v1);
        assert_eq!(blob_v1[0], 1);
        let dec_v1 = super::super::decode_phase_atlas(&blob_v1).unwrap();
        assert_eq!(dec_v1, rec_v1);
        assert!(dec_v1.regions[0].arith_filter.is_none());

        drop(store);
        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
        }
    }
}
