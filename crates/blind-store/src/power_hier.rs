use blind_bigint::{Nat, SignedInt};
use blind_core::d0::{
    CayleyHamiltonPlan, MatrixHash, MatrixPowerPlan, NatMatrix, PreparedMatrix, TransientPeelPlan,
    UnipotentPlan,
};
use blind_core::hierarchy::stop::DateSlice;
use blind_core::pool::{CachedChildOrbit, ChildOrbit, HierEntry, PaymentCacheEntry, PaymentShape};
use blind_ir::IrHash;
use rusqlite::{params, Transaction};
use std::sync::Arc;

use crate::codec_bin::{
    decode_matrix, decode_region, encode_matrix, encode_region, read_u32_vec, write_u32_vec,
    BinReader, BinWriter,
};
use crate::entries::{DeltaSaveStats, EntryTracker};
use crate::select::{
    decode_calendar_val, decode_payment_shape, encode_calendar_val, encode_payment_shape,
};
use crate::StoreError;

pub const SLOT_POWER_PRODUCT: i64 = 1;
pub const SLOT_POWER_DOUBLING: i64 = 2;
pub const SLOT_POWER_PLAN: i64 = 3;
pub const SLOT_POWER_BASIS: i64 = 4;
pub const SLOT_HIER_DAG: i64 = 100;
pub const SLOT_HIER_STOP: i64 = 101;
pub const SLOT_HIER_PAYMENT: i64 = 102;
pub const SLOT_HIER_ORBIT: i64 = 103;

const KEY_PLAN: &[u8] = b"plan";
const KEY_DAG: &[u8] = b"dag";
const KEY_SHAPE: &[u8] = b"shape";

pub(crate) fn read_usize(r: &mut BinReader<'_>) -> Result<usize, String> {
    usize::try_from(r.read_uleb()?).map_err(|_| "usize overflow".to_string())
}

pub(crate) fn write_mat_blob(w: &mut BinWriter, m: &NatMatrix) {
    let (codec, data) = encode_matrix(m);
    w.write_uleb(m.rows as u64);
    w.write_uleb(m.cols as u64);
    w.write_u8(codec);
    w.write_bytes(&data);
}

pub(crate) fn read_mat_blob(r: &mut BinReader<'_>) -> Result<NatMatrix, String> {
    let (rows, cols, codec) = (read_usize(r)?, read_usize(r)?, r.read_u8()?);
    decode_matrix(rows, cols, codec, r.read_bytes()?)
}

fn write_opt_mat(w: &mut BinWriter, m: &Option<NatMatrix>) {
    match m {
        None => w.write_u8(0),
        Some(mat) => {
            w.write_u8(1);
            write_mat_blob(w, mat);
        }
    }
}

fn read_opt_mat(r: &mut BinReader<'_>) -> Result<Option<NatMatrix>, String> {
    match r.read_u8()? {
        0 => Ok(None),
        1 => Ok(Some(read_mat_blob(r)?)),
        t => Err(format!("unknown opt_mat tag {t}")),
    }
}

pub(crate) fn write_usize_vec(w: &mut BinWriter, slice: &[usize]) {
    w.write_uleb(slice.len() as u64);
    slice.iter().for_each(|&v| w.write_uleb(v as u64));
}

pub(crate) fn read_usize_vec(r: &mut BinReader<'_>) -> Result<Vec<usize>, String> {
    (0..read_usize(r)?).map(|_| read_usize(r)).collect()
}

pub(crate) fn write_u64_vec(w: &mut BinWriter, slice: &[u64]) {
    w.write_uleb(slice.len() as u64);
    slice.iter().for_each(|&v| w.write_uleb(v));
}

pub(crate) fn read_u64_vec(r: &mut BinReader<'_>) -> Result<Vec<u64>, String> {
    (0..read_usize(r)?).map(|_| r.read_uleb()).collect()
}

fn write_signed_vec(w: &mut BinWriter, slice: &[SignedInt]) {
    w.write_uleb(slice.len() as u64);
    for s in slice {
        if s.is_zero() {
            w.write_u8(0);
        } else if s.is_negative() {
            w.write_u8(2);
            w.write_nat(&s.neg_ref().to_nat().unwrap());
        } else {
            w.write_u8(1);
            w.write_nat(&s.to_nat().unwrap());
        }
    }
}

pub(crate) fn read_signed_vec(r: &mut BinReader<'_>) -> Result<Vec<SignedInt>, String> {
    let n = read_usize(r)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let tag = r.read_u8()?;
        let s = match tag {
            0 => SignedInt::ZERO,
            1 | 2 => {
                let mag = r.read_nat()?;
                if mag.is_zero() {
                    return Err("non-canonical SignedInt zero".into());
                }
                let val = SignedInt::from_nat(&mag);
                if tag == 2 {
                    val.neg_ref()
                } else {
                    val
                }
            }
            t => return Err(format!("unknown SignedInt tag {t}")),
        };
        out.push(s);
    }
    Ok(out)
}

fn encode_u_key(k: usize) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_uleb(k as u64);
    w.buf
}

pub(crate) fn decode_u_key(data: &[u8]) -> Result<usize, String> {
    let mut r = BinReader::new(data);
    let k = read_usize(&mut r)?;
    r.finish_eof()?;
    Ok(k)
}

pub(crate) fn decode_nat_key(data: &[u8]) -> Result<Nat, String> {
    if data.last() == Some(&0) {
        return Err("non-canonical Nat key".into());
    }
    Ok(Nat::from_le_bytes(data))
}

pub fn encode_power_plan_header(plan: &MatrixPowerPlan) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_u8(1);
    match &plan.prepared {
        None => w.write_u8(0),
        Some(p) => {
            w.write_u8(1);
            w.write_uleb(p.full_width as u64);
            write_usize_vec(&mut w, &p.active_map);
            write_mat_blob(&mut w, &p.core);
        }
    }
    match &plan.transient {
        None => w.write_u8(0),
        Some(t) => {
            w.write_u8(1);
            w.write_uleb(t.width as u64);
            w.write_uleb(t.row_depth as u64);
            write_usize_vec(&mut w, &t.alive);
            write_opt_mat(&mut w, &t.prefix_mat);
            write_opt_mat(&mut w, &t.sub_alive);
            w.write_uleb(t.col_depth as u64);
            write_usize_vec(&mut w, &t.core);
            write_opt_mat(&mut w, &t.suffix_mat);
            write_mat_blob(&mut w, &t.core_mat);
        }
    }
    match &plan.unipotent {
        None => w.write_u8(0),
        Some(u) => {
            w.write_u8(1);
            w.write_uleb(u.width as u64);
            w.write_uleb(u.degree as u64);
            write_mat_blob(&mut w, &u.nilpotent);
        }
    }
    match &plan.ch {
        None => w.write_u8(0),
        Some(c) => {
            w.write_u8(1);
            w.write_uleb(c.n as u64);
            write_signed_vec(&mut w, &c.char_poly);
        }
    }
    w.buf
}

pub fn decode_power_plan_header(data: &[u8]) -> Result<MatrixPowerPlan, String> {
    let mut r = BinReader::new(data);
    if r.read_u8()? != 1 {
        return Err("unsupported power plan header version".into());
    }
    let prepared = match r.read_u8()? {
        0 => None,
        1 => Some(PreparedMatrix {
            full_width: read_usize(&mut r)?,
            active_map: read_usize_vec(&mut r)?,
            core: read_mat_blob(&mut r)?,
        }),
        t => return Err(format!("unknown prepared tag {t}")),
    };
    let transient = match r.read_u8()? {
        0 => None,
        1 => Some(TransientPeelPlan {
            width: read_usize(&mut r)?,
            row_depth: read_usize(&mut r)?,
            alive: read_usize_vec(&mut r)?,
            prefix_mat: read_opt_mat(&mut r)?,
            sub_alive: read_opt_mat(&mut r)?,
            col_depth: read_usize(&mut r)?,
            core: read_usize_vec(&mut r)?,
            suffix_mat: read_opt_mat(&mut r)?,
            core_mat: read_mat_blob(&mut r)?,
        }),
        t => return Err(format!("unknown transient tag {t}")),
    };
    let unipotent = match r.read_u8()? {
        0 => None,
        1 => Some(UnipotentPlan::from_parts(
            read_usize(&mut r)?,
            read_usize(&mut r)?,
            read_mat_blob(&mut r)?,
        )),
        t => return Err(format!("unknown unipotent tag {t}")),
    };
    let ch = match r.read_u8()? {
        0 => None,
        1 => Some(CayleyHamiltonPlan {
            n: read_usize(&mut r)?,
            char_poly: read_signed_vec(&mut r)?,
            poly_ladder: Vec::new(),
            mat_basis: Vec::new(),
        }),
        t => return Err(format!("unknown ch tag {t}")),
    };
    r.finish_eof()?;
    Ok(MatrixPowerPlan {
        prepared,
        transient,
        unipotent,
        ch,
        doubling_ladder: Vec::new(),
    })
}

pub(crate) fn write_power_rows<'a, 'b>(
    tx: &Transaction<'_>,
    now: i64,
    tracker: &mut EntryTracker,
    plans: impl Iterator<Item = (&'a MatrixHash, &'a MatrixPowerPlan)>,
    products: impl Iterator<Item = (&'b (MatrixHash, Nat), &'b NatMatrix)>,
) -> Result<DeltaSaveStats, StoreError> {
    let mut stats = DeltaSaveStats::default();
    let mut plans = plans.peekable();
    let mut products = products.peekable();
    if plans.peek().is_none() && products.peek().is_none() {
        return Ok(stats);
    }
    let mut stmt = tx.prepare_cached(
        "INSERT INTO d0_entries (owner, slot, entry_key, value, updated_at)
         VALUES (?1, ?2, ?3, ?4, ?5)
         ON CONFLICT(owner, slot, entry_key) DO UPDATE SET
             value = excluded.value, updated_at = excluded.updated_at",
    )?;
    let mut upsert = |owner: &[u8], slot: i64, key: &[u8], val: &[u8]| -> Result<(), StoreError> {
        stmt.execute(params![owner, slot, key, val, now])?;
        stats.total_rows += 1;
        stats.d0_entry_rows += 1;
        stats.written_bytes += key.len() + val.len();
        Ok(())
    };

    for (&mh, plan) in plans {
        let prev = tracker.known_power_plan_sigs.get(&mh).copied();
        if prev.is_none() {
            upsert(
                &mh.0,
                SLOT_POWER_PLAN,
                KEY_PLAN,
                &encode_power_plan_header(plan),
            )?;
        }
        let (prev_dbl, prev_basis) = prev.unwrap_or((0, 0));
        for (k, mat) in plan.doubling_ladder.iter().enumerate().skip(prev_dbl) {
            let mut w = BinWriter::new();
            write_mat_blob(&mut w, mat);
            upsert(&mh.0, SLOT_POWER_DOUBLING, &encode_u_key(k), &w.buf)?;
        }
        let basis_len = if let Some(ref u) = plan.unipotent {
            for (k, mat) in u.powers.iter().enumerate().skip(prev_basis) {
                let mut w = BinWriter::new();
                w.write_u8(0);
                write_mat_blob(&mut w, mat);
                upsert(&mh.0, SLOT_POWER_BASIS, &encode_u_key(k), &w.buf)?;
            }
            u.powers.len()
        } else if let Some(ref c) = plan.ch {
            if prev.is_some() && prev_basis == 0 {
                upsert(
                    &mh.0,
                    SLOT_POWER_PLAN,
                    KEY_PLAN,
                    &encode_power_plan_header(plan),
                )?;
            }
            for (k, poly) in c.poly_ladder.iter().enumerate().skip(prev_basis) {
                let mut w = BinWriter::new();
                w.write_u8(1);
                write_signed_vec(&mut w, poly);
                upsert(&mh.0, SLOT_POWER_BASIS, &encode_u_key(k), &w.buf)?;
            }
            c.poly_ladder.len()
        } else {
            0
        };
        if !tracker.snapshot {
            tracker
                .known_power_plan_sigs
                .insert(mh, (plan.doubling_ladder.len(), basis_len));
        }
    }

    for ((mh, steps), mat) in products {
        let pkey = (!tracker.snapshot).then(|| (*mh, steps.clone()));
        if pkey
            .as_ref()
            .is_some_and(|k| tracker.known_power_products.contains(k))
        {
            continue;
        }
        let key = steps.to_le_bytes();
        let mut w = BinWriter::new();
        write_mat_blob(&mut w, mat);
        upsert(&mh.0, SLOT_POWER_PRODUCT, &key, &w.buf)?;
        if let Some(pkey) = pkey {
            tracker.known_power_products.insert(pkey);
        }
    }
    Ok(stats)
}

pub(crate) fn assemble_plan(
    hdr_blob: &[u8],
    mut doubling: Vec<(usize, NatMatrix)>,
    mut basis_mats: Vec<(usize, NatMatrix)>,
    mut basis_polys: Vec<(usize, Vec<SignedInt>)>,
) -> Result<MatrixPowerPlan, StoreError> {
    let mut plan = decode_power_plan_header(hdr_blob).map_err(StoreError::Decode)?;
    doubling.sort_by_key(|(k, _)| *k);
    for (idx, (k, mat)) in doubling.into_iter().enumerate() {
        if k != idx {
            return Err(StoreError::Decode(
                "non-contiguous doubling_ladder slot=2".into(),
            ));
        }
        plan.doubling_ladder.push(Arc::new(mat));
    }
    if let Some(ref mut u) = plan.unipotent {
        basis_mats.sort_by_key(|(k, _)| *k);
        for (idx, (k, mat)) in basis_mats.into_iter().enumerate() {
            if k != idx {
                return Err(StoreError::Decode(
                    "non-contiguous unipotent powers slot=4".into(),
                ));
            }
            u.powers.push(mat);
        }
    }
    if let Some(ref mut c) = plan.ch {
        basis_polys.sort_by_key(|(k, _)| *k);
        for (idx, (k, poly)) in basis_polys.into_iter().enumerate() {
            if k != idx {
                return Err(StoreError::Decode(
                    "non-contiguous ch poly_ladder slot=4".into(),
                ));
            }
            c.poly_ladder.push(poly);
        }
    }
    Ok(plan)
}

pub(crate) fn decode_basis_row(
    key: &[u8],
    val: &[u8],
    basis_mats: &mut Vec<(usize, NatMatrix)>,
    basis_polys: &mut Vec<(usize, Vec<SignedInt>)>,
) -> Result<(), StoreError> {
    let k = decode_u_key(key).map_err(StoreError::Decode)?;
    let mut r = BinReader::new(val);
    match r.read_u8().map_err(StoreError::Decode)? {
        0 => {
            let m = read_mat_blob(&mut r).map_err(StoreError::Decode)?;
            r.finish_eof().map_err(StoreError::Decode)?;
            basis_mats.push((k, m));
        }
        1 => {
            let p = read_signed_vec(&mut r).map_err(StoreError::Decode)?;
            r.finish_eof().map_err(StoreError::Decode)?;
            basis_polys.push((k, p));
        }
        t => return Err(StoreError::Decode(format!("unknown slot=4 tag {t}"))),
    }
    Ok(())
}

pub(crate) fn plan_sig(plan: &MatrixPowerPlan) -> (usize, usize) {
    let basis_len = plan.unipotent.as_ref().map_or_else(
        || plan.ch.as_ref().map_or(0, |c| c.poly_ladder.len()),
        |u| u.powers.len(),
    );
    (plan.doubling_ladder.len(), basis_len)
}

pub(crate) fn write_hier_rows<'a>(
    tx: &Transaction<'_>,
    now: i64,
    items: impl Iterator<Item = (&'a IrHash, &'a HierEntry)>,
) -> Result<(usize, usize), StoreError> {
    let mut items = items.peekable();
    if items.peek().is_none() {
        return Ok((0, 0));
    }
    let mut stmt = tx.prepare_cached(
        "INSERT INTO hier_entries (ir_hash, slot, entry_key, value, updated_at)
         VALUES (?1, ?2, ?3, ?4, ?5)
         ON CONFLICT(ir_hash, slot, entry_key) DO UPDATE SET
             value = excluded.value, updated_at = excluded.updated_at",
    )?;
    let (mut rows_written, mut bytes_written) = (0usize, 0usize);
    let mut put = |ih: &IrHash, slot: i64, key: &[u8], val: &[u8]| -> Result<(), StoreError> {
        stmt.execute(params![ih.0.as_slice(), slot, key, val, now])?;
        rows_written += 1;
        bytes_written += key.len() + val.len();
        Ok(())
    };

    for (ih, he) in items {
        if let Some(ref stop) = he.stop {
            if let Some(opt_bound) = stop.dag_bound {
                let mut w = BinWriter::new();
                match opt_bound {
                    None => w.write_u8(0),
                    Some((b, simple)) => {
                        w.write_u8(1);
                        w.write_uleb(b);
                        w.write_u8(u8::from(simple));
                    }
                }
                put(ih, SLOT_HIER_DAG, KEY_DAG, &w.buf)?;
            }
            for (&mask, &(next_mask, cost)) in &stop.support_edges {
                let mut key = [b'e'; 9];
                key[1..9].copy_from_slice(&mask.to_le_bytes());
                let mut w = BinWriter::new();
                w.write_uleb(next_mask);
                w.write_uleb(cost as u32 as u64);
                put(ih, SLOT_HIER_STOP, &key, &w.buf)?;
            }
            for (&sv, opt_ds) in &stop.date_slices {
                let (mut kw, mut vw) = (BinWriter::new(), BinWriter::new());
                kw.write_u8(b's');
                kw.write_uleb(sv as u64);
                match opt_ds {
                    None => vw.write_u8(0),
                    Some(DateSlice::ConstantNever) => vw.write_u8(1),
                    Some(DateSlice::Projected {
                        sliced_ir,
                        mapping,
                        sliced_stop,
                    }) => {
                        vw.write_u8(2);
                        vw.write_bytes(&encode_region(sliced_ir));
                        write_u32_vec(&mut vw, mapping);
                        vw.write_uleb(*sliced_stop as u64);
                    }
                }
                put(ih, SLOT_HIER_STOP, &kw.buf, &vw.buf)?;
            }
        }
        if let Some(ref pay) = he.payment {
            put(
                ih,
                SLOT_HIER_PAYMENT,
                KEY_SHAPE,
                &encode_payment_shape(&pay.shape),
            )?;
            for cal in &pay.calendars {
                let mut kw = BinWriter::new();
                kw.buf.extend_from_slice(b"cal");
                kw.write_uleb(cal.mask);
                kw.write_uleb(cal.exact_control.len() as u64);
                cal.exact_control.iter().for_each(|n| kw.write_nat(n));
                put(ih, SLOT_HIER_PAYMENT, &kw.buf, &encode_calendar_val(cal))?;
            }
        }
        for orb in &he.child_orbits {
            let (mut kw, mut vw) = (BinWriter::new(), BinWriter::new());
            kw.buf.extend_from_slice(&orb.mask.to_le_bytes());
            kw.write_uleb(orb.stop_var as u64);
            vw.write_uleb(orb.orbit.prefix as u64);
            vw.write_uleb(orb.orbit.zeros.len() as u64);
            let mut bits = vec![0u8; orb.orbit.zeros.len().div_ceil(8)];
            for (i, &z) in orb.orbit.zeros.iter().enumerate() {
                if z {
                    bits[i / 8] |= 1 << (i % 8);
                }
            }
            vw.buf.extend_from_slice(&bits);
            put(ih, SLOT_HIER_ORBIT, &kw.buf, &vw.buf)?;
        }
    }
    Ok((rows_written, bytes_written))
}

pub(crate) fn apply_hier_row(
    entry: &mut HierEntry,
    slot: i64,
    key: &[u8],
    val: &[u8],
    extra_irs: &mut Vec<IrHash>,
    extra_mats: &mut Vec<MatrixHash>,
) -> Result<(), String> {
    match slot {
        SLOT_HIER_DAG if key == KEY_DAG => {
            let mut r = BinReader::new(val);
            let b = match r.read_u8()? {
                0 => None,
                1 => Some((r.read_uleb()?, r.read_u8()? != 0)),
                t => return Err(format!("unknown dag_bound tag {t}")),
            };
            r.finish_eof()?;
            entry.stop_mut().dag_bound = Some(b);
        }
        SLOT_HIER_STOP if key.first() == Some(&b'e') && key.len() == 9 => {
            let mask = u64::from_le_bytes(key[1..9].try_into().unwrap());
            let mut r = BinReader::new(val);
            let (next_mask, cost) = (r.read_uleb()?, r.read_uleb()? as u32 as i32);
            r.finish_eof()?;
            entry
                .stop_mut()
                .support_edges
                .insert(mask, (next_mask, cost));
        }
        SLOT_HIER_STOP if key.first() == Some(&b's') => {
            let mut kr = BinReader::new(&key[1..]);
            let sv = read_usize(&mut kr)?;
            kr.finish_eof()?;
            let mut vr = BinReader::new(val);
            let ds = match vr.read_u8()? {
                0 => None,
                1 => Some(DateSlice::ConstantNever),
                2 => {
                    let ir = decode_region(vr.read_bytes()?)?;
                    extra_irs.push(ir.ir_hash);
                    Some(DateSlice::Projected {
                        sliced_ir: ir,
                        mapping: read_u32_vec(&mut vr)?,
                        sliced_stop: read_usize(&mut vr)?,
                    })
                }
                t => return Err(format!("unknown DateSlice tag {t}")),
            };
            vr.finish_eof()?;
            entry.stop_mut().date_slices.insert(sv, ds);
        }
        SLOT_HIER_PAYMENT if key == KEY_SHAPE => {
            let shape = decode_payment_shape(val)?;
            let pay = entry.payment.get_or_insert_with(|| {
                Box::new(PaymentCacheEntry {
                    shape: shape.clone(),
                    calendars: Vec::new(),
                })
            });
            pay.shape = shape;
        }
        SLOT_HIER_PAYMENT if key.starts_with(b"cal") => {
            let cal = decode_calendar_val(val)?;
            if let Some(ref comp) = cal.compiled {
                extra_mats.push(comp.prefix_mat.hash);
                extra_mats.push(comp.cycle_mat.hash);
                comp.phase_mats
                    .iter()
                    .for_each(|pm| extra_mats.push(pm.hash));
            }
            let pay = entry.payment.get_or_insert_with(|| {
                Box::new(PaymentCacheEntry {
                    shape: PaymentShape {
                        width: 0,
                        control: Vec::new(),
                        items: Vec::new(),
                    },
                    calendars: Vec::new(),
                })
            });
            pay.calendars.push(cal);
        }
        SLOT_HIER_ORBIT if key.len() >= 9 => {
            let mask = u64::from_le_bytes(key[0..8].try_into().unwrap());
            let mut kr = BinReader::new(&key[8..]);
            let stop_var = read_usize(&mut kr)?;
            kr.finish_eof()?;
            let mut vr = BinReader::new(val);
            let (prefix, zlen) = (read_usize(&mut vr)?, read_usize(&mut vr)?);
            let bits = vr.read_exact(zlen.div_ceil(8))?;
            vr.finish_eof()?;
            let zeros = (0..zlen)
                .map(|i| ((bits[i / 8] >> (i % 8)) & 1) != 0)
                .collect();
            entry.child_orbits.push(CachedChildOrbit {
                mask,
                stop_var,
                orbit: ChildOrbit { prefix, zeros },
            });
        }
        _ => return Err(format!("invalid hier_entries slot={slot}")),
    }
    Ok(())
}
