use blind_bigint::{Nat, SignedInt};
use blind_core::d0::{MatrixHash, NatMatrix, SupportHash};
use blind_core::hierarchy::stop::StopCacheEntry;
use blind_core::hierarchy::summary::ChildSummary;
use blind_core::pool::{
    CachedCalendar, ChildPayment, CompiledCalendar, HierEntry, Limits, PayItem, PayOp, PaymentShape,
};
use blind_core::Pool;
use blind_ir::{decompose_region, IrHash, RegionIr, RegionItem};
use rusqlite::{params, Connection, OptionalExtension};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::collections::VecDeque;

use crate::codec_bin::{decode_matrix, decode_region, decode_summary, BinReader, BinWriter};
use crate::entries::{hydrate_support_with_entries, load_slot80_for_ir, EntryTracker};
use crate::power_hier::{
    apply_hier_row, assemble_plan, decode_basis_row, decode_nat_key, decode_u_key, plan_sig,
    read_mat_blob, read_u64_vec, read_usize, read_usize_vec, write_mat_blob, write_u64_vec,
    write_usize_vec, SLOT_POWER_BASIS, SLOT_POWER_DOUBLING, SLOT_POWER_PLAN, SLOT_POWER_PRODUCT,
};
use crate::{encode_limits, read_hash16, DiskStore, StoreError};

/// Hydration counts produced by [`DiskStore::load_selected`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LoadStats {
    pub requested_pids: usize,
    pub matched_pids: usize,
    pub ir_loaded: usize,
    pub summary_loaded: usize,
    pub d0_links_loaded: usize,
    pub matrix_loaded: usize,
    pub support_loaded: usize,
    pub entries_loaded: usize,
}

impl LoadStats {
    #[must_use]
    pub const fn total_loaded(&self) -> usize {
        self.matched_pids
            + self.ir_loaded
            + self.summary_loaded
            + self.d0_links_loaded
            + self.matrix_loaded
            + self.support_loaded
            + self.entries_loaded
    }
}

fn collect_ir_closure_targets(
    ir: &RegionIr,
    ir_queue: &mut VecDeque<IrHash>,
    visited_irs: &mut FxHashSet<IrHash>,
    sub_ir_queue: &mut VecDeque<IrHash>,
    visited_sub_irs: &mut FxHashSet<IrHash>,
) {
    if visited_sub_irs.insert(ir.ir_hash) {
        sub_ir_queue.push_back(ir.ir_hash);
    }

    let decomp = decompose_region(ir);
    if decomp.parts.len() > 1 || !decomp.write_only_sinks.is_empty() {
        for part in &decomp.parts {
            if visited_sub_irs.insert(part.region.ir_hash) {
                sub_ir_queue.push_back(part.region.ir_hash);
            }
        }
    }

    let mut stack: Vec<&RegionIr> = vec![ir];
    while let Some(cur) = stack.pop() {
        for item in &cur.items {
            if let RegionItem::CallNode { child, .. } = item {
                if visited_irs.insert(child.ir_hash) {
                    ir_queue.push_back(child.ir_hash);
                }
                if visited_sub_irs.insert(child.ir_hash) {
                    sub_ir_queue.push_back(child.ir_hash);
                }
                let child_decomp = decompose_region(child);
                if child_decomp.parts.len() > 1 || !child_decomp.write_only_sinks.is_empty() {
                    for part in &child_decomp.parts {
                        if visited_sub_irs.insert(part.region.ir_hash) {
                            sub_ir_queue.push_back(part.region.ir_hash);
                        }
                    }
                }
                stack.push(child);
            }
        }
    }
}

impl DiskStore {
    /// Hydrate ONLY the transitive dependency closure of `requests` into `pool`
    /// (`pid_index -> ir_programs -> d0_links + child_summaries -> matrices + supports + d0_entries`).
    pub fn load_selected(
        &self,
        pool: &mut Pool,
        requests: &[(Nat, Limits)],
    ) -> Result<LoadStats, StoreError> {
        let mut stats = LoadStats {
            requested_pids: requests.len(),
            ..LoadStats::default()
        };

        let mut ir_queue: VecDeque<IrHash> = VecDeque::new();
        let mut visited_irs: FxHashSet<IrHash> = FxHashSet::default();
        let mut sub_ir_queue: VecDeque<IrHash> = VecDeque::new();
        let mut visited_sub_irs: FxHashSet<IrHash> = FxHashSet::default();
        let mut mat_queue: VecDeque<MatrixHash> = VecDeque::new();
        let mut visited_mats: FxHashSet<MatrixHash> = FxHashSet::default();
        let mut sup_queue: VecDeque<SupportHash> = VecDeque::new();
        let mut visited_sups: FxHashSet<SupportHash> = FxHashSet::default();

        {
            let mut stmt_pid = self.conn.prepare_cached(
                "SELECT ir_hash FROM pid_index WHERE pid_dec = ?1 AND limits_key = ?2",
            )?;
            for (pid, limits) in requests {
                let pid_dec = pid.to_decimal_string();
                let limits_key = encode_limits(limits);
                let hb: Option<Vec<u8>> = stmt_pid
                    .query_row(params![pid_dec, limits_key.as_slice()], |r| r.get(0))
                    .optional()?;
                if let Some(hb) = hb {
                    let ih = IrHash(read_hash16(&hb, "ir hash")?);
                    pool.insert_loaded_pid_index(pid.clone(), *limits, ih);
                    stats.matched_pids += 1;
                    if visited_irs.insert(ih) {
                        ir_queue.push_back(ih);
                    }
                }
            }
        }

        while !ir_queue.is_empty() || !sub_ir_queue.is_empty() {
            while let Some(ih) = ir_queue.pop_front() {
                let blob: Option<Vec<u8>> = self
                    .conn
                    .prepare_cached("SELECT canonical_blob FROM ir_programs WHERE ir_hash = ?1")?
                    .query_row([ih.0.as_slice()], |r| r.get(0))
                    .optional()?;
                if let Some(blob) = blob {
                    let ir = decode_region(&blob).map_err(StoreError::Decode)?;
                    collect_ir_closure_targets(
                        &ir,
                        &mut ir_queue,
                        &mut visited_irs,
                        &mut sub_ir_queue,
                        &mut visited_sub_irs,
                    );
                    pool.insert_loaded_ir(ir);
                    stats.ir_loaded += 1;
                } else if visited_sub_irs.insert(ih) {
                    sub_ir_queue.push_back(ih);
                }
            }

            while let Some(sub_ih) = sub_ir_queue.pop_front() {
                let link: Option<(Vec<u8>, Vec<u8>)> = self
                    .conn
                    .prepare_cached("SELECT mat_hash, sup_hash FROM d0_links WHERE ir_hash = ?1")?
                    .query_row([sub_ih.0.as_slice()], |r| Ok((r.get(0)?, r.get(1)?)))
                    .optional()?;
                if let Some((mhb, shb)) = link {
                    let mh = MatrixHash(read_hash16(&mhb, "matrix hash")?);
                    let sh = SupportHash(read_hash16(&shb, "support hash")?);
                    pool.insert_loaded_d0_link(sub_ih, mh, sh);
                    stats.d0_links_loaded += 1;
                    if visited_mats.insert(mh) {
                        mat_queue.push_back(mh);
                    }
                    if visited_sups.insert(sh) {
                        sup_queue.push_back(sh);
                    }
                }

                let sum_row: Option<(i64, Vec<u8>)> = self
                    .conn
                    .prepare_cached("SELECT kind, payload FROM summaries WHERE ir_hash = ?1")?
                    .query_row([sub_ih.0.as_slice()], |r| Ok((r.get(0)?, r.get(1)?)))
                    .optional()?;
                if let Some((kind, payload)) = sum_row {
                    let summary =
                        decode_summary(kind as u8, &payload).map_err(StoreError::Decode)?;
                    if let ChildSummary::PureD0 {
                        mat_hash,
                        support_hash,
                        ..
                    } = &summary
                    {
                        if visited_mats.insert(*mat_hash) {
                            mat_queue.push_back(*mat_hash);
                        }
                        if visited_sups.insert(*support_hash) {
                            sup_queue.push_back(*support_hash);
                        }
                    }
                    pool.insert_loaded_summary(sub_ih, summary);
                    stats.summary_loaded += 1;
                }

                stats.entries_loaded += load_slot80_for_ir(&self.conn, pool, &sub_ih)?;

                let (hier_cnt, extra_irs, extra_mats) =
                    hydrate_hier_for_ir(&self.conn, pool, sub_ih)?;
                stats.entries_loaded += hier_cnt;
                for e_ir in extra_irs {
                    if visited_sub_irs.insert(e_ir) {
                        sub_ir_queue.push_back(e_ir);
                    }
                }
                for e_mat in extra_mats {
                    if visited_mats.insert(e_mat) {
                        mat_queue.push_back(e_mat);
                    }
                }
            }
        }

        let mut tracker = self.tracker.borrow_mut();
        while let Some(mh) = mat_queue.pop_front() {
            let row: Option<(i64, i64, i64, Vec<u8>)> = self
                .conn
                .prepare_cached("SELECT rows, cols, codec, data FROM matrices WHERE mat_hash = ?1")?
                .query_row([mh.0.as_slice()], |r| {
                    Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?))
                })
                .optional()?;
            if let Some((r, c, codec, data)) = row {
                let mat = decode_matrix(r as usize, c as usize, codec as u8, &data)
                    .map_err(StoreError::Decode)?;
                pool.insert_loaded_matrix(mat);
                stats.matrix_loaded += 1;
            }
            let min_pid: Option<String> = self
                .conn
                .prepare_cached(
                    "SELECT min_pid_dec FROM reverse_pids WHERE kind = 1 AND hash = ?1",
                )?
                .query_row([mh.0.as_slice()], |r| r.get(0))
                .optional()?;
            if let Some(pid_dec) = min_pid {
                let pid = Nat::from_decimal_str(&pid_dec).map_err(StoreError::Decode)?;
                pool.insert_loaded_reverse_pid(1, mh.0, pid);
            }
            stats.entries_loaded += hydrate_power_for_matrix(&self.conn, pool, &mut tracker, mh)?;
        }

        while let Some(sh) = sup_queue.pop_front() {
            let blob: Option<Vec<u8>> = self
                .conn
                .prepare_cached("SELECT orbits_blob FROM supports WHERE sup_hash = ?1")?
                .query_row([sh.0.as_slice()], |r| r.get(0))
                .optional()?;
            if let Some(blob) = blob {
                let (sg, entry_count) =
                    hydrate_support_with_entries(&self.conn, sh, &blob, &mut tracker)?;
                pool.insert_loaded_support(sg);
                stats.support_loaded += 1;
                stats.entries_loaded += entry_count;
            }
        }

        pool.enforce_budget();
        Ok(stats)
    }
}

fn write_pay_ops(w: &mut BinWriter, ops: &[PayOp]) {
    w.write_uleb(ops.len() as u64);
    for op in ops {
        w.write_u8(op.src);
        w.write_uleb(op.need_mask);
        w.write_uleb(op.target_mask);
        w.write_uleb(op.targets.len() as u64);
        w.buf.extend_from_slice(&op.targets);
        w.write_u8(op.src_slot.unwrap_or(u8::MAX));
        w.write_uleb(op.target_slots.len() as u64);
        w.buf.extend_from_slice(&op.target_slots);
    }
}

fn read_pay_ops(r: &mut BinReader<'_>) -> Result<Vec<PayOp>, String> {
    (0..read_usize(r)?)
        .map(|_| {
            let (src, need_mask, target_mask) = (r.read_u8()?, r.read_uleb()?, r.read_uleb()?);
            let nt = read_usize(r)?;
            let targets = SmallVec::from_slice(r.read_exact(nt)?);
            let ss = r.read_u8()?;
            let nts = read_usize(r)?;
            let target_slots = SmallVec::from_slice(r.read_exact(nts)?);
            Ok(PayOp {
                src,
                need_mask,
                target_mask,
                targets,
                src_slot: (ss != u8::MAX).then_some(ss),
                target_slots,
            })
        })
        .collect()
}

pub(crate) fn encode_payment_shape(shape: &PaymentShape) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_uleb(shape.width as u64);
    write_usize_vec(&mut w, &shape.control);
    w.write_uleb(shape.items.len() as u64);
    for item in &shape.items {
        match item {
            PayItem::Flat(ops) => {
                w.write_u8(0);
                write_pay_ops(&mut w, ops);
            }
            PayItem::Call {
                timer,
                timer_slot,
                guard_bit,
                counter,
                counter_slot,
                body,
            } => {
                w.write_u8(1);
                w.write_u8(*timer);
                w.write_u8(*timer_slot);
                w.write_uleb(*guard_bit);
                w.write_u8(counter.unwrap_or(u8::MAX));
                w.write_u8(counter_slot.unwrap_or(u8::MAX));
                write_pay_ops(&mut w, body);
            }
        }
    }
    w.buf
}

pub(crate) fn decode_payment_shape(data: &[u8]) -> Result<PaymentShape, String> {
    let mut r = BinReader::new(data);
    let (width, control, n) = (
        read_usize(&mut r)?,
        read_usize_vec(&mut r)?,
        read_usize(&mut r)?,
    );
    let mut items = Vec::with_capacity(n);
    for _ in 0..n {
        items.push(match r.read_u8()? {
            0 => PayItem::Flat(read_pay_ops(&mut r)?),
            1 => {
                let (timer, timer_slot, guard_bit) = (r.read_u8()?, r.read_u8()?, r.read_uleb()?);
                let (rc, rcs) = (r.read_u8()?, r.read_u8()?);
                PayItem::Call {
                    timer,
                    timer_slot,
                    guard_bit,
                    counter: (rc != u8::MAX).then_some(rc),
                    counter_slot: (rcs != u8::MAX).then_some(rcs),
                    body: read_pay_ops(&mut r)?,
                }
            }
            t => return Err(format!("unknown PayItem tag {t}")),
        });
    }
    r.finish_eof()?;
    Ok(PaymentShape {
        width,
        control,
        items,
    })
}

pub(crate) fn encode_calendar_val(cal: &CachedCalendar) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_uleb(cal.mask);
    w.write_uleb(cal.exact_control.len() as u64);
    cal.exact_control.iter().for_each(|n| w.write_nat(n));
    write_u64_vec(&mut w, &cal.masks);
    w.write_uleb(cal.phases.len() as u64);
    for ph in &cal.phases {
        w.write_uleb(ph.len() as u64);
        for opt_cp in ph {
            match opt_cp {
                None => w.write_u8(0),
                Some(cp) => {
                    w.write_u8(1);
                    write_u64_vec(&mut w, &cp.masks);
                    w.write_uleb(cp.repeat as u64);
                    w.write_nat(&cp.paid);
                    w.write_nat(&cp.residual);
                }
            }
        }
    }
    w.write_uleb(cal.repeat as u64);
    match &cal.compiled {
        None => w.write_u8(0),
        Some(comp) => {
            w.write_u8(1);
            w.write_uleb(comp.phase_mats.len() as u64);
            comp.phase_mats
                .iter()
                .for_each(|pm| write_mat_blob(&mut w, pm));
            write_mat_blob(&mut w, &comp.prefix_mat);
            write_mat_blob(&mut w, &comp.cycle_mat);
        }
    }
    w.buf
}

pub(crate) fn decode_calendar_val(data: &[u8]) -> Result<CachedCalendar, String> {
    let mut r = BinReader::new(data);
    let mask = r.read_uleb()?;
    let nec = read_usize(&mut r)?;
    let mut exact_control = SmallVec::with_capacity(nec);
    for _ in 0..nec {
        exact_control.push(r.read_nat()?);
    }
    let masks = read_u64_vec(&mut r)?;
    let np = read_usize(&mut r)?;
    let mut phases = Vec::with_capacity(np);
    for _ in 0..np {
        let mut ph = Vec::with_capacity(read_usize(&mut r)?);
        for _ in 0..ph.capacity() {
            ph.push(match r.read_u8()? {
                0 => None,
                1 => Some(ChildPayment {
                    masks: read_u64_vec(&mut r)?,
                    repeat: read_usize(&mut r)?,
                    paid: r.read_nat()?,
                    residual: r.read_nat()?,
                }),
                t => return Err(format!("unknown ChildPayment tag {t}")),
            });
        }
        phases.push(ph);
    }
    let repeat = read_usize(&mut r)?;
    let compiled = match r.read_u8()? {
        0 => None,
        1 => {
            let npm = read_usize(&mut r)?;
            let phase_mats = (0..npm)
                .map(|_| read_mat_blob(&mut r))
                .collect::<Result<Vec<_>, _>>()?;
            Some(CompiledCalendar {
                phase_mats,
                prefix_mat: read_mat_blob(&mut r)?,
                cycle_mat: read_mat_blob(&mut r)?,
            })
        }
        t => return Err(format!("unknown compiled tag {t}")),
    };
    r.finish_eof()?;
    Ok(CachedCalendar {
        mask,
        exact_control,
        masks,
        phases,
        repeat,
        compiled,
    })
}

fn hydrate_power_for_matrix(
    conn: &Connection,
    pool: &mut Pool,
    tracker: &mut EntryTracker,
    mh: MatrixHash,
) -> Result<usize, StoreError> {
    let mut stmt = conn.prepare_cached(
        "SELECT slot, entry_key, value FROM d0_entries WHERE owner = ?1 AND slot IN (1, 2, 3, 4)",
    )?;
    let mut rows = stmt.query([mh.0.as_slice()])?;
    let mut loaded = 0usize;
    let mut hdr: Option<Vec<u8>> = None;
    let (mut doubling, mut basis_mats, mut basis_polys) = (Vec::new(), Vec::new(), Vec::new());

    while let Some(row) = rows.next()? {
        let (slot, key, val): (i64, Vec<u8>, Vec<u8>) = (row.get(0)?, row.get(1)?, row.get(2)?);
        loaded += 1;
        match slot {
            SLOT_POWER_PRODUCT => {
                let steps = decode_nat_key(&key).map_err(StoreError::Decode)?;
                let mut r = BinReader::new(&val);
                let mat = read_mat_blob(&mut r).map_err(StoreError::Decode)?;
                r.finish_eof().map_err(StoreError::Decode)?;
                tracker.known_power_products.insert((mh, steps.clone()));
                pool.insert_loaded_power_product(mh, steps, mat);
            }
            SLOT_POWER_DOUBLING => {
                let k = decode_u_key(&key).map_err(StoreError::Decode)?;
                let mut r = BinReader::new(&val);
                let mat = read_mat_blob(&mut r).map_err(StoreError::Decode)?;
                r.finish_eof().map_err(StoreError::Decode)?;
                doubling.push((k, mat));
            }
            SLOT_POWER_PLAN => hdr = Some(val),
            SLOT_POWER_BASIS => decode_basis_row(&key, &val, &mut basis_mats, &mut basis_polys)?,
            _ => {}
        }
    }

    if let Some(hdr_blob) = hdr {
        let plan = assemble_plan(&hdr_blob, doubling, basis_mats, basis_polys)?;
        tracker.known_power_plan_sigs.insert(mh, plan_sig(&plan));
        pool.insert_loaded_power_plan(mh, plan);
    }
    Ok(loaded)
}

pub(crate) fn load_all_power_entries(
    conn: &Connection,
    pool: &mut Pool,
    mut tracker: Option<&mut EntryTracker>,
) -> Result<usize, StoreError> {
    type PlanAcc = (
        Option<Vec<u8>>,
        Vec<(usize, NatMatrix)>,
        Vec<(usize, NatMatrix)>,
        Vec<(usize, Vec<SignedInt>)>,
        usize,
    );
    let mut plans: FxHashMap<MatrixHash, PlanAcc> = FxHashMap::default();
    let mut loaded = 0usize;
    let mut stmt = conn.prepare(
        "SELECT owner, slot, entry_key, value FROM d0_entries WHERE slot IN (1, 2, 3, 4)",
    )?;
    let mut rows = stmt.query([])?;
    while let Some(row) = rows.next()? {
        let mh = MatrixHash(read_hash16(row.get_ref(0)?.as_blob()?, "matrix hash")?);
        let slot: i64 = row.get(1)?;
        let (key, val) = (row.get_ref(2)?.as_blob()?, row.get_ref(3)?.as_blob()?);
        if slot == SLOT_POWER_PRODUCT {
            let steps = decode_nat_key(key).map_err(StoreError::Decode)?;
            let mut r = BinReader::new(val);
            let mat = read_mat_blob(&mut r).map_err(StoreError::Decode)?;
            r.finish_eof().map_err(StoreError::Decode)?;
            if Pool::power_product_bytes(&mat) > pool.remaining_cache_bytes() {
                continue;
            }
            loaded += 1;
            if let Some(t) = tracker.as_deref_mut() {
                t.known_power_products.insert((mh, steps.clone()));
            }
            pool.insert_loaded_power_product(mh, steps, mat);
            continue;
        }
        let acc = plans.entry(mh).or_default();
        acc.4 += 1;
        match slot {
            SLOT_POWER_PLAN => acc.0 = Some(val.to_vec()),
            SLOT_POWER_DOUBLING => {
                let k = decode_u_key(key).map_err(StoreError::Decode)?;
                let mut r = BinReader::new(val);
                let mat = read_mat_blob(&mut r).map_err(StoreError::Decode)?;
                r.finish_eof().map_err(StoreError::Decode)?;
                acc.1.push((k, mat));
            }
            SLOT_POWER_BASIS => decode_basis_row(key, val, &mut acc.2, &mut acc.3)?,
            _ => {}
        }
    }
    for (mh, (hdr, dbl, bm, bp, count)) in plans {
        if let Some(hdr_blob) = hdr {
            let plan = assemble_plan(&hdr_blob, dbl, bm, bp)?;
            if plan.approx_bytes() > pool.remaining_cache_bytes() {
                continue;
            }
            loaded += count;
            if let Some(t) = tracker.as_deref_mut() {
                t.known_power_plan_sigs.insert(mh, plan_sig(&plan));
            }
            pool.insert_loaded_power_plan(mh, plan);
        }
    }
    Ok(loaded)
}

fn hydrate_hier_for_ir(
    conn: &Connection,
    pool: &mut Pool,
    ir_hash: IrHash,
) -> Result<(usize, Vec<IrHash>, Vec<MatrixHash>), StoreError> {
    let mut stmt = conn.prepare_cached(
        "SELECT slot, entry_key, value FROM hier_entries WHERE ir_hash = ?1 AND slot BETWEEN 100 AND 103 ORDER BY slot ASC",
    )?;
    let mut rows = stmt.query([ir_hash.0.as_slice()])?;
    let mut entry = HierEntry {
        stop: StopCacheEntry::default(),
        payment: None,
        child_orbits: Vec::new(),
    };
    let (mut count, mut extra_irs, mut extra_mats) = (0usize, Vec::new(), Vec::new());
    while let Some(row) = rows.next()? {
        let (slot, key, val): (i64, Vec<u8>, Vec<u8>) = (row.get(0)?, row.get(1)?, row.get(2)?);
        apply_hier_row(
            &mut entry,
            slot,
            &key,
            &val,
            &mut extra_irs,
            &mut extra_mats,
        )
        .map_err(StoreError::Decode)?;
        count += 1;
    }
    if count > 0 {
        pool.insert_loaded_hier_entry(ir_hash, entry);
    }
    Ok((count, extra_irs, extra_mats))
}

pub(crate) fn load_all_hier_entries(
    conn: &Connection,
    pool: &mut Pool,
) -> Result<usize, StoreError> {
    let mut stmt = conn.prepare(
        "SELECT ir_hash, slot, entry_key, value FROM hier_entries WHERE slot BETWEEN 100 AND 103 ORDER BY slot ASC",
    )?;
    let mut rows = stmt.query([])?;
    let mut by_ir: FxHashMap<IrHash, (HierEntry, usize)> = FxHashMap::default();
    let (mut count, mut extra_irs, mut extra_mats) = (0usize, Vec::new(), Vec::new());
    while let Some(row) = rows.next()? {
        let ih = IrHash(read_hash16(&row.get::<_, Vec<u8>>(0)?, "ir hash")?);
        let (slot, key, val): (i64, Vec<u8>, Vec<u8>) = (row.get(1)?, row.get(2)?, row.get(3)?);
        let (entry, nrows) = by_ir.entry(ih).or_insert_with(|| {
            (
                HierEntry {
                    stop: StopCacheEntry::default(),
                    payment: None,
                    child_orbits: Vec::new(),
                },
                0,
            )
        });
        apply_hier_row(entry, slot, &key, &val, &mut extra_irs, &mut extra_mats)
            .map_err(StoreError::Decode)?;
        *nrows += 1;
    }
    for (ih, (entry, nrows)) in by_ir {
        if entry.approx_bytes() > pool.remaining_cache_bytes() {
            continue;
        }
        count += nrows;
        pool.insert_loaded_hier_entry(ih, entry);
    }
    Ok(count)
}
