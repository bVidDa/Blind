use blind_core::d0::{
    GuardFlowPlan, LeafMatrix, MaskKey, MatrixHash, NatMatrix, SupportGraph, SupportHash,
};
use blind_core::{Pool, StopResult};
use blind_ir::{CompactOp, IrHash};
use rusqlite::{params, OptionalExtension, Transaction};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

use crate::codec_bin::{
    decode_first_zero_key, decode_leaf_matrix, decode_mask, decode_orbit_node, decode_stop_result,
    decode_support, encode_first_zero_key, encode_leaf_matrix, encode_mask, encode_orbit_node,
    encode_stop_result, encode_support_matrix, read_encoded_mat, read_mask, read_ops,
    write_encoded_mat, write_mask, write_ops, BinReader, BinWriter,
};
use crate::{unix_now, DiskStore, StoreError};

/// `d0_entries.slot` for individual `SupportGraph` orbit nodes (`mask -> SupportNode`).
pub const SLOT_SUPPORT_ORBIT: i64 = 5;
/// `d0_entries.slot` for cached `first_zero` facts (`(mask, stop_var) -> StopResult`).
pub const SLOT_FIRST_ZERO: i64 = 6;
/// `d0_entries.slot` for `LeafMatrix` ROBDD / `GuardFlowPlan` snapshots.
pub const SLOT_LEAF_OR_GUARD: i64 = 80;

pub(crate) const ENTRY_KEY_LEAF_MATRIX: &[u8] = b"leaf_matrix";
pub(crate) const ENTRY_KEY_GUARD_FLOW: &[u8] = b"gf";

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DeltaSaveStats {
    pub total_rows: usize,
    pub d0_entry_rows: usize,
    pub written_bytes: usize,
}

#[derive(Default)]
pub(crate) struct EntryTracker {
    // A private initial snapshot sees each canonical key once. Nothing will reuse
    // this tracker after publication, so it need not duplicate masks or powers.
    pub(crate) snapshot: bool,
    // An empty orbit set also records a support whose matrix is already on disk.
    known_orbits: FxHashMap<SupportHash, FxHashSet<MaskKey>>,
    known_first_zero: FxHashMap<([u8; 16], MaskKey, usize), Vec<u8>>,
    pub(crate) known_power_products: FxHashSet<(MatrixHash, blind_bigint::Nat)>,
    pub(crate) known_power_plan_sigs: FxHashMap<MatrixHash, (usize, usize)>,
}

impl EntryTracker {
    pub(crate) fn for_snapshot() -> Self {
        Self {
            snapshot: true,
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn tracked_supports(&self) -> usize {
        self.known_orbits.len()
    }

    pub(crate) fn clear(&mut self) {
        self.known_orbits.clear();
        self.known_first_zero.clear();
        self.known_power_products.clear();
        self.known_power_plan_sigs.clear();
    }

    pub(crate) fn record_loaded_support(&mut self, sh: SupportHash, sg: &SupportGraph) {
        let set = self.known_orbits.entry(sh).or_default();
        set.reserve(sg.nodes.len());
        for k in sg.nodes.keys() {
            set.insert(k.clone());
        }
    }

    pub(crate) fn record_loaded_first_zero(
        &mut self,
        owner: [u8; 16],
        mask: MaskKey,
        sv: usize,
        val: Vec<u8>,
    ) {
        self.known_first_zero.insert((owner, mask, sv), val);
    }
}

fn guard_owner(kind: u8, hash: &[u8; 16]) -> [u8; 17] {
    let mut owner = [0u8; 17];
    owner[0] = kind;
    owner[1..17].copy_from_slice(hash);
    owner
}

fn ensure_support_tracked(
    tx: &Transaction<'_>,
    now: i64,
    tracker: &mut EntryTracker,
    sh: SupportHash,
    sg: &SupportGraph,
    stats: &mut DeltaSaveStats,
) -> Result<(), StoreError> {
    if tracker.known_orbits.contains_key(&sh) {
        return Ok(());
    }
    let exists = !tracker.snapshot
        && tx
            .prepare_cached("SELECT 1 FROM supports WHERE sup_hash = ?1")?
            .exists([sh.0.as_slice()])?;
    if !exists {
        let blob = encode_support_matrix(&sg.matrix);
        tx.prepare_cached(
            "INSERT INTO supports (sup_hash, width, orbits_blob, updated_at)
             VALUES (?1, ?2, ?3, ?4)",
        )?
        .execute(params![sh.0.as_slice(), sg.matrix.width as i64, blob, now])?;
        stats.total_rows += 1;
        stats.written_bytes += blob.len();
        if !tracker.snapshot {
            tracker.known_orbits.entry(sh).or_default();
        }
        return Ok(());
    }

    let known = tracker.known_orbits.entry(sh).or_default();
    let mut stmt =
        tx.prepare_cached("SELECT entry_key FROM d0_entries WHERE owner = ?1 AND slot = ?2")?;
    let mut rows = stmt.query(params![sh.0.as_slice(), SLOT_SUPPORT_ORBIT])?;
    while let Some(row) = rows.next()? {
        let mask = decode_mask(row.get_ref(0)?.as_blob()?).map_err(StoreError::Decode)?;
        known.insert(mask);
    }
    let mut fz_stmt = tx
        .prepare_cached("SELECT entry_key, value FROM d0_entries WHERE owner = ?1 AND slot = ?2")?;
    let mut fz_rows = fz_stmt.query(params![sh.0.as_slice(), SLOT_FIRST_ZERO])?;
    while let Some(row) = fz_rows.next()? {
        let kb = row.get_ref(0)?.as_blob()?;
        let (mask, sv) = decode_first_zero_key(kb).map_err(StoreError::Decode)?;
        tracker
            .known_first_zero
            .insert((sh.0, mask, sv), row.get(1)?);
    }
    Ok(())
}

pub(crate) fn write_support_rows_incremental<'a>(
    tx: &Transaction<'_>,
    now: i64,
    tracker: &mut EntryTracker,
    items: impl Iterator<Item = (&'a SupportHash, &'a SupportGraph)>,
) -> Result<DeltaSaveStats, StoreError> {
    let mut stats = DeltaSaveStats::default();
    for (&sh, sg) in items {
        ensure_support_tracked(tx, now, tracker, sh, sg, &mut stats)?;
        let mut known = (!tracker.snapshot).then(|| tracker.known_orbits.entry(sh).or_default());
        let mut stmt = tx.prepare_cached(
            "INSERT INTO d0_entries (owner, slot, entry_key, value, updated_at)
             VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(owner, slot, entry_key) DO UPDATE SET
                 value = excluded.value,
                 updated_at = excluded.updated_at",
        )?;
        for (mask, node) in &sg.nodes {
            if known.as_ref().is_some_and(|set| set.contains(mask)) {
                continue;
            }
            let key = encode_mask(mask);
            let val = encode_orbit_node(node);
            stmt.execute(params![
                sh.0.as_slice(),
                SLOT_SUPPORT_ORBIT,
                key.as_slice(),
                val.as_slice(),
                now
            ])?;
            stats.total_rows += 1;
            stats.d0_entry_rows += 1;
            stats.written_bytes += key.len() + val.len();
            if let Some(set) = known.as_mut() {
                set.insert(mask.clone());
            }
        }
        for ((mask, sv), res) in sg.first_zero_entries() {
            let val = encode_stop_result(res);
            let cache_key = (!tracker.snapshot).then(|| (sh.0, mask.clone(), *sv));
            if cache_key
                .as_ref()
                .and_then(|k| tracker.known_first_zero.get(k))
                == Some(&val)
            {
                continue;
            }
            let key = encode_first_zero_key(mask, *sv);
            stmt.execute(params![
                sh.0.as_slice(),
                SLOT_FIRST_ZERO,
                key.as_slice(),
                val.as_slice(),
                now
            ])?;
            stats.total_rows += 1;
            stats.d0_entry_rows += 1;
            stats.written_bytes += key.len() + val.len();
            if let Some(cache_key) = cache_key {
                tracker.known_first_zero.insert(cache_key, val);
            }
        }
    }
    Ok(stats)
}

pub(crate) fn hydrate_support_with_entries(
    conn: &rusqlite::Connection,
    sh: SupportHash,
    orbits_blob: &[u8],
    tracker: &mut EntryTracker,
) -> Result<(SupportGraph, usize), StoreError> {
    let mut sg = decode_support(sh, orbits_blob).map_err(StoreError::Decode)?;
    let mut entry_count = 0usize;

    {
        let mut stmt = conn.prepare_cached(
            "SELECT entry_key, value FROM d0_entries WHERE owner = ?1 AND slot = ?2",
        )?;
        let mut rows = stmt.query(params![sh.0.as_slice(), SLOT_SUPPORT_ORBIT])?;
        while let Some(row) = rows.next()? {
            let kb = row.get_ref(0)?.as_blob()?;
            let vb = row.get_ref(1)?.as_blob()?;
            let mask = decode_mask(kb).map_err(StoreError::Decode)?;
            let node = decode_orbit_node(vb).map_err(StoreError::Decode)?;
            sg.nodes.insert(mask, node);
            entry_count += 1;
        }
    }

    reconstruct_support_cycles(&mut sg)?;

    {
        let mut stmt = conn.prepare_cached(
            "SELECT entry_key, value FROM d0_entries WHERE owner = ?1 AND slot = ?2",
        )?;
        let mut rows = stmt.query(params![sh.0.as_slice(), SLOT_FIRST_ZERO])?;
        while let Some(row) = rows.next()? {
            let kb = row.get_ref(0)?.as_blob()?;
            let vb: Vec<u8> = row.get(1)?;
            let (mask, sv) = decode_first_zero_key(kb).map_err(StoreError::Decode)?;
            let res = decode_stop_result(&vb).map_err(StoreError::Decode)?;
            sg.insert_loaded_first_zero(mask.clone(), sv, res);
            tracker.known_first_zero.insert((sh.0, mask, sv), vb);
            entry_count += 1;
        }
    }

    tracker.record_loaded_support(sh, &sg);
    Ok((sg, entry_count))
}

pub(crate) fn reconstruct_support_cycles(sg: &mut SupportGraph) -> Result<(), StoreError> {
    if sg.nodes.is_empty() {
        return Ok(());
    }
    let mut by_cid: FxHashMap<usize, Vec<(usize, MaskKey)>> = FxHashMap::default();
    let mut max_cid = 0usize;
    let mut has_cycle_nodes = false;
    for (mask, node) in &sg.nodes {
        if node.dist_to_cycle == 0 {
            has_cycle_nodes = true;
            max_cid = max_cid.max(node.cycle_id);
            by_cid
                .entry(node.cycle_id)
                .or_default()
                .push((node.cycle_offset, mask.clone()));
        }
    }
    if has_cycle_nodes {
        if sg.cycles.len() <= max_cid {
            sg.cycles.resize_with(max_cid + 1, Vec::new);
        }
        for (cid, members) in by_cid {
            if !sg.cycles[cid].is_empty() {
                continue;
            }
            let max_off = members.iter().map(|(off, _)| *off).max().unwrap_or(0);
            let mut slots = vec![None; max_off + 1];
            for (off, mask) in members {
                if slots[off].is_some() {
                    return Err(StoreError::Decode(
                        "duplicate cycle_offset in d0_entries".into(),
                    ));
                }
                slots[off] = Some(mask);
            }
            let mut cyc = Vec::with_capacity(slots.len());
            for slot in slots {
                cyc.push(slot.ok_or_else(|| {
                    StoreError::Decode("incomplete support cycle in d0_entries".into())
                })?);
            }
            sg.cycles[cid] = cyc;
        }
    }
    for node in sg.nodes.values() {
        let Some(cyc) = sg.cycles.get(node.cycle_id) else {
            return Err(StoreError::Decode("invalid cycle_id in SupportNode".into()));
        };
        if node.cycle_offset >= cyc.len() {
            return Err(StoreError::Decode(
                "invalid cycle_offset in SupportNode".into(),
            ));
        }
    }
    Ok(())
}

pub(crate) fn write_leaf_and_guard_rows<'a, 'b>(
    tx: &Transaction<'_>,
    now: i64,
    leaves: impl Iterator<Item = (&'a IrHash, &'a LeafMatrix)>,
    guards: impl Iterator<Item = (u8, [u8; 16], &'b GuardFlowPlan)>,
) -> Result<DeltaSaveStats, StoreError> {
    let mut stats = DeltaSaveStats::default();
    let mut leaves = leaves.peekable();
    let mut guards = guards.peekable();
    if leaves.peek().is_none() && guards.peek().is_none() {
        return Ok(stats);
    }
    let mut stmt = tx.prepare_cached(
        "INSERT INTO d0_entries (owner, slot, entry_key, value, updated_at)
         VALUES (?1, ?2, ?3, ?4, ?5)
         ON CONFLICT(owner, slot, entry_key) DO UPDATE SET
             value = excluded.value,
             updated_at = excluded.updated_at",
    )?;
    for (ih, lm) in leaves {
        let val = encode_leaf_matrix(lm);
        stmt.execute(params![
            ih.0.as_slice(),
            SLOT_LEAF_OR_GUARD,
            ENTRY_KEY_LEAF_MATRIX,
            val.as_slice(),
            now
        ])?;
        stats.total_rows += 1;
        stats.d0_entry_rows += 1;
        stats.written_bytes += ENTRY_KEY_LEAF_MATRIX.len() + val.len();
    }
    for (kind, hash, plan) in guards {
        let owner = guard_owner(kind, &hash);
        let val = encode_guard_flow_snapshot(&GuardFlowSnapshot::from_plan(plan));
        stmt.execute(params![
            owner.as_slice(),
            SLOT_LEAF_OR_GUARD,
            ENTRY_KEY_GUARD_FLOW,
            val.as_slice(),
            now
        ])?;
        stats.total_rows += 1;
        stats.d0_entry_rows += 1;
        stats.written_bytes += ENTRY_KEY_GUARD_FLOW.len() + val.len();
    }
    Ok(stats)
}

pub(crate) fn load_slot80_for_ir(
    conn: &rusqlite::Connection,
    pool: &mut Pool,
    ir_hash: &IrHash,
) -> Result<usize, StoreError> {
    let mut loaded = 0usize;
    let mut stmt_read = conn.prepare_cached(
        "SELECT value FROM d0_entries WHERE owner = ?1 AND slot = ?2 AND entry_key = ?3",
    )?;
    if let Some(lm_blob) = stmt_read
        .query_row(
            params![
                ir_hash.0.as_slice(),
                SLOT_LEAF_OR_GUARD,
                ENTRY_KEY_LEAF_MATRIX
            ],
            |r| r.get::<_, Vec<u8>>(0),
        )
        .optional()?
    {
        let lm = decode_leaf_matrix(&lm_blob).map_err(StoreError::Decode)?;
        let lm_hash = lm.hash;
        pool.insert_loaded_leaf_matrix(*ir_hash, lm);
        loaded += 1;

        let min_pid: Option<String> = conn
            .prepare_cached("SELECT min_pid_dec FROM reverse_pids WHERE kind = 2 AND hash = ?1")?
            .query_row([lm_hash.0.as_slice()], |r| r.get(0))
            .optional()?;
        if let Some(pid_dec) = min_pid {
            let pid = blind_bigint::Nat::from_decimal_str(&pid_dec).map_err(StoreError::Decode)?;
            pool.insert_loaded_reverse_pid(2, lm_hash.0, pid);
        }

        let owner_leaf = guard_owner(1, &lm_hash.0);
        if let Some(gf_blob) = stmt_read
            .query_row(
                params![
                    owner_leaf.as_slice(),
                    SLOT_LEAF_OR_GUARD,
                    ENTRY_KEY_GUARD_FLOW
                ],
                |r| r.get::<_, Vec<u8>>(0),
            )
            .optional()?
        {
            let snap = decode_guard_flow_snapshot(&gf_blob).map_err(StoreError::Decode)?;
            pool.insert_loaded_guard_flow(1, lm_hash.0, snap.into_plan());
            loaded += 1;
        }
    }

    let owner_ir = guard_owner(2, &ir_hash.0);
    if let Some(gf_blob) = stmt_read
        .query_row(
            params![
                owner_ir.as_slice(),
                SLOT_LEAF_OR_GUARD,
                ENTRY_KEY_GUARD_FLOW
            ],
            |r| r.get::<_, Vec<u8>>(0),
        )
        .optional()?
    {
        let snap = decode_guard_flow_snapshot(&gf_blob).map_err(StoreError::Decode)?;
        pool.insert_loaded_guard_flow(2, ir_hash.0, snap.into_plan());
        loaded += 1;
    }

    Ok(loaded)
}

pub(crate) fn load_all_slot80(
    conn: &rusqlite::Connection,
    pool: &mut Pool,
) -> Result<usize, StoreError> {
    let mut loaded = 0usize;
    let mut stmt = conn.prepare(
        "SELECT owner, entry_key, value FROM d0_entries WHERE slot = ?1 ORDER BY updated_at DESC",
    )?;
    let mut rows = stmt.query([SLOT_LEAF_OR_GUARD])?;
    while let Some(row) = rows.next()? {
        let owner = row.get_ref(0)?.as_blob()?;
        let key = row.get_ref(1)?.as_blob()?;
        let val = row.get_ref(2)?.as_blob()?;
        if key == ENTRY_KEY_LEAF_MATRIX && owner.len() == 16 {
            let mut h = [0u8; 16];
            h.copy_from_slice(owner);
            let lm = decode_leaf_matrix(val).map_err(StoreError::Decode)?;
            if Pool::leaf_matrix_bytes(&lm) > pool.remaining_cache_bytes() {
                break;
            }
            pool.insert_loaded_leaf_matrix(IrHash(h), lm);
            loaded += 1;
        } else if key == ENTRY_KEY_GUARD_FLOW && owner.len() == 17 {
            let mut h = [0u8; 16];
            h.copy_from_slice(&owner[1..17]);
            let snap = decode_guard_flow_snapshot(val).map_err(StoreError::Decode)?;
            let plan = snap.into_plan();
            if plan.approx_bytes() > pool.remaining_cache_bytes() {
                break;
            }
            pool.insert_loaded_guard_flow(owner[0], h, plan);
            loaded += 1;
        }
    }
    Ok(loaded)
}

impl DiskStore {
    /// Persist a single `first_zero` fact (`slot=6`) incrementally if new or changed.
    pub fn put_first_zero_fact(
        &mut self,
        owner: &[u8; 16],
        mask: &MaskKey,
        stop_var: usize,
        result: &StopResult,
    ) -> Result<DeltaSaveStats, StoreError> {
        self.refresh_trackers()?;
        let val = encode_stop_result(result);
        let cache_key = (*owner, mask.clone(), stop_var);
        let key = encode_first_zero_key(mask, stop_var);

        if let Some(prev) = self.tracker.get_mut().known_first_zero.get(&cache_key) {
            if prev == &val {
                return Ok(DeltaSaveStats::default());
            }
        } else {
            let disk_val: Option<Vec<u8>> = self
                .conn
                .query_row(
                    "SELECT value FROM d0_entries WHERE owner = ?1 AND slot = ?2 AND entry_key = ?3",
                    params![owner.as_slice(), SLOT_FIRST_ZERO, key.as_slice()],
                    |r| r.get(0),
                )
                .optional()?;
            if let Some(existing) = disk_val {
                let identical = existing == val;
                self.tracker
                    .get_mut()
                    .known_first_zero
                    .insert(cache_key.clone(), existing);
                if identical {
                    return Ok(DeltaSaveStats::default());
                }
            }
        }

        let now = unix_now();
        self.conn.execute(
            "INSERT INTO d0_entries (owner, slot, entry_key, value, updated_at)
             VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(owner, slot, entry_key) DO UPDATE SET
                 value = excluded.value,
                 updated_at = excluded.updated_at",
            params![
                owner.as_slice(),
                SLOT_FIRST_ZERO,
                key.as_slice(),
                val.as_slice(),
                now
            ],
        )?;
        self.payload_tracker.get_mut().invalidate();
        self.tracker
            .get_mut()
            .known_first_zero
            .insert(cache_key, val.clone());
        Ok(DeltaSaveStats {
            total_rows: 1,
            d0_entry_rows: 1,
            written_bytes: key.len() + val.len(),
        })
    }

    /// Look up a persisted `first_zero` fact (`slot=6`).
    pub fn get_first_zero_fact(
        &self,
        owner: &[u8; 16],
        mask: &MaskKey,
        stop_var: usize,
    ) -> Result<Option<StopResult>, StoreError> {
        let key = encode_first_zero_key(mask, stop_var);
        let val: Option<Vec<u8>> = self
            .conn
            .query_row(
                "SELECT value FROM d0_entries WHERE owner = ?1 AND slot = ?2 AND entry_key = ?3",
                params![owner.as_slice(), SLOT_FIRST_ZERO, key.as_slice()],
                |r| r.get(0),
            )
            .optional()?;
        match val {
            Some(vb) => Ok(Some(decode_stop_result(&vb).map_err(StoreError::Decode)?)),
            None => Ok(None),
        }
    }

    /// Load all persisted `first_zero` facts (`slot=6`) for `owner`.
    pub fn load_first_zero_facts(
        &self,
        owner: &[u8; 16],
    ) -> Result<Vec<(MaskKey, usize, StopResult)>, StoreError> {
        let mut stmt = self
            .conn
            .prepare("SELECT entry_key, value FROM d0_entries WHERE owner = ?1 AND slot = ?2")?;
        let mut rows = stmt.query(params![owner.as_slice(), SLOT_FIRST_ZERO])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            let kb = row.get_ref(0)?.as_blob()?;
            let vb = row.get_ref(1)?.as_blob()?;
            let (mask, sv) = decode_first_zero_key(kb).map_err(StoreError::Decode)?;
            let res = decode_stop_result(vb).map_err(StoreError::Decode)?;
            out.push((mask, sv, res));
        }
        Ok(out)
    }

    /// Persist a canonical `LeafMatrix` ROBDD into `d0_entries` (`slot=80`).
    pub fn save_leaf_matrix(
        &mut self,
        ir_hash: &IrHash,
        lm: &LeafMatrix,
    ) -> Result<DeltaSaveStats, StoreError> {
        let val = encode_leaf_matrix(lm);
        self.upsert_slot80(&ir_hash.0, ENTRY_KEY_LEAF_MATRIX, &val)
    }

    /// Load a persisted `LeafMatrix` ROBDD from `d0_entries` (`slot=80`).
    pub fn load_leaf_matrix(&self, ir_hash: &IrHash) -> Result<Option<LeafMatrix>, StoreError> {
        let Some(vb) = self.read_slot80(&ir_hash.0, ENTRY_KEY_LEAF_MATRIX)? else {
            return Ok(None);
        };
        Ok(Some(decode_leaf_matrix(&vb).map_err(StoreError::Decode)?))
    }

    /// Persist a `GuardFlowPlan` snapshot into `d0_entries` (`slot=80`, keyed by `IrHash`).
    pub fn save_guard_flow_snapshot(
        &mut self,
        ir_hash: &IrHash,
        plan: &GuardFlowPlan,
    ) -> Result<DeltaSaveStats, StoreError> {
        self.save_guard_flow_by_key(2, &ir_hash.0, plan)
    }

    /// Load a persisted `GuardFlowPlan` snapshot from `d0_entries` (`slot=80`, keyed by `IrHash`).
    pub fn load_guard_flow_snapshot(
        &self,
        ir_hash: &IrHash,
    ) -> Result<Option<GuardFlowPlan>, StoreError> {
        self.load_guard_flow_by_key(2, &ir_hash.0)
    }

    /// Persist a `GuardFlowPlan` snapshot into `d0_entries` (`slot=80`) keyed by `(kind_tag || hash16)`.
    pub fn save_guard_flow_by_key(
        &mut self,
        kind: u8,
        hash: &[u8; 16],
        plan: &GuardFlowPlan,
    ) -> Result<DeltaSaveStats, StoreError> {
        let snap = GuardFlowSnapshot::from_plan(plan);
        let val = encode_guard_flow_snapshot(&snap);
        let owner = guard_owner(kind, hash);
        self.upsert_slot80(&owner, ENTRY_KEY_GUARD_FLOW, &val)
    }

    /// Load a `GuardFlowPlan` snapshot from `d0_entries` (`slot=80`) keyed by `(kind_tag || hash16)`.
    pub fn load_guard_flow_by_key(
        &self,
        kind: u8,
        hash: &[u8; 16],
    ) -> Result<Option<GuardFlowPlan>, StoreError> {
        let owner = guard_owner(kind, hash);
        let Some(vb) = self.read_slot80(&owner, ENTRY_KEY_GUARD_FLOW)? else {
            return Ok(None);
        };
        let snap = decode_guard_flow_snapshot(&vb).map_err(StoreError::Decode)?;
        Ok(Some(snap.into_plan()))
    }

    fn upsert_slot80(
        &mut self,
        owner: &[u8],
        entry_key: &[u8],
        val: &[u8],
    ) -> Result<DeltaSaveStats, StoreError> {
        let changed = self
            .conn
            .prepare_cached(
                "INSERT INTO d0_entries (owner, slot, entry_key, value, updated_at)
                 VALUES (?1, ?2, ?3, ?4, ?5)
                 ON CONFLICT(owner, slot, entry_key) DO UPDATE SET
                     value = excluded.value,
                     updated_at = excluded.updated_at
                 WHERE d0_entries.value <> excluded.value",
            )?
            .execute(params![
                owner,
                SLOT_LEAF_OR_GUARD,
                entry_key,
                val,
                unix_now()
            ])?;
        if changed == 0 {
            return Ok(DeltaSaveStats::default());
        }
        self.payload_tracker.get_mut().invalidate();
        Ok(DeltaSaveStats {
            total_rows: 1,
            d0_entry_rows: 1,
            written_bytes: entry_key.len() + val.len(),
        })
    }

    fn read_slot80(&self, owner: &[u8], entry_key: &[u8]) -> Result<Option<Vec<u8>>, StoreError> {
        let val: Option<Vec<u8>> = self
            .conn
            .query_row(
                "SELECT value FROM d0_entries WHERE owner = ?1 AND slot = ?2 AND entry_key = ?3",
                params![owner, SLOT_LEAF_OR_GUARD, entry_key],
                |r| r.get(0),
            )
            .optional()?;
        Ok(val)
    }

    /// Count rows currently stored in `d0_entries` (optionally filtered by `slot`).
    pub fn d0_entry_count(&self, slot: Option<i64>) -> Result<usize, StoreError> {
        let count: i64 = match slot {
            Some(s) => self.conn.query_row(
                "SELECT COUNT(*) FROM d0_entries WHERE slot = ?1",
                [s],
                |r| r.get(0),
            )?,
            None => self
                .conn
                .query_row("SELECT COUNT(*) FROM d0_entries", [], |r| r.get(0))?,
        };
        Ok(count.max(0) as usize)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardFlowSnapshot {
    pub width: usize,
    pub ops: Vec<CompactOp>,
    pub relevant_mask: MaskKey,
    pub faces: Vec<(MaskKey, NatMatrix)>,
    pub transitions: Vec<(MaskKey, MaskKey, NatMatrix)>,
    pub cycles: Vec<(MaskKey, usize, NatMatrix)>,
}

impl GuardFlowSnapshot {
    #[must_use]
    pub fn from_plan(plan: &GuardFlowPlan) -> Self {
        let mut faces: Vec<_> = plan
            .faces
            .iter()
            .map(|(k, v)| (k.clone(), (**v).clone()))
            .collect();
        faces.sort_by(|a, b| a.0.cmp(&b.0));
        let mut transitions: Vec<_> = plan
            .transitions
            .iter()
            .map(|(k, (nk, v))| (k.clone(), nk.clone(), (**v).clone()))
            .collect();
        transitions.sort_by(|a, b| a.0.cmp(&b.0));
        let mut cycles: Vec<_> = plan
            .cycles
            .iter()
            .map(|(k, (len, v))| (k.clone(), *len, (**v).clone()))
            .collect();
        cycles.sort_by(|a, b| a.0.cmp(&b.0));
        Self {
            width: plan.width,
            ops: plan.ops.clone(),
            relevant_mask: plan.relevant_mask.clone(),
            faces,
            transitions,
            cycles,
        }
    }

    #[must_use]
    pub fn into_plan(self) -> GuardFlowPlan {
        let mut plan = GuardFlowPlan::new(self.ops, self.width);
        plan.relevant_mask = self.relevant_mask;
        for (k, m) in self.faces {
            plan.faces.insert(k, Arc::new(m));
        }
        for (k, nk, m) in self.transitions {
            plan.transitions.insert(k, (nk, Arc::new(m)));
        }
        for (k, len, m) in self.cycles {
            plan.cycles.insert(k, (len, Arc::new(m)));
        }
        plan
    }
}

#[must_use]
pub fn encode_guard_flow_snapshot(snap: &GuardFlowSnapshot) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_u8(1);
    w.write_uleb(snap.width as u64);
    write_ops(&mut w, &snap.ops);
    write_mask(&mut w, &snap.relevant_mask);
    w.write_uleb(snap.faces.len() as u64);
    for (k, m) in &snap.faces {
        write_mask(&mut w, k);
        write_encoded_mat(&mut w, m);
    }
    w.write_uleb(snap.transitions.len() as u64);
    for (k, nk, m) in &snap.transitions {
        write_mask(&mut w, k);
        write_mask(&mut w, nk);
        write_encoded_mat(&mut w, m);
    }
    w.write_uleb(snap.cycles.len() as u64);
    for (k, len, m) in &snap.cycles {
        write_mask(&mut w, k);
        w.write_uleb(*len as u64);
        write_encoded_mat(&mut w, m);
    }
    w.buf
}

pub fn decode_guard_flow_snapshot(data: &[u8]) -> Result<GuardFlowSnapshot, String> {
    let mut r = BinReader::new(data);
    if r.read_u8()? != 1 {
        return Err("expected GuardFlowSnapshot slot=80 tag 1".into());
    }
    let width = usize::try_from(r.read_uleb()?).map_err(|_| "width overflow".to_string())?;
    let ops = read_ops(&mut r)?;
    let relevant_mask = read_mask(&mut r)?;

    let nfaces = usize::try_from(r.read_uleb()?).map_err(|_| "faces len overflow".to_string())?;
    let mut faces = Vec::with_capacity(nfaces);
    for _ in 0..nfaces {
        faces.push((read_mask(&mut r)?, read_encoded_mat(&mut r, width)?));
    }

    let ntrans =
        usize::try_from(r.read_uleb()?).map_err(|_| "transitions len overflow".to_string())?;
    let mut transitions = Vec::with_capacity(ntrans);
    for _ in 0..ntrans {
        transitions.push((
            read_mask(&mut r)?,
            read_mask(&mut r)?,
            read_encoded_mat(&mut r, width)?,
        ));
    }

    let ncyc = usize::try_from(r.read_uleb()?).map_err(|_| "cycles len overflow".to_string())?;
    let mut cycles = Vec::with_capacity(ncyc);
    for _ in 0..ncyc {
        cycles.push((
            read_mask(&mut r)?,
            usize::try_from(r.read_uleb()?).map_err(|_| "cycle len overflow".to_string())?,
            read_encoded_mat(&mut r, width)?,
        ));
    }
    r.finish_eof()?;

    Ok(GuardFlowSnapshot {
        width,
        ops,
        relevant_mask,
        faces,
        transitions,
        cycles,
    })
}

#[cfg(test)]
mod tests {
    use blind_bigint::Nat;
    use blind_core::d0::NatMatrix;

    use crate::codec_bin::{decode_matrix, encode_matrix};

    #[test]
    fn canonical_matrix_codecs_0_to_8_roundtrip_and_strict_validation() {
        let zero = NatMatrix::zeros(3, 3);
        let id = NatMatrix::identity(3);
        let bitset = NatMatrix::from_dense(2, 2, vec![Nat::ONE, Nat::ONE, Nat::ZERO, Nat::ONE]);
        let u8_mat = NatMatrix::from_dense(
            2,
            2,
            vec![Nat::from_u64(2), Nat::from_u64(250), Nat::ONE, Nat::ZERO],
        );
        let u16_mat = NatMatrix::from_dense(
            2,
            2,
            vec![
                Nat::from_u64(300),
                Nat::from_u64(60_000),
                Nat::ONE,
                Nat::ZERO,
            ],
        );
        let u32_mat = NatMatrix::from_dense(
            2,
            2,
            vec![Nat::from_u64(70_000), Nat::from_u64(1), Nat::ONE, Nat::ZERO],
        );
        let u64_mat = NatMatrix::from_dense(
            2,
            2,
            vec![
                Nat::from_u64(5_000_000_000),
                Nat::from_u64(1),
                Nat::ONE,
                Nat::ZERO,
            ],
        );
        let big = Nat::from_decimal_str("123456789012345678901234567890").unwrap();
        let big_mat = NatMatrix::from_dense(2, 2, vec![big, Nat::from_u64(1), Nat::ONE, Nat::ZERO]);
        let mut sparse_vals = vec![Nat::ZERO; 64];
        sparse_vals[5] = Nat::from_u64(42);
        let sparse_mat = NatMatrix::from_dense(8, 8, sparse_vals);

        for (expected_codec, mat) in [
            (0u8, &zero),
            (1, &id),
            (2, &bitset),
            (3, &u8_mat),
            (4, &u16_mat),
            (5, &u32_mat),
            (6, &u64_mat),
            (7, &big_mat),
            (8, &sparse_mat),
        ] {
            let (codec, data) = encode_matrix(mat);
            assert_eq!(codec, expected_codec);
            assert_eq!(
                &decode_matrix(mat.rows, mat.cols, codec, &data).unwrap(),
                mat
            );
        }

        assert!(decode_matrix(2, 2, 0, &[0]).is_err());
        assert!(decode_matrix(0, 0, 1, &[]).is_err());
        assert!(decode_matrix(2, 2, 2, &[0b1111_0000]).is_err());
        assert!(decode_matrix(2, 2, 3, &[0, 1, 1, 0]).is_err());
        assert!(decode_matrix(2, 2, 4, &[2, 0, 0, 0, 0, 0, 0, 0]).is_err());
        assert!(decode_matrix(2, 2, 8, &[0]).is_err());
    }
}
