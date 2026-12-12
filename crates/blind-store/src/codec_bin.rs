use blind_bigint::Nat;
use blind_core::d0::{
    LeafMatrix, LeafMatrixHash, LeafNode, MaskKey, MatrixHash, NatMatrix, SupportGraph,
    SupportHash, SupportMatrix, SupportNode,
};
use blind_core::hierarchy::summary::ChildSummary;
use blind_core::StopResult;
use blind_ir::{
    CompactOp, Hasher128, IrHash, L0Topology, PortSignature, RegionIr, RegionItem, ResourceLoopKind,
};
use rustc_hash::FxHashMap;
use std::sync::Arc;

pub use crate::entries::{
    decode_guard_flow_snapshot, encode_guard_flow_snapshot, GuardFlowSnapshot,
};

#[derive(Debug)]
pub struct BinWriter {
    pub buf: Vec<u8>,
}

impl Default for BinWriter {
    fn default() -> Self {
        Self::new()
    }
}

impl BinWriter {
    #[must_use]
    pub fn new() -> Self {
        Self { buf: Vec::new() }
    }

    pub fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn write_uleb(&mut self, mut v: u64) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            self.buf.push(b);
            if v == 0 {
                break;
            }
        }
    }

    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.write_uleb(bytes.len() as u64);
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_nat(&mut self, n: &Nat) {
        let le = n.to_le_bytes();
        self.write_bytes(&le);
    }
}

pub struct BinReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    #[must_use]
    pub const fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    pub fn finish_eof(&self) -> Result<(), String> {
        if self.pos != self.data.len() {
            return Err("trailing bytes in binary payload".into());
        }
        Ok(())
    }

    pub fn read_u8(&mut self) -> Result<u8, String> {
        if self.pos >= self.data.len() {
            return Err("unexpected EOF".into());
        }
        let b = self.data[self.pos];
        self.pos += 1;
        Ok(b)
    }

    pub fn read_uleb(&mut self) -> Result<u64, String> {
        let mut out = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            if shift >= 64 || (shift == 63 && b > 1) {
                return Err("ULEB128 overflow".into());
            }
            if shift > 0 && b == 0 {
                return Err("non-canonical ULEB128".into());
            }
            out |= u64::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(out);
            }
            shift += 7;
        }
    }

    pub fn read_exact(&mut self, len: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| "length overflow".to_string())?;
        if end > self.data.len() {
            return Err("unexpected EOF".into());
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    pub fn read_bytes(&mut self) -> Result<&'a [u8], String> {
        let len = usize::try_from(self.read_uleb()?).map_err(|_| "length overflow".to_string())?;
        self.read_exact(len)
    }

    pub fn read_nat(&mut self) -> Result<Nat, String> {
        let b = self.read_bytes()?;
        if b.last() == Some(&0) {
            return Err("non-canonical Nat LE bytes".into());
        }
        Ok(Nat::from_le_bytes(b))
    }
}

/// Encode `NatMatrix` choosing compact canonical codec:
/// `0=zero, 1=id, 2=bitset, 3=u8, 4=u16, 5=u32, 6=u64, 7=bigint, 8=sparse`.
pub fn encode_matrix(m: &NatMatrix) -> (u8, Vec<u8>) {
    if m.is_zero() {
        return (0, Vec::new());
    }
    if m.is_identity() {
        return (1, Vec::new());
    }
    let total = m.data.len();
    let nnz = m.data.iter().filter(|v| !v.is_zero()).count();

    let (dense_codec, dense_buf) = encode_matrix_dense(m);

    if nnz * 2 < total {
        let mut w = BinWriter::new();
        w.write_uleb(nnz as u64);
        let mut prev = 0usize;
        for (i, v) in m.data.iter().enumerate() {
            if !v.is_zero() {
                w.write_uleb((i - prev) as u64);
                prev = i;
                w.write_nat(v);
            }
        }
        if w.buf.len() < dense_buf.len() {
            return (8, w.buf);
        }
    }

    (dense_codec, dense_buf)
}

fn encode_matrix_dense(m: &NatMatrix) -> (u8, Vec<u8>) {
    let max_u64 = m
        .data
        .iter()
        .try_fold(0u64, |acc, v| v.to_u64().map(|x| acc.max(x)));
    let write_le_chunks = |width: usize| {
        let mut buf = Vec::with_capacity(m.data.len() * width);
        for v in &m.data {
            buf.extend_from_slice(&v.to_u64().unwrap().to_le_bytes()[..width]);
        }
        buf
    };
    match max_u64 {
        Some(max) if max <= 1 => {
            let mut bits = vec![0u8; m.data.len().div_ceil(8)];
            for (i, v) in m.data.iter().enumerate() {
                if v.is_one() {
                    bits[i / 8] |= 1 << (i % 8);
                }
            }
            (2, bits)
        }
        Some(max) if max <= u64::from(u8::MAX) => (3, write_le_chunks(1)),
        Some(max) if max <= u64::from(u16::MAX) => (4, write_le_chunks(2)),
        Some(max) if max <= u64::from(u32::MAX) => (5, write_le_chunks(4)),
        Some(_) => (6, write_le_chunks(8)),
        None => {
            let mut w = BinWriter::new();
            for v in &m.data {
                w.write_nat(v);
            }
            (7, w.buf)
        }
    }
}

/// Strictly validate and decode canonical v4 matrix codecs `0..=8`.
pub fn decode_matrix(
    rows: usize,
    cols: usize,
    codec: u8,
    data: &[u8],
) -> Result<NatMatrix, String> {
    let total = rows
        .checked_mul(cols)
        .ok_or_else(|| "matrix dimensions overflow".to_string())?;
    match codec {
        0 => {
            if !data.is_empty() {
                return Err("non-empty zero matrix payload".into());
            }
            return Ok(NatMatrix::zeros(rows, cols));
        }
        1 => {
            if rows != cols || rows == 0 || !data.is_empty() {
                return Err("invalid identity matrix encoding".into());
            }
            return Ok(NatMatrix::identity(rows));
        }
        _ if total == 0 => return Err("empty matrix must use zero codec".into()),
        _ => {}
    }

    let vals = match codec {
        2 => decode_bitset_strict(total, data)?,
        3 => decode_fixed_int_strict(total, data, 1, 1)?,
        4 => decode_fixed_int_strict(total, data, 2, u64::from(u8::MAX))?,
        5 => decode_fixed_int_strict(total, data, 4, u64::from(u16::MAX))?,
        6 => decode_fixed_int_strict(total, data, 8, u64::from(u32::MAX))?,
        7 => decode_bigint_strict(total, data)?,
        8 => decode_sparse_strict(total, data)?,
        other => return Err(format!("unknown matrix codec {other}")),
    };

    let mat = NatMatrix::from_dense(rows, cols, vals);
    if mat.is_zero() || mat.is_identity() {
        return Err("non-canonical zero/identity matrix encoding".into());
    }
    Ok(mat)
}

fn decode_bitset_strict(total: usize, data: &[u8]) -> Result<Vec<Nat>, String> {
    let expected = total.div_ceil(8);
    if data.len() != expected {
        return Err("invalid bitset matrix length".into());
    }
    let rem = total % 8;
    if rem != 0 && (data[expected - 1] >> rem) != 0 {
        return Err("non-zero padding bits in bitset matrix".into());
    }
    let mut v = vec![Nat::ZERO; total];
    for (i, slot) in v.iter_mut().enumerate() {
        if ((data[i / 8] >> (i % 8)) & 1) == 1 {
            *slot = Nat::ONE;
        }
    }
    Ok(v)
}

fn decode_fixed_int_strict(
    total: usize,
    data: &[u8],
    byte_width: usize,
    min_exclusive: u64,
) -> Result<Vec<Nat>, String> {
    if data.len() != total * byte_width {
        return Err(format!("invalid u{} matrix length", byte_width * 8));
    }
    let mut has_wide = false;
    let mut v = Vec::with_capacity(total);
    for chunk in data.chunks_exact(byte_width) {
        let mut buf = [0u8; 8];
        buf[..byte_width].copy_from_slice(chunk);
        let val = u64::from_le_bytes(buf);
        has_wide |= val > min_exclusive;
        v.push(Nat::from_u64(val));
    }
    if !has_wide {
        return Err(format!(
            "non-canonical u{} matrix (fits in narrower codec)",
            byte_width * 8
        ));
    }
    Ok(v)
}

fn decode_bigint_strict(total: usize, data: &[u8]) -> Result<Vec<Nat>, String> {
    let mut r = BinReader::new(data);
    let mut v = Vec::with_capacity(total);
    let mut has_big = false;
    for _ in 0..total {
        let n = r.read_nat()?;
        has_big |= n.to_u64().is_none();
        v.push(n);
    }
    r.finish_eof()?;
    if !has_big {
        return Err("non-canonical bigint matrix (fits in u64)".into());
    }
    Ok(v)
}

fn decode_sparse_strict(total: usize, data: &[u8]) -> Result<Vec<Nat>, String> {
    let mut r = BinReader::new(data);
    let nnz = usize::try_from(r.read_uleb()?).map_err(|_| "nnz overflow".to_string())?;
    if nnz == 0 || nnz > total {
        return Err("non-canonical sparse matrix nnz".into());
    }
    let mut v = vec![Nat::ZERO; total];
    let mut idx = 0usize;
    for k in 0..nnz {
        let gap = usize::try_from(r.read_uleb()?).map_err(|_| "gap overflow".to_string())?;
        if k > 0 && gap == 0 {
            return Err("duplicate index in sparse matrix".into());
        }
        idx = idx
            .checked_add(gap)
            .ok_or_else(|| "sparse index overflow".to_string())?;
        if idx >= total {
            return Err("sparse matrix index out of bounds".into());
        }
        let val = r.read_nat()?;
        if val.is_zero() {
            return Err("zero entry in sparse matrix".into());
        }
        v[idx] = val;
    }
    r.finish_eof()?;
    Ok(v)
}

pub(crate) fn write_mask(w: &mut BinWriter, m: &MaskKey) {
    w.write_uleb(m.words.len() as u64);
    for &word in &m.words {
        w.write_uleb(word);
    }
}

pub(crate) fn read_mask(r: &mut BinReader<'_>) -> Result<MaskKey, String> {
    let len = usize::try_from(r.read_uleb()?).map_err(|_| "mask len overflow".to_string())?;
    if len == 0 || len > 16_384 {
        return Err("invalid mask word count".into());
    }
    let mut words = smallvec::SmallVec::with_capacity(len);
    for _ in 0..len {
        words.push(r.read_uleb()?);
    }
    Ok(MaskKey { words })
}

#[must_use]
pub fn encode_mask(m: &MaskKey) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_mask(&mut w, m);
    w.buf
}

pub fn decode_mask(data: &[u8]) -> Result<MaskKey, String> {
    let mut r = BinReader::new(data);
    let m = read_mask(&mut r)?;
    r.finish_eof()?;
    Ok(m)
}

#[must_use]
pub fn encode_orbit_node(node: &SupportNode) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_mask(&mut w, &node.next);
    w.write_uleb(node.dist_to_cycle as u64);
    w.write_uleb(node.cycle_id as u64);
    w.write_uleb(node.cycle_offset as u64);
    w.buf
}

pub fn decode_orbit_node(data: &[u8]) -> Result<SupportNode, String> {
    let mut r = BinReader::new(data);
    let next = read_mask(&mut r)?;
    let dist_to_cycle = r.read_uleb()? as usize;
    let cycle_id = r.read_uleb()? as usize;
    let cycle_offset = r.read_uleb()? as usize;
    r.finish_eof()?;
    Ok(SupportNode {
        next,
        dist_to_cycle,
        cycle_id,
        cycle_offset,
    })
}

#[must_use]
pub fn encode_first_zero_key(mask: &MaskKey, stop_var: usize) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_mask(&mut w, mask);
    w.write_uleb(stop_var as u64);
    w.buf
}

pub fn decode_first_zero_key(data: &[u8]) -> Result<(MaskKey, usize), String> {
    let mut r = BinReader::new(data);
    let mask = read_mask(&mut r)?;
    let stop_var = usize::try_from(r.read_uleb()?).map_err(|_| "stop_var overflow".to_string())?;
    r.finish_eof()?;
    Ok((mask, stop_var))
}

#[must_use]
pub fn encode_stop_result(res: &StopResult) -> Vec<u8> {
    let mut w = BinWriter::new();
    match res {
        StopResult::Never => w.write_u8(0),
        StopResult::Found(t) => {
            w.write_u8(1);
            w.write_nat(t);
        }
        StopResult::UpTo(t) => {
            w.write_u8(2);
            w.write_nat(t);
        }
    }
    w.buf
}

pub fn decode_stop_result(data: &[u8]) -> Result<StopResult, String> {
    let mut r = BinReader::new(data);
    let out = match r.read_u8()? {
        0 => StopResult::Never,
        1 => StopResult::Found(r.read_nat()?),
        2 => StopResult::UpTo(r.read_nat()?),
        other => return Err(format!("unknown StopResult tag {other}")),
    };
    r.finish_eof()?;
    Ok(out)
}

pub(crate) fn write_encoded_mat(w: &mut BinWriter, mat: &NatMatrix) {
    let (codec, data) = encode_matrix(mat);
    w.write_u8(codec);
    w.write_bytes(&data);
}

pub(crate) fn read_encoded_mat(r: &mut BinReader<'_>, width: usize) -> Result<NatMatrix, String> {
    let codec = r.read_u8()?;
    let mdata = r.read_bytes()?;
    decode_matrix(width, width, codec, mdata)
}

#[must_use]
pub fn encode_leaf_matrix(lm: &LeafMatrix) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_u8(0);
    w.write_uleb(lm.width as u64);
    w.write_uleb(lm.root as u64);
    w.write_uleb(lm.nodes.len() as u64);
    for node in &lm.nodes {
        match node {
            LeafNode::Leaf { mat, .. } => {
                w.write_u8(0);
                write_encoded_mat(&mut w, mat);
            }
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } => {
                w.write_u8(1);
                w.write_uleb(u64::from(*var));
                w.write_uleb(*if_zero as u64);
                w.write_uleb(*if_pos as u64);
            }
        }
    }
    w.buf
}

pub fn decode_leaf_matrix(data: &[u8]) -> Result<LeafMatrix, String> {
    let mut r = BinReader::new(data);
    if r.read_u8()? != 0 {
        return Err("expected LeafMatrix slot=80 tag 0".into());
    }
    let width = usize::try_from(r.read_uleb()?).map_err(|_| "width overflow".to_string())?;
    let root = usize::try_from(r.read_uleb()?).map_err(|_| "root overflow".to_string())?;
    let n_nodes = usize::try_from(r.read_uleb()?).map_err(|_| "nodes len overflow".to_string())?;
    if n_nodes == 0 || root >= n_nodes {
        return Err("invalid LeafMatrix root or node count".into());
    }
    let mut nodes = Vec::with_capacity(n_nodes);
    for idx in 0..n_nodes {
        match r.read_u8()? {
            0 => {
                let mat = read_encoded_mat(&mut r, width)?;
                nodes.push(LeafNode::Leaf {
                    mat_hash: mat.hash,
                    mat,
                });
            }
            1 => {
                let var =
                    u32::try_from(r.read_uleb()?).map_err(|_| "branch var overflow".to_string())?;
                let if_zero =
                    usize::try_from(r.read_uleb()?).map_err(|_| "if_zero overflow".to_string())?;
                let if_pos =
                    usize::try_from(r.read_uleb()?).map_err(|_| "if_pos overflow".to_string())?;
                if (var as usize) >= width || if_zero >= idx || if_pos >= idx || if_zero == if_pos {
                    return Err("non-canonical LeafMatrix branch".into());
                }
                nodes.push(LeafNode::Branch {
                    var,
                    if_zero,
                    if_pos,
                });
            }
            other => return Err(format!("unknown LeafNode tag {other}")),
        }
    }
    r.finish_eof()?;

    let mut h = Hasher128::new();
    h.write_u64(width as u64);
    h.write_u64(root as u64);
    h.write_u64(nodes.len() as u64);
    for node in &nodes {
        match node {
            LeafNode::Leaf { mat_hash, .. } => {
                h.write_u8(0);
                h.write_bytes(&mat_hash.0);
            }
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } => {
                h.write_u8(1);
                h.write_u32(*var);
                h.write_u64(*if_zero as u64);
                h.write_u64(*if_pos as u64);
            }
        }
    }
    Ok(LeafMatrix {
        width,
        root,
        nodes,
        hash: LeafMatrixHash(h.finish().0),
    })
}

/// Encode only the base `SupportMatrix` header (`0` cycles, `0` nodes) for `supports.orbits_blob`.
#[must_use]
pub fn encode_support_matrix(smat: &SupportMatrix) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_uleb(smat.width as u64);
    for mask in &smat.cols_reach {
        write_mask(&mut w, mask);
    }
    w.write_uleb(0);
    w.write_uleb(0);
    w.buf
}

pub fn encode_support(sg: &SupportGraph) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.write_uleb(sg.matrix.width as u64);
    for mask in &sg.matrix.cols_reach {
        write_mask(&mut w, mask);
    }
    w.write_uleb(sg.cycles.len() as u64);
    for cyc in &sg.cycles {
        w.write_uleb(cyc.len() as u64);
        for m in cyc {
            write_mask(&mut w, m);
        }
    }
    w.write_uleb(sg.nodes.len() as u64);
    for (k, node) in &sg.nodes {
        write_mask(&mut w, k);
        write_mask(&mut w, &node.next);
        w.write_uleb(node.dist_to_cycle as u64);
        w.write_uleb(node.cycle_id as u64);
        w.write_uleb(node.cycle_offset as u64);
    }
    w.buf
}

pub fn decode_support(expected_hash: SupportHash, data: &[u8]) -> Result<SupportGraph, String> {
    let mut r = BinReader::new(data);
    let width = r.read_uleb()? as usize;
    let mut cols_reach = Vec::with_capacity(width);
    for _ in 0..width {
        cols_reach.push(read_mask(&mut r)?);
    }
    let smat = SupportMatrix {
        width,
        cols_reach,
        hash: expected_hash,
    };
    let num_cycles = r.read_uleb()? as usize;
    let mut cycles = Vec::with_capacity(num_cycles);
    for _ in 0..num_cycles {
        let clen = r.read_uleb()? as usize;
        let mut cyc = Vec::with_capacity(clen);
        for _ in 0..clen {
            cyc.push(read_mask(&mut r)?);
        }
        cycles.push(cyc);
    }
    let num_nodes = r.read_uleb()? as usize;
    let mut nodes = FxHashMap::default();
    nodes.reserve(num_nodes);
    for _ in 0..num_nodes {
        let key = read_mask(&mut r)?;
        let next = read_mask(&mut r)?;
        let dist_to_cycle = r.read_uleb()? as usize;
        let cycle_id = r.read_uleb()? as usize;
        let cycle_offset = r.read_uleb()? as usize;
        nodes.insert(
            key,
            SupportNode {
                next,
                dist_to_cycle,
                cycle_id,
                cycle_offset,
            },
        );
    }
    let mut sg = SupportGraph::new(smat);
    sg.nodes = nodes;
    sg.cycles = cycles;
    Ok(sg)
}

pub(crate) fn write_ops(w: &mut BinWriter, ops: &[CompactOp]) {
    w.write_uleb(ops.len() as u64);
    for op in ops {
        w.write_u8(op.nsrc);
        w.write_u8(op.nguard);
        w.write_u8(op.ntarget);
        for &v in op.src_slice() {
            w.write_uleb(u64::from(v));
        }
        for &v in op.guard_slice() {
            w.write_uleb(u64::from(v));
        }
        for &v in op.target_slice() {
            w.write_uleb(u64::from(v));
        }
    }
}

pub(crate) fn read_ops(r: &mut BinReader<'_>) -> Result<Vec<CompactOp>, String> {
    let nops = usize::try_from(r.read_uleb()?).map_err(|_| "ops len overflow".to_string())?;
    let mut ops = Vec::with_capacity(nops);
    for _ in 0..nops {
        let nsrc = r.read_u8()?;
        let nguard = r.read_u8()?;
        let ntarget = r.read_u8()?;
        if nsrc > 2 || nguard > 2 || ntarget > 2 {
            return Err("invalid CompactOp arity".into());
        }
        let mut s = [0u32; 2];
        let mut g = [0u32; 2];
        let mut t = [0u32; 2];
        for slot in s.iter_mut().take(nsrc as usize) {
            *slot = r.read_uleb()? as u32;
        }
        for slot in g.iter_mut().take(nguard as usize) {
            *slot = r.read_uleb()? as u32;
        }
        for slot in t.iter_mut().take(ntarget as usize) {
            *slot = r.read_uleb()? as u32;
        }
        ops.push(CompactOp {
            sources: s,
            guards: g,
            targets: t,
            nsrc,
            nguard,
            ntarget,
        });
    }
    Ok(ops)
}

pub fn encode_region(region: &RegionIr) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_region_rec(&mut w, region);
    w.buf
}

fn write_region_rec(w: &mut BinWriter, region: &RegionIr) {
    w.buf.extend_from_slice(&region.ir_hash.0);
    w.write_uleb(region.width as u64);
    w.write_uleb(region.depth as u64);
    w.write_u8(
        u8::from(region.has_deltas)
            | (u8::from(region.has_guards) << 1)
            | (u8::from(region.has_calls) << 2),
    );
    for ids in [
        region.ports.reads(),
        region.ports.consumes(),
        region.ports.writes(),
        region.ports.write_only(),
    ] {
        w.write_uleb(ids.len() as u64);
        for v in ids {
            w.write_uleb(u64::from(v));
        }
    }

    w.write_uleb(region.items.len() as u64);
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                w.write_u8(0);
                write_ops(w, ops);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                w.write_u8(1);
                w.write_uleb(u64::from(*timer));
                w.write_u8(u8::from(guard.is_some()));
                if let Some(g) = *guard {
                    w.write_uleb(u64::from(g));
                }
                w.write_u8(u8::from(counter.is_some()));
                if let Some(c) = *counter {
                    w.write_uleb(u64::from(c));
                }
                write_u32_vec(w, local_to_parent);
                write_region_rec(w, child);
            }
        }
    }
}

pub(crate) fn write_u32_vec(w: &mut BinWriter, slice: &[u32]) {
    w.write_uleb(slice.len() as u64);
    for &v in slice {
        w.write_uleb(u64::from(v));
    }
}

pub(crate) fn read_u32_vec(r: &mut BinReader<'_>) -> Result<Vec<u32>, String> {
    let n = r.read_uleb()? as usize;
    let mut v = Vec::with_capacity(n);
    for _ in 0..n {
        v.push(r.read_uleb()? as u32);
    }
    Ok(v)
}

pub fn decode_region(data: &[u8]) -> Result<Arc<RegionIr>, String> {
    let mut r = BinReader::new(data);
    read_region_rec(&mut r)
}

fn read_ports(r: &mut BinReader<'_>, width: usize) -> Result<PortSignature, String> {
    // Canonical narrow lists are strictly ascending. Read directly into masks
    // and replay the four lists only for noncanonical legacy data.
    if width <= 64 {
        let start = r.pos;
        let mut masks = [0u64; 4];
        let mut canonical = true;
        'sets: for mask in &mut masks {
            for _ in 0..r.read_uleb()? {
                let v = r.read_uleb()?;
                if v >= 64 || *mask >= 1u64 << v {
                    canonical = false;
                    break 'sets;
                }
                *mask |= 1u64 << v;
            }
        }
        if canonical {
            let [reads, consumes, writes, write_only] = masks;
            return Ok(PortSignature::from_masks(
                reads, consumes, writes, write_only,
            ));
        }
        r.pos = start;
    }
    Ok(PortSignature::from_vecs(
        width,
        read_u32_vec(r)?,
        read_u32_vec(r)?,
        read_u32_vec(r)?,
        read_u32_vec(r)?,
    ))
}

fn read_region_rec(r: &mut BinReader<'_>) -> Result<Arc<RegionIr>, String> {
    let hb = r.read_exact(16)?;
    let mut ir_hash_bytes = [0u8; 16];
    ir_hash_bytes.copy_from_slice(hb);
    let ir_hash = IrHash(ir_hash_bytes);
    let width = r.read_uleb()? as usize;
    let depth = r.read_uleb()? as usize;
    let flags = r.read_u8()?;
    let has_deltas = (flags & 1) != 0;
    let has_guards = (flags & 2) != 0;
    let has_calls = (flags & 4) != 0;
    let ports = read_ports(r, width)?;

    let nitems = r.read_uleb()? as usize;
    let mut items = Vec::with_capacity(nitems);
    for _ in 0..nitems {
        let tag = r.read_u8()?;
        if tag == 0 {
            items.push(RegionItem::FlatBlock(read_ops(r)?));
        } else {
            let timer = r.read_uleb()? as u32;
            let guard = if r.read_u8()? != 0 {
                Some(r.read_uleb()? as u32)
            } else {
                None
            };
            let counter = if r.read_u8()? != 0 {
                Some(r.read_uleb()? as u32)
            } else {
                None
            };
            let local_to_parent = read_u32_vec(r)?;
            let child = read_region_rec(r)?;
            items.push(RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            });
        }
    }

    Ok(Arc::new(RegionIr {
        ir_hash,
        width,
        depth,
        has_deltas,
        has_guards,
        has_calls,
        items,
        ports,
    }))
}

pub fn encode_summary(summary: &ChildSummary) -> (u8, Vec<u8>) {
    let mut w = BinWriter::new();
    match summary {
        ChildSummary::PureD0 {
            mat_hash,
            support_hash,
            is_unipotent_order2,
        } => {
            w.buf.extend_from_slice(&mat_hash.0);
            w.buf.extend_from_slice(&support_hash.0);
            w.write_u8(u8::from(*is_unipotent_order2));
            (0, w.buf)
        }
        ChildSummary::General { topology } => {
            match topology {
                None => w.write_u8(0),
                Some(L0Topology::PureD0) => w.write_u8(1),
                Some(L0Topology::Nonrenewable) => w.write_u8(2),
                Some(L0Topology::FiniteSupply { finite_vars }) => {
                    w.write_u8(3);
                    write_u32_vec(&mut w, finite_vars);
                }
                Some(L0Topology::ResourceLoop {
                    kind,
                    finite_sources,
                }) => {
                    w.write_u8(4);
                    w.write_u8(match kind {
                        ResourceLoopKind::DeltaClosed => 0,
                        ResourceLoopKind::AutonomousD0 => 1,
                        ResourceLoopKind::Mixed => 2,
                    });
                    write_u32_vec(&mut w, finite_sources);
                }
                Some(L0Topology::GeneralL0) => w.write_u8(5),
            }
            (1, w.buf)
        }
    }
}

pub fn decode_summary(kind: u8, payload: &[u8]) -> Result<ChildSummary, String> {
    let mut r = BinReader::new(payload);
    if kind == 0 {
        let mut mh = [0u8; 16];
        mh.copy_from_slice(r.read_exact(16)?);
        let mut sh = [0u8; 16];
        sh.copy_from_slice(r.read_exact(16)?);
        let uni = r.read_u8()? != 0;
        Ok(ChildSummary::PureD0 {
            mat_hash: MatrixHash(mh),
            support_hash: SupportHash(sh),
            is_unipotent_order2: uni,
        })
    } else {
        let t = r.read_u8()?;
        let topo = match t {
            0 => None,
            1 => Some(L0Topology::PureD0),
            2 => Some(L0Topology::Nonrenewable),
            3 => Some(L0Topology::FiniteSupply {
                finite_vars: read_u32_vec(&mut r)?,
            }),
            4 => {
                let k = match r.read_u8()? {
                    0 => ResourceLoopKind::DeltaClosed,
                    1 => ResourceLoopKind::AutonomousD0,
                    _ => ResourceLoopKind::Mixed,
                };
                Some(L0Topology::ResourceLoop {
                    kind: k,
                    finite_sources: read_u32_vec(&mut r)?,
                })
            }
            _ => Some(L0Topology::GeneralL0),
        };
        Ok(ChildSummary::General { topology: topo })
    }
}
