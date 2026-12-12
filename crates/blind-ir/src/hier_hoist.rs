//! Cross-level `L1`/`L2`/`L3` Mazurkiewicz sibling fusion and loop-invariant child hoisting.
//! Zero-float, `wasm32`-clean port-signature dependency analyzer over `RegionIr`.

use serde::Serialize;
use smallvec::SmallVec;
use std::sync::Arc;

use crate::hash::Hasher128;
use crate::ir::{CompactOp, PortSignature, RegionIr, RegionItem};

type Ports = [u128; 3]; // [reads, consumes, writes]
type CallRef<'a> = (u32, Option<u32>, Option<u32>, &'a Arc<RegionIr>, &'a [u32]);

fn as_call(it: &RegionItem) -> Option<CallRef<'_>> {
    let RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    } = it
    else {
        return None;
    };
    Some((*timer, *guard, *counter, child, local_to_parent))
}

fn mk_call(t: u32, g: Option<u32>, c: Option<u32>, ch: Arc<RegionIr>, l: Vec<u32>) -> RegionItem {
    RegionItem::CallNode {
        timer: t,
        guard: g,
        counter: c,
        child: ch,
        local_to_parent: l,
    }
}

fn mvec(mut m: u128) -> Vec<u32> {
    let mut o = Vec::with_capacity(m.count_ones() as usize);
    while m != 0 {
        o.push(m.trailing_zeros());
        m &= m - 1;
    }
    o
}

fn mbits(s: impl Iterator<Item = u32>, map: Option<&[u32]>) -> u128 {
    s.fold(0u128, |m, v| m | (1 << map.map_or(v, |p| p[v as usize])))
}

fn map_m(mut m: u128, map: &[u32]) -> u128 {
    let mut o = 0u128;
    while m != 0 {
        o |= 1u128 << map[m.trailing_zeros() as usize];
        m &= m - 1;
    }
    o
}

fn op_ports(o: &CompactOp) -> Ports {
    let (s, g, t) = (
        mbits(o.src_slice().iter().copied(), None),
        mbits(o.guard_slice().iter().copied(), None),
        mbits(o.target_slice().iter().copied(), None),
    );
    [s | g, s, s | t]
}

fn item_ports(it: &RegionItem) -> Ports {
    match it {
        RegionItem::FlatBlock(ops) => ops.iter().fold([0; 3], |a, o| {
            let b = op_ports(o);
            [a[0] | b[0], a[1] | b[1], a[2] | b[2]]
        }),
        RegionItem::CallNode {
            timer: t,
            guard: g,
            counter: c,
            child: ch,
            local_to_parent: l,
        } => {
            let tb = 1u128 << *t;
            [
                tb | g.map_or(0, |x| 1 << x) | mbits(ch.ports.reads(), Some(l)),
                tb | mbits(ch.ports.consumes(), Some(l)),
                tb | c.map_or(0, |x| 1 << x) | mbits(ch.ports.writes(), Some(l)),
            ]
        }
    }
}

/// Exact Mazurkiewicz commutation: `(W_a n R_b)==0 && (W_b n R_a)==0 && (C_a n C_b)==0`.
const fn commutes(a: Ports, b: Ports) -> bool {
    (a[2] & b[0]) == 0 && (b[2] & a[0]) == 0 && (a[1] & b[1]) == 0
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum LevelTimerLaw {
    ReloadAfter { timer_root: u32, counter_root: u32 },
    ReloadBefore { timer_root: u32, counter_root: u32 },
    OneShot { timer_root: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum TripLaw {
    StaticChain(Vec<LevelTimerLaw>),
    ShadowTracked { acc_var: u32 },
}

#[derive(Debug, Clone, Serialize)]
pub struct HoistedBlock {
    pub source_depth: usize,
    pub call_path: Vec<usize>,
    pub local_to_root: Vec<u32>,
    pub trip_law: TripLaw,
    pub sub_hash: [u8; 16],
    #[serde(skip_serializing)]
    pub region: Arc<RegionIr>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HoistPlan {
    pub transformed: bool,
    pub hoisted_blocks: usize,
    pub fused_blocks: usize,
    pub original_width: usize,
    pub residual_width: usize,
    pub orig_hash: [u8; 16],
    pub hoisted: Vec<HoistedBlock>,
    #[serde(skip_serializing)]
    pub residual_region: Arc<RegionIr>,
}

fn build_region(width: usize, mut items: Vec<RegionItem>) -> Arc<RegionIr> {
    let depth = items
        .iter()
        .filter_map(|i| as_call(i).map(|x| x.3.depth + 1))
        .max()
        .unwrap_or(0);
    let (mut ps, mut hd, mut hg, mut hc, mut h) = ([0; 3], false, false, false, Hasher128::new());
    [width, depth, items.len()]
        .iter()
        .for_each(|&n| h.write_u64(n as u64));
    for it in &items {
        let q = item_ports(it);
        (ps[0], ps[1], ps[2]) = (ps[0] | q[0], ps[1] | q[1], ps[2] | q[2]);
        if let Some((t, g, c, ch, l)) = as_call(it) {
            (hc, hd, hg) = (true, hd | ch.has_deltas, hg | g.is_some() | ch.has_guards);
            h.write_u8(1);
            h.write_u32(t);
            for opt in [g, c] {
                h.write_u8(u8::from(opt.is_some()));
                if let Some(v) = opt {
                    h.write_u32(v);
                }
            }
            h.write_bytes(&ch.ir_hash.0);
            h.write_u64(l.len() as u64);
            l.iter().for_each(|&p| h.write_u32(p));
        } else if let RegionItem::FlatBlock(ops) = it {
            h.write_u8(0);
            h.write_u64(ops.len() as u64);
            for o in ops {
                (hd, hg) = (hd | o.is_delta(), hg | (o.nguard > 0));
                [o.nsrc, o.nguard, o.ntarget]
                    .iter()
                    .for_each(|&b| h.write_u8(b));
                [o.src_slice(), o.guard_slice(), o.target_slice()]
                    .into_iter()
                    .flatten()
                    .for_each(|&v| h.write_u32(v));
            }
        }
    }
    items.shrink_to_fit();
    let [r, c, w] = ps.map(|v| v as u64);
    let ports = if width <= 64 {
        PortSignature::from_masks(r, c, w, w & !r)
    } else {
        PortSignature::from_wide_words(&[[r, c, w], ps.map(|v| (v >> 64) as u64)])
    };
    Arc::new(RegionIr {
        ir_hash: h.finish(),
        width,
        depth,
        has_deltas: hd,
        has_guards: hg,
        has_calls: hc,
        items,
        ports,
    })
}

fn fuse_rec(reg: &RegionIr) -> (Arc<RegionIr>, usize) {
    let (mut chg, mut tot) = (false, 0);
    let mut items: Vec<RegionItem> = reg
        .items
        .iter()
        .map(|it| match as_call(it) {
            Some((t, g, c, ch, l)) => {
                let (nc, sf) = fuse_rec(ch);
                if sf > 0 {
                    (chg, tot) = (true, tot + sf);
                }
                mk_call(t, g, c, nc, l.to_vec())
            }
            None => it.clone(),
        })
        .collect();
    loop {
        let ps: Vec<Ports> = items.iter().map(item_ports).collect();
        let mut mv = None;
        's: for i in 0..items.len() {
            if as_call(&items[i]).is_some() {
                continue;
            }
            for j in (i + 1)..items.len() {
                if as_call(&items[j]).is_some() {
                    continue;
                }
                let r = ((i + 1)..j).all(|k| commutes(ps[i], ps[k]));
                if r || ((i + 1)..j).all(|k| commutes(ps[k], ps[j])) {
                    mv = Some((i, j, r));
                    break 's;
                }
            }
        }
        let Some((i, j, right)) = mv else { break };
        if right {
            if let RegionItem::FlatBlock(mut l) = items.remove(i) {
                if let RegionItem::FlatBlock(r) = &mut items[j - 1] {
                    l.append(r);
                    *r = l;
                }
            }
        } else if let RegionItem::FlatBlock(r) = items.remove(j) {
            if let RegionItem::FlatBlock(l) = &mut items[i] {
                l.extend(r);
            }
        }
        (chg, tot) = (true, tot + 1);
    }
    if chg {
        (build_region(reg.width, items), tot)
    } else {
        (Arc::new(reg.clone()), 0)
    }
}

fn detect_timer_law(
    items: &[RegionItem],
    ps: &[Ports],
    ci: usize,
    p2r: &[u32],
    ext: u128,
) -> Option<LevelTimerLaw> {
    let (t, None, counter, _, l) = as_call(&items[ci])? else {
        return None;
    };
    let (tb, tr) = (1u128 << t, p2r[t as usize]);
    if (ext & (1 << tr)) != 0 || l.contains(&t) {
        return None;
    }
    if !ps
        .iter()
        .enumerate()
        .any(|(j, p)| j != ci && (p[2] & tb) != 0)
    {
        return Some(LevelTimerLaw::OneShot { timer_root: tr });
    }
    let c = counter?;
    let (tcm, cr) = (tb | (1 << c), p2r[c as usize]);
    if c == t || (ext & (1 << cr)) != 0 || l.contains(&c) {
        return None;
    }
    let uniq = |rng: core::ops::Range<usize>| {
        let mut cnt = 0usize;
        for idx in rng {
            if let RegionItem::FlatBlock(ops) = &items[idx] {
                for o in ops {
                    if (op_ports(o)[2] & tcm) == 0 {
                        continue;
                    }
                    if o.nsrc != 1
                        || o.nguard != 0
                        || o.sources[0] != c
                        || !o.target_slice().contains(&t)
                    {
                        return false;
                    }
                    cnt += 1;
                }
            } else if (ps[idx][2] & tcm) != 0 {
                return false;
            }
        }
        cnt == 1
    };
    if (0..ci).all(|j| (ps[j][2] & tcm) == 0) && uniq((ci + 1)..items.len()) {
        Some(LevelTimerLaw::ReloadAfter {
            timer_root: tr,
            counter_root: cr,
        })
    } else if ((ci + 1)..items.len()).all(|j| (ps[j][2] & tcm) == 0) && uniq(0..ci) {
        Some(LevelTimerLaw::ReloadBefore {
            timer_root: tr,
            counter_root: cr,
        })
    } else {
        None
    }
}

fn comp_masks(reg: &RegionIr) -> Vec<u128> {
    let mut cs = Vec::new();
    let mut add = |mut m: u128| {
        if m == 0 {
            return;
        }
        cs.retain(|&c| {
            if (c & m) != 0 {
                m |= c;
                false
            } else {
                true
            }
        });
        cs.push(m);
    };
    for it in &reg.items {
        if let RegionItem::FlatBlock(ops) = it {
            ops.iter().for_each(|o| {
                let p = op_ports(o);
                add(p[0] | p[2]);
            });
        } else {
            let p = item_ports(it);
            add(p[0] | p[2]);
        }
    }
    cs
}

fn filter_compact(
    w: usize,
    items: &[RegionItem],
    keep: Option<u128>,
    l2p: &[u32],
) -> (Arc<RegionIr>, Vec<u32>) {
    let (mut raw, mut cur, mut used) = (Vec::new(), Vec::new(), 0u128);
    for it in items {
        if let RegionItem::FlatBlock(ops) = it {
            for &o in ops {
                let p = op_ports(&o);
                if keep.is_none_or(|k| ((p[0] | p[2]) & k) != 0) {
                    used |= p[0] | p[2];
                    cur.push(o);
                }
            }
        } else {
            let p = item_ports(it);
            if keep.is_none_or(|k| ((p[0] | p[2]) & k) != 0) {
                if !cur.is_empty() {
                    raw.push(RegionItem::FlatBlock(core::mem::take(&mut cur)));
                }
                used |= p[0] | p[2];
                raw.push(it.clone());
            }
        }
    }
    if !cur.is_empty() {
        raw.push(RegionItem::FlatBlock(cur));
    }
    let kept = mvec(used);
    let mut o2n = vec![0u32; w];
    kept.iter()
        .enumerate()
        .for_each(|(ni, &ol)| o2n[ol as usize] = ni as u32);
    let mapped = raw
        .iter()
        .map(|it| match as_call(it) {
            Some((t, g, c, ch, lp)) => mk_call(
                o2n[t as usize],
                g.map(|x| o2n[x as usize]),
                c.map(|x| o2n[x as usize]),
                ch.clone(),
                lp.iter().map(|&v| o2n[v as usize]).collect(),
            ),
            None => match it {
                RegionItem::FlatBlock(ops) => {
                    RegionItem::FlatBlock(ops.iter().map(|o| o.remap(&o2n)).collect())
                }
                _ => unreachable!(),
            },
        })
        .collect();
    (
        build_region(kept.len(), mapped),
        kept.iter().map(|&ol| l2p[ol as usize]).collect(),
    )
}

struct Ctx {
    next_sh: u32,
    path: Vec<usize>,
    chain: Vec<Option<LevelTimerLaw>>,
    hoisted: Vec<HoistedBlock>,
}

fn hoist_rec(
    reg: &RegionIr,
    p2r: &[u32],
    ext: u128,
    ctx: &mut Ctx,
) -> (Vec<RegionItem>, usize, Vec<u32>, bool) {
    let ps: Vec<Ports> = reg.items.iter().map(item_ports).collect();
    let rt: Vec<u128> = ps.iter().map(|p| map_m(p[0] | p[2], p2r)).collect();
    let (mut out, mut cw, mut sh, mut chg, mut ord) = (
        Vec::with_capacity(reg.items.len()),
        reg.width,
        Vec::new(),
        false,
        0,
    );
    for (idx, item) in reg.items.iter().enumerate() {
        let Some((timer, guard, counter, child, l2p)) = as_call(item) else {
            out.push(item.clone());
            continue;
        };
        let my_ord = ord;
        ord += 1;
        if guard.is_some()
            || ctx.path.len() >= 16
            || !(0..l2p.len()).all(|i| ((i + 1)..l2p.len()).all(|j| l2p[i] != l2p[j]))
        {
            out.push(item.clone());
            continue;
        }
        let mut cext =
            ext | (1 << p2r[timer as usize]) | counter.map_or(0, |c| 1 << p2r[c as usize]);
        rt.iter()
            .enumerate()
            .filter(|(j, _)| *j != idx)
            .for_each(|(_, &b)| cext |= b);
        let c2r: Vec<u32> = l2p.iter().map(|&pv| p2r[pv as usize]).collect();
        ctx.path.push(my_ord);
        ctx.chain
            .push(detect_timer_law(&reg.items, &ps, idx, p2r, ext));

        let cs = comp_masks(child);
        let hms: Vec<u128> = cs
            .iter()
            .copied()
            .filter(|&m| (map_m(m, &c2r) & cext) == 0)
            .collect();
        let all_hm = hms.iter().fold(0, |a, &b| a | b);
        let mut acc = None;
        if !hms.is_empty() && (ctx.next_sh as usize) < 126 {
            chg = true;
            let law = if let Some(ch) = ctx.chain.iter().cloned().collect::<Option<Vec<_>>>() {
                TripLaw::StaticChain(ch)
            } else {
                let (ar, al) = (ctx.next_sh, cw as u32);
                (ctx.next_sh, cw, acc) = (ar + 1, cw + 1, Some(al));
                sh.push(ar);
                TripLaw::ShadowTracked { acc_var: ar }
            };
            for hm in hms {
                let (sub, l2r) = filter_compact(child.width, &child.items, Some(hm), &c2r);
                ctx.hoisted.push(HoistedBlock {
                    source_depth: ctx.path.len(),
                    call_path: ctx.path.clone(),
                    local_to_root: l2r,
                    trip_law: law.clone(),
                    sub_hash: sub.ir_hash.0,
                    region: sub,
                });
            }
        }
        let rem = cs.iter().fold(0, |a, &b| a | b) & !all_hm;
        if rem == 0 && chg && !ctx.hoisted.is_empty() {
            let tgts: SmallVec<[u32; 2]> = counter.iter().chain(&acc).copied().collect();
            out.push(RegionItem::FlatBlock(vec![CompactOp::from_slices(
                &[timer],
                &[],
                &tgts,
            )]));
        } else {
            let (mut rc, mut rl2p) = if all_hm == 0 {
                (child.clone(), l2p.to_vec())
            } else {
                filter_compact(child.width, &child.items, Some(rem), l2p)
            };
            let rc2r: Vec<u32> = rl2p.iter().map(|&pv| p2r[pv as usize]).collect();
            if rc.has_calls {
                let (si, sw, ssh, schg) = hoist_rec(&rc, &rc2r, cext, ctx);
                if schg {
                    chg = true;
                    for rsv in ssh {
                        rl2p.push(cw as u32);
                        cw += 1;
                        sh.push(rsv);
                    }
                    (rc, rl2p) = filter_compact(sw, &si, None, &rl2p);
                }
            }
            let (et, ec) = match (acc, counter) {
                (Some(al), Some(c)) => {
                    let (tr, tl) = (ctx.next_sh, cw as u32);
                    (ctx.next_sh, cw) = (tr + 1, cw + 1);
                    sh.push(tr);
                    out.push(RegionItem::FlatBlock(vec![CompactOp::from_slices(
                        &[timer],
                        &[],
                        &[tl, al],
                    )]));
                    (tl, Some(c))
                }
                (Some(al), None) => (timer, Some(al)),
                (None, c) => (timer, c),
            };
            out.push(mk_call(et, None, ec, rc, rl2p));
        }
        ctx.chain.pop();
        ctx.path.pop();
    }
    (out, cw, sh, chg)
}

/// Analyze `region` for cross-level (`L1`/`L2`/`L3`) Mazurkiewicz sibling fusion and
/// loop-invariant / disjoint child hoisting.
#[must_use]
pub fn analyze_hoist_plan(region: &RegionIr) -> HoistPlan {
    let mut plan = HoistPlan {
        transformed: false,
        hoisted_blocks: 0,
        fused_blocks: 0,
        original_width: region.width,
        residual_width: region.width,
        orig_hash: region.ir_hash.0,
        hoisted: Vec::new(),
        residual_region: Arc::new(region.clone()),
    };
    if !region.has_calls || region.width == 0 || region.width > 120 {
        return plan;
    }
    let (fused, mut fb) = fuse_rec(region);
    let id: Vec<u32> = (0..fused.width as u32).collect();
    let mut ctx = Ctx {
        next_sh: region.width as u32,
        path: Vec::new(),
        chain: Vec::new(),
        hoisted: Vec::new(),
    };
    let (hi, hw, _, hchg) = hoist_rec(&fused, &id, 0, &mut ctx);
    let pre = if hchg { build_region(hw, hi) } else { fused };
    let (res, pf) = if hchg { fuse_rec(&pre) } else { (pre, 0) };
    fb += pf;
    if ctx.hoisted.is_empty() && fb == 0 {
        return plan;
    }
    let cand = HoistPlan {
        transformed: true,
        hoisted_blocks: ctx.hoisted.len(),
        fused_blocks: fb,
        original_width: region.width,
        residual_width: res.width,
        orig_hash: region.ir_hash.0,
        hoisted: ctx.hoisted,
        residual_region: res,
    };
    if verify_hoist_soundness(region, &cand) {
        plan = cand;
    }
    plan
}

/// Independently verify port disjointness, unguarded call chains, timer laws, and
/// Mazurkiewicz trace soundness before ANY transform in `plan` is accepted.
#[must_use]
pub fn verify_hoist_soundness(orig: &RegionIr, plan: &HoistPlan) -> bool {
    if plan.orig_hash != orig.ir_hash.0 || plan.original_width != orig.width || orig.width > 128 {
        return false;
    }
    if !plan.transformed {
        return plan.hoisted.is_empty()
            && plan.hoisted_blocks == 0
            && plan.fused_blocks == 0
            && plan.residual_region.ir_hash == orig.ir_hash;
    }
    if plan.hoisted_blocks != plan.hoisted.len()
        || plan.residual_width != plan.residual_region.width
        || plan.residual_width < orig.width
        || plan.residual_width > 128
    {
        return false;
    }
    let res_t = mbits(plan.residual_region.ports.reads(), None)
        | mbits(plan.residual_region.ports.writes(), None);
    let (mut all_h, mut vhb) = (0u128, vec![None; orig.width]);
    for (hi, hb) in plan.hoisted.iter().enumerate() {
        if hb.local_to_root.is_empty()
            || hb.local_to_root.len() != hb.region.width
            || hb.sub_hash != hb.region.ir_hash.0
            || hb.call_path.is_empty()
            || hb.call_path.len() != hb.source_depth
        {
            return false;
        }
        for &rv in &hb.local_to_root {
            if (rv as usize) >= orig.width || ((res_t | all_h) & (1 << rv)) != 0 {
                return false;
            }
            all_h |= 1 << rv;
            vhb[rv as usize] = Some(hi);
        }
    }
    for hb in &plan.hoisted {
        let laws = match &hb.trip_law {
            TripLaw::StaticChain(ls) if ls.len() == hb.source_depth => Some(ls.as_slice()),
            TripLaw::StaticChain(_) => return false,
            TripLaw::ShadowTracked { acc_var: a } => {
                let p = &plan.residual_region.ports;
                if (*a as usize) < orig.width
                    || (*a as usize) >= plan.residual_width
                    || p.reads().contains(a)
                    || p.consumes().contains(a)
                    || !p.writes().contains(a)
                {
                    return false;
                }
                None
            }
        };
        if !verify_path(orig, &hb.call_path, laws, all_h) {
            return false;
        }
    }
    let id: Vec<u32> = (0..orig.width as u32).collect();
    verify_iso(orig, &id, false, &vhb)
        && (!plan.hoisted.is_empty() || verify_trace(orig, &plan.residual_region))
}

fn verify_path(
    orig: &RegionIr,
    path: &[usize],
    laws: Option<&[LevelTimerLaw]>,
    all_h: u128,
) -> bool {
    let (mut cur, mut p2r, mut ext) = (orig, (0..orig.width as u32).collect::<Vec<_>>(), 0u128);
    for (step, &ord) in path.iter().enumerate() {
        let Some((idx, (t, None, c, ch, l))) = cur
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, it)| as_call(it).map(|x| (i, x)))
            .nth(ord)
        else {
            return false;
        };
        if let Some(ls) = laws {
            let ps: Vec<Ports> = cur.items.iter().map(item_ports).collect();
            if detect_timer_law(&cur.items, &ps, idx, &p2r, ext).as_ref() != Some(&ls[step]) {
                return false;
            }
            let lm = match ls[step] {
                LevelTimerLaw::ReloadAfter {
                    timer_root: x,
                    counter_root: y,
                }
                | LevelTimerLaw::ReloadBefore {
                    timer_root: x,
                    counter_root: y,
                } => (1 << x) | (1 << y),
                LevelTimerLaw::OneShot { timer_root: x } => 1 << x,
            };
            if (all_h & lm) != 0 {
                return false;
            }
            ext |= (1 << p2r[t as usize]) | c.map_or(0, |cv| 1 << p2r[cv as usize]);
            ps.iter()
                .enumerate()
                .filter(|(j, _)| *j != idx)
                .for_each(|(_, p)| ext |= map_m(p[0] | p[2], &p2r));
        }
        (p2r, cur) = (l.iter().map(|&pv| p2r[pv as usize]).collect(), ch);
    }
    true
}

fn verify_iso(reg: &RegionIr, p2r: &[u32], guarded: bool, vhb: &[Option<usize>]) -> bool {
    let chk = |vs: &[u32], own: &mut Option<Option<usize>>| {
        vs.iter().all(|&lv| {
            let h = vhb[p2r[lv as usize] as usize];
            let ok = !(guarded && h.is_some()) && own.is_none_or(|p| p == h);
            *own = Some(h);
            ok
        })
    };
    for it in &reg.items {
        if let Some((t, g, c, ch, l)) = as_call(it) {
            let mut w = None;
            if !chk(&[t], &mut w)
                || g.is_some_and(|x| !chk(&[x], &mut w))
                || c.is_some_and(|x| !chk(&[x], &mut w))
            {
                return false;
            }
            let cp2r: Vec<u32> = l.iter().map(|&pv| p2r[pv as usize]).collect();
            if let Some(Some(h)) = w {
                if !cp2r.iter().all(|&rv| vhb[rv as usize] == Some(h)) {
                    return false;
                }
            }
            if !verify_iso(ch, &cp2r, guarded || (g.is_some() && w == Some(None)), vhb) {
                return false;
            }
        } else if let RegionItem::FlatBlock(ops) = it {
            for o in ops {
                let mut w = None;
                if !chk(o.src_slice(), &mut w)
                    || !chk(o.guard_slice(), &mut w)
                    || !chk(o.target_slice(), &mut w)
                {
                    return false;
                }
            }
        }
    }
    true
}

#[derive(PartialEq, Eq)]
enum Act {
    O(CompactOp),
    C(u32, Option<u32>, Option<u32>, Vec<u32>, usize),
}

fn flat_acts(reg: &RegionIr) -> (Vec<Act>, Vec<Ports>, Vec<&RegionIr>) {
    let (mut a, mut p, mut ch, mut ord) = (Vec::new(), Vec::new(), Vec::new(), 0);
    for it in &reg.items {
        if let Some((t, g, c, child, l)) = as_call(it) {
            a.push(Act::C(t, g, c, l.to_vec(), ord));
            p.push(item_ports(it));
            ch.push(child.as_ref());
            ord += 1;
        } else if let RegionItem::FlatBlock(ops) = it {
            ops.iter().for_each(|&o| {
                a.push(Act::O(o));
                p.push(op_ports(&o));
            });
        }
    }
    (a, p, ch)
}

fn verify_trace(a: &RegionIr, b: &RegionIr) -> bool {
    if a.width != b.width {
        return false;
    }
    let ((aa, pa, ca), (ab, _, cb)) = (flat_acts(a), flat_acts(b));
    if aa.len() != ab.len()
        || ca.len() != cb.len()
        || !ca.iter().zip(cb).all(|(x, y)| verify_trace(x, y))
    {
        return false;
    }
    let (n, mut used, mut map) = (aa.len(), vec![false; aa.len()], vec![0; aa.len()]);
    for i in 0..n {
        let Some(pos) = (0..n).find(|&j| !used[j] && ab[j] == aa[i]) else {
            return false;
        };
        (used[pos], map[i]) = (true, pos);
    }
    (0..n).all(|i| ((i + 1)..n).all(|k| commutes(pa[i], pa[k]) || map[i] < map[k]))
}
