//! Wave 4 (v2.7.0): Ultra-Compact Universal Relative-Jump Cyclic 2-Counter Minsky Machines
//! (`U-RC2CM`) in `L1` (`max_depth == 1`).
//!
//! Implements the verified strong Turing-universal `L1` champions:
//! - `U-RC2CM-Canon`: `222`b General Canonical / `221`b `L1` (`19` ops, `12` vars, `1` `CALL`, `2` deltas, `9` guards).
//! - `U-RC2CM-Tight`: `209`b `L1+D2+H1+V12` / `222`b `L1` / `224`b Canonical (`19` ops, `12` vars, `1` `CALL`, `2` deltas, `9` guards).
//! - `U-RC2CM-D0`: `254`b `L1+D0+V12` / `281`b General Canonical (`24` ops, `12` vars, `3` `CALL`s, `0` deltas, `11` guards).

use crate::Pool;
use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use smallvec::SmallVec;
use std::collections::HashMap;

/// Raw variable indices for all 12-variable `U-RC2CM` `L1` universal machines.
pub const RC2CM_RAW_C: u32 = 0;
pub const RC2CM_RAW_Q: u32 = 1;
pub const RC2CM_RAW_T: u32 = 2;
pub const RC2CM_RAW_R0: u32 = 3;
pub const RC2CM_RAW_R1: u32 = 4;
pub const RC2CM_RAW_R2: u32 = 5;
pub const RC2CM_RAW_R3: u32 = 6;
pub const RC2CM_RAW_REG0: u32 = 7;
pub const RC2CM_RAW_REG1: u32 = 8;
pub const RC2CM_RAW_S: u32 = 9;
pub const RC2CM_RAW_E: u32 = 10;
pub const RC2CM_RAW_P: u32 = 11;
pub const RC2CM_NUM_RAW_VARS: usize = 12;

/// Verified champion PIDs for `U-RC2CM`.
pub const URC2CM_CANON_PID: &str =
    "5256514778867225725365953201918293322221895053913341847674892087151";
pub const URC2CM_TIGHT_PID: &str =
    "591729132647387430278543788889905933984093226653921509539426339";
pub const URC2CM_D0_TIGHT_PID: &str =
    "24950806489669490581432661531918780961061084939288550134162576823290437012846";
pub const URC2CM_D0_CANON_PID: &str =
    "3185629088314618394230661060274967394297464741368950081829077069404568613795706198681";

/// Supported `U-RC2CM` `L1` champion variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rc2cmVariant {
    /// `222`b General Canonical / `221`b `L1` (`19` ops, `12` vars, `1` `CALL`, `2` deltas, `9` guards).
    Canon,
    /// `209`b `L1+D2+H1+V12` / `222`b `L1` / `224`b Canonical (`19` ops, `12` vars, `1` `CALL`, `2` deltas, `9` guards).
    Tight,
    /// `254`b `L1+D0+V12` / `281`b General Canonical (`24` ops, `12` vars, `3` `CALL`s, `0` deltas).
    D0,
}

/// Standard 2-counter Minsky machine instruction (`reg in {0, 1}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinskyInstr {
    Halt,
    Inc {
        reg: usize,
        next: usize,
    },
    JzDec {
        reg: usize,
        zero_target: usize,
        nz_target: usize,
    },
}

/// Reference evaluation result for a 2-counter Minsky machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinskyRefResult {
    pub c1: Nat,
    pub c2: Nat,
    pub pc: usize,
    pub steps: usize,
    pub halted: bool,
}

/// Compiled `U-RC2CM` `L1` universal machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniversalRc2cmL1 {
    pub variant: Rc2cmVariant,
    pub nodes: Vec<Node>,
    pub width: usize,
    pub depth: usize,
    pub ops_count: usize,
    pub call_count: usize,
    pub delta_count: usize,
    pub guard_count: usize,
    pub pid_dec: String,
    pub pid_bits: usize,
    pub canonical_pid_dec: String,
    pub canonical_pid_bits: usize,
    pub l1_pid_dec: String,
    pub l1_pid_bits: usize,
    pub limits: Limits,
    /// Canonical variable index for each raw variable `0..12` (`RC2CM_RAW_*`).
    pub var_of: [usize; RC2CM_NUM_RAW_VARS],
}

/// End-to-end execution result of `UniversalRc2cmL1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rc2cmEvalResult {
    pub halted: bool,
    pub tipl_passes: usize,
    pub final_c1: Nat,
    pub final_c2: Nat,
    pub batch_agreed: bool,
    pub exact_match: bool,
    pub reference: MinskyRefResult,
}

fn ord(srcs: &[u32], guards: &[u32], tgts: &[u32]) -> Result<Node, String> {
    let row = Row::new(
        SmallVec::<[u32; 2]>::from_slice(srcs),
        SmallVec::<[u32; 2]>::from_slice(guards),
        SmallVec::<[u32; 2]>::from_slice(tgts),
    );
    row.validate_disjoint()
        .map_err(|e| format!("role clash in U-RC2CM op: {e}"))?;
    Ok(Node::Ordinary(row))
}

fn make_call(t: u32, g: Option<u32>, c: Option<u32>, body: Vec<Node>) -> Result<Node, String> {
    let header = Row::new(
        SmallVec::<[u32; 2]>::from_slice(&[t]),
        g.into_iter().collect::<SmallVec<[u32; 2]>>(),
        c.into_iter().collect::<SmallVec<[u32; 2]>>(),
    );
    header
        .validate_disjoint()
        .map_err(|e| format!("role clash in U-RC2CM call: {e}"))?;
    Ok(Node::Call { header, body })
}

fn count_tree_stats(nodes: &[Node]) -> (usize, usize, usize, usize) {
    nodes.iter().fold((0, 0, 0, 0), |(o, c, d, g), n| match n {
        Node::Ordinary(r) => (
            o + 1,
            c,
            d + usize::from(r.sources.len() == 2),
            g + r.guards.len(),
        ),
        Node::Call { header, body } => {
            let (bo, bc, bd, bg) = count_tree_stats(body);
            (o + 1 + bo, c + 1 + bc, d + bd, g + header.guards.len() + bg)
        }
    })
}

/// Exact reference interpreter for a 2-counter Minsky machine.
pub fn eval_minsky_ref(
    prog: &[MinskyInstr],
    init_c1: u64,
    init_c2: u64,
    max_steps: usize,
) -> Result<MinskyRefResult, String> {
    if prog.is_empty() {
        return Err("Minsky program must be nonempty".into());
    }
    let mut regs = [Nat::from_u64(init_c1), Nat::from_u64(init_c2)];
    let mut pc = 0usize;
    let mut steps = 0usize;
    while steps < max_steps {
        if pc >= prog.len() {
            return Err(format!("Minsky pc {pc} out of bounds (len={})", prog.len()));
        }
        match prog[pc] {
            MinskyInstr::Halt => {
                return Ok(MinskyRefResult {
                    c1: regs[0].clone(),
                    c2: regs[1].clone(),
                    pc,
                    steps,
                    halted: true,
                });
            }
            MinskyInstr::Inc { reg, next } => {
                if reg > 1 {
                    return Err(format!("invalid counter reg {reg} (expected 0 or 1)"));
                }
                regs[reg] = regs[reg].add_ref(&Nat::ONE);
                pc = next;
            }
            MinskyInstr::JzDec {
                reg,
                zero_target,
                nz_target,
            } => {
                if reg > 1 {
                    return Err(format!("invalid counter reg {reg} (expected 0 or 1)"));
                }
                if regs[reg].is_zero() {
                    pc = zero_target;
                } else {
                    regs[reg].sub_assign_ref(&Nat::ONE);
                    pc = nz_target;
                }
            }
        }
        steps += 1;
    }
    Ok(MinskyRefResult {
        c1: regs[0].clone(),
        c2: regs[1].clone(),
        pc,
        steps,
        halted: false,
    })
}

/// Opcode triple `(d_rot, d_inc, d_dec)` for a `U-RC2CM` variant (all have `rot_dir = -1`).
pub(crate) fn variant_opcodes(variant: Rc2cmVariant) -> (u8, u8, u8) {
    match variant {
        Rc2cmVariant::Canon | Rc2cmVariant::Tight => (2, 3, 1),
        Rc2cmVariant::D0 => (3, 2, 1),
    }
}

/// Compile an arbitrary 2-counter Minsky machine into `U-RC2CM` initial `(P, S_init, opcodes)`.
pub fn compile_minsky_to_rc2cm(
    variant: Rc2cmVariant,
    prog: &[MinskyInstr],
) -> Result<(Nat, Nat, Vec<u8>), String> {
    if prog.is_empty() {
        return Err("Minsky program must be nonempty".into());
    }
    let (d_rot, d_inc, d_dec) = variant_opcodes(variant);
    let k_len = prog.len();
    let dist = |i: usize, j: usize| -> usize { ((j + k_len - i - 1) % k_len) + 1 };
    let push_lrot = |out: &mut Vec<u8>, k: usize| {
        let m = k % 3;
        if m != 0 {
            for _ in 0..(3 - m) {
                out.push(d_rot);
            }
        }
    };

    let mut ops: Vec<u8> = Vec::new();
    for (i, &ins) in prog.iter().enumerate() {
        ops.push(0); // NEXT_BLOCK boundary
        match ins {
            MinskyInstr::Halt => {
                ops.push(d_inc);
                ops.push(d_dec);
            }
            MinskyInstr::Inc { reg, next } => {
                if reg > 1 || next >= k_len {
                    return Err(format!("invalid INC({reg}, {next}) at pc={i}"));
                }
                push_lrot(&mut ops, 2);
                ops.extend(std::iter::repeat_n(d_inc, dist(i, next)));
                push_lrot(&mut ops, if reg == 0 { 1 } else { 2 });
                ops.extend_from_slice(&[d_inc, d_inc, d_dec]);
                if reg == 1 {
                    push_lrot(&mut ops, 2);
                }
            }
            MinskyInstr::JzDec {
                reg,
                zero_target,
                nz_target,
            } => {
                if reg > 1 || zero_target >= k_len || nz_target >= k_len {
                    return Err(format!(
                        "invalid JZDEC({reg}, {zero_target}, {nz_target}) at pc={i}"
                    ));
                }
                let d_nz = dist(i, nz_target);
                let mut d_z = dist(i, zero_target);
                while d_z < d_nz {
                    d_z += k_len;
                }
                push_lrot(&mut ops, 2);
                ops.extend(std::iter::repeat_n(d_inc, d_nz));
                push_lrot(&mut ops, if reg == 0 { 1 } else { 2 });
                ops.push(d_dec);
                push_lrot(&mut ops, if reg == 0 { 2 } else { 1 });
                ops.extend(std::iter::repeat_n(d_inc, d_z - d_nz));
                push_lrot(&mut ops, if reg == 0 { 1 } else { 2 });
                ops.extend_from_slice(&[d_inc, d_dec]);
                if reg == 1 {
                    push_lrot(&mut ops, 2);
                }
            }
        }
    }
    // Two unreachable tail d_inc no-ops guarantee C_next >= 5 for every op and reset r0=1 before C==0.
    ops.push(d_inc);
    ops.push(d_inc);

    let post_r = |d: u8| -> u64 {
        if d == 0 || d == d_inc {
            0
        } else {
            u64::from(d)
        }
    };
    let mut c_virt = Nat::from_u64(u64::from(*ops.last().unwrap()));
    for &d in ops[..ops.len() - 1].iter().rev() {
        let mut q_needed = c_virt;
        let pr = Nat::from_u64(post_r(d));
        if q_needed <= pr {
            return Err("internal U-RC2CM base-4 encoding underflow".into());
        }
        q_needed.sub_assign_ref(&pr);
        let q2 = q_needed.add_ref(&q_needed);
        let q4 = q2.add_ref(&q2);
        c_virt = q4.add_ref(&Nat::from_u64(u64::from(d)));
    }
    Ok((c_virt, Nat::ONE, ops))
}

fn push_ords(ns: &mut Vec<Node>, rows: &[(&[u32], &[u32], &[u32])]) -> Result<(), String> {
    for &(s, g, t) in rows {
        ns.push(ord(s, g, t)?);
    }
    Ok(())
}

/// Build the raw AST nodes for a `U-RC2CM` variant.
pub(crate) fn rc2cm_raw_nodes(variant: Rc2cmVariant) -> Result<Vec<Node>, String> {
    // Vars: 0=C, 1=Q, 2=t, 3=r0, 4=r1, 5=r2, 6=r3, 7=R0, 8=R1, 9=S, 10=E, 11=P
    const CORE: &[(&[u32], &[u32], &[u32])] = &[
        (&[11], &[3, 9], &[0, 1]),
        (&[1], &[], &[11]),
        (&[2], &[9], &[3]),
        (&[2], &[], &[10, 3]),
    ];
    const BODY0: &[(&[u32], &[u32], &[u32])] = &[
        (&[6], &[], &[1, 2]),
        (&[5], &[], &[6]),
        (&[4], &[], &[5]),
        (&[3], &[], &[4]),
        (&[2], &[], &[3]),
    ];
    let mut ns = Vec::with_capacity(18);
    let mut body = Vec::with_capacity(5);
    match variant {
        Rc2cmVariant::Canon => {
            push_ords(
                &mut ns,
                &[
                    (&[8], &[5], &[2]),
                    (&[7], &[5], &[8]),
                    (&[9], &[5], &[7]),
                    (&[2], &[], &[9]),
                    (&[1], &[], &[0]),
                    (&[9, 3], &[0], &[2]),
                ],
            )?;
            push_ords(&mut ns, CORE)?;
            push_ords(
                &mut ns,
                &[
                    (&[6], &[10], &[7, 3]),
                    (&[6], &[], &[3]),
                    (&[7, 10], &[4], &[]),
                ],
            )?;
            push_ords(
                &mut body,
                &[
                    (&[4], &[], &[2]),
                    (&[3], &[], &[4]),
                    (&[6], &[], &[1, 3]),
                    (&[5], &[], &[6]),
                    (&[2], &[], &[5]),
                ],
            )?;
            ns.push(make_call(0, None, None, body)?);
        }
        Rc2cmVariant::Tight => {
            push_ords(&mut ns, &[(&[1], &[], &[0]), (&[9, 3], &[0], &[2])])?;
            push_ords(&mut ns, CORE)?;
            push_ords(
                &mut ns,
                &[
                    (&[7, 10], &[4], &[]),
                    (&[7], &[5], &[2]),
                    (&[9], &[5], &[7]),
                    (&[8], &[5], &[9]),
                    (&[2], &[], &[8]),
                    (&[6], &[10], &[7, 3]),
                    (&[6], &[], &[3]),
                ],
            )?;
            push_ords(&mut body, BODY0)?;
            ns.push(make_call(0, None, None, body)?);
        }
        Rc2cmVariant::D0 => {
            push_ords(&mut ns, &[(&[1], &[], &[0]), (&[3], &[0], &[1])])?;
            ns.push(make_call(9, Some(1), Some(2), vec![ord(&[1], &[], &[])?])?);
            push_ords(&mut ns, CORE)?;
            ns.push(ord(&[10], &[4], &[2])?);
            ns.push(make_call(7, Some(2), None, vec![ord(&[2], &[], &[])?])?);
            push_ords(
                &mut ns,
                &[
                    (&[2], &[], &[10]),
                    (&[5], &[10], &[7, 3]),
                    (&[5], &[], &[3]),
                    (&[7], &[6], &[2]),
                    (&[9], &[6], &[7]),
                    (&[8], &[6], &[9]),
                    (&[2], &[], &[8]),
                ],
            )?;
            push_ords(&mut body, BODY0)?;
            ns.push(make_call(0, None, None, body)?);
        }
    }
    Ok(ns)
}

/// Primary tight `Limits` used to encode each `U-RC2CM` variant.
#[must_use]
pub fn rc2cm_primary_limits(variant: Rc2cmVariant) -> Limits {
    match variant {
        Rc2cmVariant::Canon => Limits::default(),
        Rc2cmVariant::Tight => Limits {
            max_depth: Some(1),
            max_deltas: Some(2),
            max_children: Some(1),
            max_variables: Some(12),
        },
        Rc2cmVariant::D0 => Limits {
            max_depth: Some(1),
            max_deltas: Some(0),
            max_variables: Some(12),
            ..Limits::default()
        },
    }
}

/// Build and verify a `U-RC2CM` `L1` universal machine (`Canon`, `Tight`, or `D0`).
pub fn build_universal_rc2cm(variant: Rc2cmVariant) -> Result<UniversalRc2cmL1, String> {
    let raw_nodes = rc2cm_raw_nodes(variant)?;
    let lim = rc2cm_primary_limits(variant);
    let l1_lim = Limits {
        max_depth: Some(1),
        ..Limits::default()
    };
    let (pid, order) =
        encode(&raw_nodes, &lim).map_err(|e| format!("U-RC2CM encode error: {e}"))?;
    let (canon_pid, _) = encode(&raw_nodes, &Limits::default())
        .map_err(|e| format!("U-RC2CM canonical encode error: {e}"))?;
    let (l1_pid, _) =
        encode(&raw_nodes, &l1_lim).map_err(|e| format!("U-RC2CM L1 encode error: {e}"))?;
    let canon_nodes = decode(&pid, &lim, None).map_err(|e| format!("U-RC2CM decode error: {e}"))?;

    let mut pool = Pool::default();
    let ir = pool
        .analyze(&pid, &lim, None)
        .map_err(|e| format!("U-RC2CM Pool::analyze error: {e}"))?;
    let (ops_count, call_count, delta_count, guard_count) = count_tree_stats(&canon_nodes);

    let raw_to_canon: HashMap<u32, usize> = order
        .iter()
        .enumerate()
        .map(|(ci, &raw)| (raw, ci))
        .collect();
    let mut var_of = [0usize; RC2CM_NUM_RAW_VARS];
    for (raw, slot) in var_of.iter_mut().enumerate() {
        *slot = *raw_to_canon
            .get(&(raw as u32))
            .ok_or_else(|| format!("missing raw var {raw} in encoded U-RC2CM program"))?;
    }

    Ok(UniversalRc2cmL1 {
        variant,
        nodes: canon_nodes,
        width: ir.width,
        depth: ir.depth,
        ops_count,
        call_count,
        delta_count,
        guard_count,
        pid_dec: pid.to_decimal_string(),
        pid_bits: pid.bit_len() as usize,
        canonical_pid_dec: canon_pid.to_decimal_string(),
        canonical_pid_bits: canon_pid.bit_len() as usize,
        l1_pid_dec: l1_pid.to_decimal_string(),
        l1_pid_bits: l1_pid.bit_len() as usize,
        limits: lim,
        var_of,
    })
}

impl UniversalRc2cmL1 {
    /// Parse the primary decimal PID into a `Nat`.
    pub fn pid(&self) -> Result<Nat, String> {
        Nat::from_decimal_str(&self.pid_dec).map_err(|e| format!("invalid U-RC2CM pid: {e}"))
    }

    /// Construct the initial TIPL state for running `prog` on counters `(init_c1, init_c2)`.
    pub fn initial_state(
        &self,
        prog: &[MinskyInstr],
        init_c1: u64,
        init_c2: u64,
    ) -> Result<Vec<Nat>, String> {
        let (p_val, s_init, _) = compile_minsky_to_rc2cm(self.variant, prog)?;
        let mut st = vec![Nat::ZERO; self.width];
        st[self.var_of[RC2CM_RAW_REG0 as usize]] = Nat::from_u64(init_c1);
        st[self.var_of[RC2CM_RAW_REG1 as usize]] = Nat::from_u64(init_c2);
        st[self.var_of[RC2CM_RAW_S as usize]] = s_init;
        st[self.var_of[RC2CM_RAW_P as usize]] = p_val;
        st[self.var_of[RC2CM_RAW_R0 as usize]] = Nat::ONE;
        Ok(st)
    }

    /// Evaluate a 2-counter Minsky program on this `U-RC2CM` machine, verifying both
    /// step-by-step and batch `Pool::evaluate` agreement and exact parity with `eval_minsky_ref`.
    pub fn eval_minsky(
        &self,
        prog: &[MinskyInstr],
        init_c1: u64,
        init_c2: u64,
        max_steps: usize,
        max_passes: usize,
    ) -> Result<Rc2cmEvalResult, String> {
        let reference = eval_minsky_ref(prog, init_c1, init_c2, max_steps)?;
        let init_state = self.initial_state(prog, init_c1, init_c2)?;
        let pid = self.pid()?;
        let mut pool = Pool::default();
        let ir = pool
            .analyze(&pid, &self.limits, None)
            .map_err(|e| format!("Pool::analyze error: {e}"))?;

        let mut cur = init_state.clone();
        let mut passes = 0usize;
        let mut halted = false;
        while passes < max_passes {
            let nxt = pool
                .evaluate(&ir, &cur, &Nat::ONE, None)
                .map_err(|e| format!("Pool::evaluate(1) error: {e}"))?
                .values;
            passes += 1;
            if nxt == cur {
                halted = true;
                break;
            }
            cur = nxt;
        }

        let batch = pool
            .evaluate(&ir, &init_state, &Nat::from_u64(passes as u64), None)
            .map_err(|e| format!("Pool::evaluate(batch) error: {e}"))?
            .values;
        let batch_agreed = batch == cur;
        let final_c1 = cur[self.var_of[RC2CM_RAW_REG0 as usize]].clone();
        let final_c2 = cur[self.var_of[RC2CM_RAW_REG1 as usize]].clone();
        let exact_match = batch_agreed
            && halted == reference.halted
            && (!halted || (final_c1 == reference.c1 && final_c2 == reference.c2));

        Ok(Rc2cmEvalResult {
            halted,
            tipl_passes: passes,
            final_c1,
            final_c2,
            batch_agreed,
            exact_match,
            reference,
        })
    }
}

/// Convenience helper: build `UniversalRc2cmL1` and evaluate a Minsky 2-counter program.
pub fn eval_universal_rc2cm(
    variant: Rc2cmVariant,
    prog: &[MinskyInstr],
    init_c1: u64,
    init_c2: u64,
    max_steps: usize,
) -> Result<Rc2cmEvalResult, String> {
    let mach = build_universal_rc2cm(variant)?;
    let max_passes = max_steps.saturating_mul(100).max(5_000);
    mach.eval_minsky(prog, init_c1, init_c2, max_steps, max_passes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use MinskyInstr::{Halt, Inc, JzDec};

    const fn i(reg: usize, next: usize) -> MinskyInstr {
        Inc { reg, next }
    }
    const fn j(reg: usize, z: usize, nz: usize) -> MinskyInstr {
        JzDec {
            reg,
            zero_target: z,
            nz_target: nz,
        }
    }
    const H: MinskyInstr = Halt;
    const MINSKY_SUITE: &[(&str, &[MinskyInstr], u64, u64, bool)] = &[
        ("HALT", &[H], 5, 7, true),
        ("HALT0", &[H], 0, 0, true),
        ("INC", &[i(0, 1), i(0, 2), i(1, 3), H], 3, 4, true),
        ("Add", &[j(1, 2, 1), i(0, 0), H], 4, 6, true),
        ("Add0", &[j(1, 2, 1), i(0, 0), H], 5, 0, true),
        ("Dbl", &[j(0, 3, 1), i(1, 2), i(1, 0), H], 5, 0, true),
        (
            "Trp",
            &[j(0, 4, 1), i(1, 2), i(1, 3), i(1, 0), H],
            4,
            0,
            true,
        ),
        ("Sub", &[j(1, 2, 1), j(0, 2, 0), H], 7, 3, true),
        ("Sub0", &[j(1, 2, 1), j(0, 2, 0), H], 2, 5, true),
        ("Half", &[j(0, 3, 1), j(0, 3, 2), i(1, 0), H], 9, 0, true),
        ("Mod2", &[j(0, 3, 1), j(0, 2, 0), i(1, 3), H], 7, 0, true),
        (
            "Bnc",
            &[j(0, 2, 1), i(1, 0), j(1, 5, 3), i(0, 4), i(0, 2), H],
            3,
            0,
            true,
        ),
        (
            "3n+1",
            &[j(0, 4, 1), i(1, 2), i(1, 3), i(1, 0), i(1, 5), H],
            5,
            0,
            true,
        ),
        ("Inf1", &[i(0, 0)], 1, 2, false),
        ("Inf2", &[i(0, 1), j(0, 0, 0)], 0, 0, false),
    ];

    #[test]
    fn rc2cm_all_variants_metrics_and_roundtrip() {
        let specs = [
            (
                Rc2cmVariant::Canon,
                (19, 1, 2, 9),
                (222, 222, 221),
                URC2CM_CANON_PID,
            ),
            (
                Rc2cmVariant::Tight,
                (19, 1, 2, 9),
                (209, 224, 222),
                URC2CM_TIGHT_PID,
            ),
            (
                Rc2cmVariant::D0,
                (24, 3, 0, 11),
                (254, 281, 279),
                URC2CM_D0_TIGHT_PID,
            ),
        ];
        for (v, stats, bits, exp_pid) in specs {
            let m = build_universal_rc2cm(v).unwrap();
            assert_eq!((m.width, m.depth), (12, 1));
            assert_eq!(
                (m.ops_count, m.call_count, m.delta_count, m.guard_count),
                stats
            );
            assert_eq!((m.pid_bits, m.canonical_pid_bits, m.l1_pid_bits), bits);
            assert_eq!(m.pid_dec, exp_pid);
            let pid = m.pid().unwrap();
            assert_eq!(
                pid,
                encode(&decode(&pid, &m.limits, None).unwrap(), &m.limits)
                    .unwrap()
                    .0
            );
        }
    }

    #[test]
    fn rc2cm_all_15_minsky_programs_exact_parity() {
        for variant in [Rc2cmVariant::Canon, Rc2cmVariant::Tight, Rc2cmVariant::D0] {
            let mach = build_universal_rc2cm(variant).unwrap();
            for &(name, prog, c1, c2, should_halt) in MINSKY_SUITE {
                let cap = if should_halt { 5_000 } else { 180 };
                let res = mach.eval_minsky(prog, c1, c2, 1_000, cap).unwrap();
                assert_eq!(res.halted, should_halt, "{variant:?}/{name}: halt mismatch");
                assert!(
                    res.batch_agreed && res.exact_match,
                    "{variant:?}/{name}: {res:?}"
                );
            }
        }
    }

    #[test]
    fn rc2cm_d0_batch_equals_step_by_step_t1_to_60() {
        // Explicit regression proof for the hierarchy/lower.rs:707-711 var-order soundness bug!
        let d0 = build_universal_rc2cm(Rc2cmVariant::D0).unwrap();
        let pid = d0.pid().unwrap();
        let mut pool = Pool::default();
        let ir = pool.analyze(&pid, &d0.limits, None).unwrap();
        for idx in [3usize, 5, 13] {
            let (label, prog, c1, c2, _) = MINSKY_SUITE[idx];
            let init = d0.initial_state(prog, c1, c2).unwrap();
            let mut stepped = init.clone();
            for t in 1u64..=60 {
                stepped = pool
                    .evaluate(&ir, &stepped, &Nat::ONE, None)
                    .unwrap()
                    .values;
                let batch = pool
                    .evaluate(&ir, &init, &Nat::from_u64(t), None)
                    .unwrap()
                    .values;
                assert_eq!(
                    batch, stepped,
                    "U-RC2CM-D0 batch({t}) != step({t}) on {label}"
                );
            }
        }
    }
}
