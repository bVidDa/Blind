use blind_bigint::Nat;
use core::fmt;
use smallvec::SmallVec;
use std::collections::BTreeMap;

use crate::alphabet::{build_alphabet, shape_id, shape_of, Alphabet};

/// Sublanguage restrictions for `pid-tree-v1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Limits {
    pub max_depth: Option<u64>,
    pub max_deltas: Option<u64>,
    pub max_variables: Option<u64>,
    pub max_children: Option<u64>,
}

impl Limits {
    pub fn validate(&self) -> Result<(), CodecError> {
        if self.max_variables == Some(0) {
            return Err(CodecError::InvalidLimits(
                "max_variables must be >= 1".to_string(),
            ));
        }
        Ok(())
    }

    #[must_use]
    pub const fn l0() -> Self {
        Self {
            max_depth: Some(0),
            max_deltas: None,
            max_variables: None,
            max_children: None,
        }
    }

    #[must_use]
    pub const fn l1() -> Self {
        Self {
            max_depth: Some(1),
            max_deltas: None,
            max_variables: None,
            max_children: None,
        }
    }

    #[must_use]
    pub const fn d0() -> Self {
        Self {
            max_depth: None,
            max_deltas: Some(0),
            max_variables: None,
            max_children: None,
        }
    }

    #[must_use]
    pub const fn l1h1_d0() -> Self {
        Self {
            max_depth: Some(1),
            max_deltas: Some(0),
            max_variables: None,
            max_children: Some(1),
        }
    }

    #[must_use]
    pub const fn is_flat(&self) -> bool {
        matches!(self.max_depth, Some(0))
            || matches!(self.max_children, Some(0))
            || matches!(self.max_variables, Some(1))
    }
}

/// Three disjoint variable roles of an instruction or CALL header.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Row {
    pub sources: SmallVec<[u32; 2]>,
    pub guards: SmallVec<[u32; 2]>,
    pub targets: SmallVec<[u32; 2]>,
}

impl Row {
    pub fn new(
        sources: impl Into<SmallVec<[u32; 2]>>,
        guards: impl Into<SmallVec<[u32; 2]>>,
        targets: impl Into<SmallVec<[u32; 2]>>,
    ) -> Self {
        Self {
            sources: sources.into(),
            guards: guards.into(),
            targets: targets.into(),
        }
    }

    pub fn validate_disjoint(&self) -> Result<(), CodecError> {
        let mut seen = SmallVec::<[u32; 6]>::new();
        for v in self
            .sources
            .iter()
            .chain(self.guards.iter())
            .chain(self.targets.iter())
        {
            if seen.contains(v) {
                return Err(CodecError::InvalidTree(
                    "instruction roles must be disjoint and unique".to_string(),
                ));
            }
            seen.push(*v);
        }
        Ok(())
    }

    #[must_use]
    pub fn is_delta(&self) -> bool {
        self.sources.len() == 2
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Node {
    Ordinary(Row),
    Call { header: Row, body: Vec<Node> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    Ordinary(Row),
    Call(Row),
    Return,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodecError {
    InvalidPid(String),
    InvalidLimits(String),
    InvalidTree(String),
    InstructionLimitExceeded,
    IncompatibleSublanguage(String),
}

impl fmt::Display for CodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPid(m) => write!(f, "invalid PID: {m}"),
            Self::InvalidLimits(m) => write!(f, "invalid limits: {m}"),
            Self::InvalidTree(m) => write!(f, "invalid tree: {m}"),
            Self::InstructionLimitExceeded => write!(f, "instruction limit exceeded"),
            Self::IncompatibleSublanguage(m) => write!(f, "incompatible sublanguage: {m}"),
        }
    }
}

impl std::error::Error for CodecError {}

#[inline]
fn bisect_left(slice: &[u32], val: u32) -> usize {
    slice.partition_point(|&x| x < val)
}

#[inline]
fn insert_sorted(vec: &mut Vec<u32>, val: u32) {
    let idx = bisect_left(vec, val);
    vec.insert(idx, val);
}

#[inline]
fn remove_sorted(vec: &mut Vec<u32>, val: u32) {
    let idx = bisect_left(vec, val);
    debug_assert!(idx < vec.len() && vec[idx] == val);
    vec.remove(idx);
}

#[inline]
fn select_var(mut rank: u32, blocked: &[u32], previous: &[u32]) -> u32 {
    for &variable in previous {
        let pos = variable - bisect_left(blocked, variable) as u32;
        if pos > rank {
            break;
        }
        rank += 1;
    }
    let mut low = 0usize;
    let mut high = blocked.len();
    while low < high {
        let mid = (low + high) / 2;
        if blocked[mid] - (mid as u32) <= rank {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    rank + (low as u32)
}

trait CodecCursor {
    fn sub_one(&mut self);
    fn add_one(&mut self);
    fn div_rem_radix(&mut self, radix: u64) -> u64;
}

impl CodecCursor for Nat {
    #[inline]
    fn sub_one(&mut self) {
        self.sub_u64_assign(1);
    }

    #[inline]
    fn add_one(&mut self) {
        self.add_assign_owned(&Nat::ONE);
    }

    #[inline]
    fn div_rem_radix(&mut self, radix: u64) -> u64 {
        self.div_rem_u64_assign(radix)
    }
}

impl CodecCursor for u128 {
    #[inline]
    fn sub_one(&mut self) {
        *self -= 1;
    }

    #[inline]
    fn add_one(&mut self) {
        *self += 1;
    }

    #[inline]
    fn div_rem_radix(&mut self, radix: u64) -> u64 {
        if *self <= u64::MAX as u128 {
            let v = *self as u64;
            let rem = v % radix;
            *self = (v / radix) as u128;
            return rem;
        }
        let r = radix as u128;
        let rem = (*self % r) as u64;
        *self /= r;
        rem
    }
}

fn read_roles<C: CodecCursor>(
    cursor: &mut C,
    shape: (u8, u8, u8),
    mut total: u32,
    blocked: &[u32],
    maximum: Option<u64>,
) -> (Row, u32) {
    let mut available = total - (blocked.len() as u32);
    let mut previous: SmallVec<[u32; 6]> = SmallVec::new();
    let counts = [shape.0 as usize, shape.1 as usize, shape.2 as usize];
    let mut groups: [SmallVec<[u32; 2]>; 3] = [SmallVec::new(), SmallVec::new(), SmallVec::new()];

    if let Some(max_vars) = maximum {
        for (gi, &count) in counts.iter().enumerate() {
            let mut old: SmallVec<[u32; 2]> = SmallVec::new();
            let mut start: u32 = 0;
            let mut remaining = count as u64;
            let mut fresh: u32 = 0;
            while remaining > 0 {
                let budget = max_vars - (total as u64);
                let can_fresh = budget >= remaining;
                let cut = remaining.saturating_sub(1 + budget);
                let last = (available - start) as u64 - cut;
                let radix = last + u64::from(can_fresh);
                let choice = cursor.div_rem_radix(radix);
                if can_fresh && choice == 0 {
                    fresh = remaining as u32;
                    break;
                }
                start += (choice as u32) + u32::from(!can_fresh);
                old.push(select_var(start - 1, blocked, &previous));
                remaining -= 1;
            }
            for &v in &old {
                groups[gi].push(v);
            }
            for offset in 0..fresh {
                groups[gi].push(total + offset);
            }
            total += fresh;
            available -= old.len() as u32;
            if !old.is_empty() {
                previous.extend(old);
                previous.sort_unstable();
            }
        }
    } else {
        for (gi, &count) in counts.iter().enumerate() {
            let mut old: SmallVec<[u32; 2]> = SmallVec::new();
            let mut start: u32 = 0;
            for _ in 0..count {
                if start == available {
                    break;
                }
                let radix = (available - start + 1) as u64;
                let choice = cursor.div_rem_radix(radix);
                if choice == 0 {
                    break;
                }
                start += choice as u32;
                let mut variable = start - 1;
                if !blocked.is_empty() {
                    variable = select_var(variable, blocked, &previous);
                } else {
                    for &gap in &previous {
                        if gap > variable {
                            break;
                        }
                        variable += 1;
                    }
                }
                old.push(variable);
            }
            let fresh = (count - old.len()) as u32;
            for &v in &old {
                groups[gi].push(v);
            }
            for offset in 0..fresh {
                groups[gi].push(total + offset);
            }
            total += fresh;
            available -= old.len() as u32;
            if !old.is_empty() {
                previous.extend(old);
                previous.sort_unstable();
            }
        }
    }

    let [sources, guards, targets] = groups;
    (
        Row {
            sources,
            guards,
            targets,
        },
        total,
    )
}

fn check_v1_budget(
    pid: &Nat,
    limits: &Limits,
    max_instructions: Option<usize>,
) -> Result<Option<usize>, CodecError> {
    if let Some(budget) = max_instructions {
        if budget == 0 {
            return Err(CodecError::InstructionLimitExceeded);
        }
        if limits.max_variables == Some(1) {
            if let Some(p) = pid.to_usize() {
                if p > budget {
                    return Err(CodecError::InstructionLimitExceeded);
                }
                return Ok(None);
            }
            return Err(CodecError::InstructionLimitExceeded);
        }
    }
    Ok(max_instructions)
}

struct FlatDecodeState {
    total: u32,
    deltas: u64,
    maximum: Option<u64>,
    delta_limit: Option<u64>,
    alphabet: Alphabet,
    budget: Option<usize>,
    result: Vec<Node>,
}

impl FlatDecodeState {
    #[inline]
    fn step<C: CodecCursor>(&mut self, cursor: &mut C) -> Result<(), CodecError> {
        if let Some(b) = self.budget {
            if self.result.len() == b {
                return Err(CodecError::InstructionLimitExceeded);
            }
        }
        cursor.sub_one();
        let choice = cursor.div_rem_radix(self.alphabet.len() as u64);
        let sid = self.alphabet[choice as usize];
        let (row, next_total) = read_roles(cursor, shape_of(sid), self.total, &[], self.maximum);
        self.total = next_total;
        self.result.push(Node::Ordinary(row));
        if (sid & 1) != 0 {
            self.deltas += 1;
            if Some(self.deltas) == self.delta_limit {
                self.alphabet = build_alphabet(self.maximum, false, false);
            }
        }
        Ok(())
    }
}

fn decode_flat(pid: &Nat, limits: &Limits, budget: Option<usize>) -> Result<Vec<Node>, CodecError> {
    let maximum = limits.max_variables;
    let delta_limit = limits.max_deltas;
    let mut st = FlatDecodeState {
        total: 0,
        deltas: 0,
        maximum,
        delta_limit,
        alphabet: build_alphabet(maximum, delta_limit != Some(0), false),
        budget,
        result: Vec::new(),
    };
    let mut c128 = if let Some(v) = pid.to_u128() {
        v
    } else {
        let mut cursor = pid.clone();
        while cursor.bit_len() > 128 {
            st.step(&mut cursor)?;
        }
        cursor.to_u128().expect("cursor fits in u128")
    };
    while c128 != 0 {
        st.step(&mut c128)?;
    }
    Ok(st.result)
}

struct EventDecodeState {
    total: u32,
    deltas: u64,
    children: u64,
    blocked: Vec<u32>,
    stack: Vec<SmallVec<[u32; 2]>>,
    first: bool,
    emitted: usize,
}

impl EventDecodeState {
    #[inline]
    fn step<C, F>(
        &mut self,
        cursor: &mut C,
        limits: &Limits,
        budget: Option<usize>,
        sink: &mut F,
    ) -> Result<(), CodecError>
    where
        C: CodecCursor,
        F: FnMut(Event) -> Result<(), CodecError>,
    {
        let capacity = limits
            .max_variables
            .map(|m| m - (self.blocked.len() as u64));
        let allow_calls = limits
            .max_depth
            .is_none_or(|d| (self.stack.len() as u64) < d)
            && limits.max_children.is_none_or(|c| self.children < c);
        let allow_deltas = limits.max_deltas.is_none_or(|d| self.deltas < d);
        let alphabet = build_alphabet(capacity, allow_deltas, allow_calls);
        let has_return = !self.stack.is_empty() && !self.first;
        let radix = (alphabet.len() + usize::from(has_return)) as u64;
        if !self.first {
            cursor.sub_one();
        }
        let choice = cursor.div_rem_radix(radix);
        if choice as usize == alphabet.len() {
            let controls = self.stack.pop().expect("stack non-empty on RETURN");
            for v in controls {
                remove_sorted(&mut self.blocked, v);
            }
            cursor.add_one();
            self.first = false;
            return sink(Event::Return);
        }
        if let Some(b) = budget {
            if self.emitted == b {
                return Err(CodecError::InstructionLimitExceeded);
            }
            self.emitted += 1;
        }
        let sid = alphabet[choice as usize];
        let (row, next_total) = read_roles(
            cursor,
            shape_of(sid),
            self.total,
            &self.blocked,
            limits.max_variables,
        );
        self.total = next_total;
        if sid < 18 {
            self.deltas += u64::from(sid & 1);
            self.first = false;
            sink(Event::Ordinary(row))
        } else {
            let mut controls: SmallVec<[u32; 2]> = SmallVec::new();
            controls.extend(row.sources.iter().copied());
            controls.extend(row.targets.iter().copied());
            for &v in &controls {
                insert_sorted(&mut self.blocked, v);
            }
            self.stack.push(controls);
            self.children += 1;
            self.first = true;
            sink(Event::Call(row))
        }
    }
}

/// Stream decoded events (`Ordinary`, `Call`, `Return`).
/// Explicit returns are emitted; trailing EOF closures are omitted (unless `emit_eof_returns`).
pub fn decode_events_with<F>(
    pid: &Nat,
    limits: &Limits,
    max_instructions: Option<usize>,
    emit_eof_returns: bool,
    mut sink: F,
) -> Result<(), CodecError>
where
    F: FnMut(Event) -> Result<(), CodecError>,
{
    if pid.is_zero() {
        return Err(CodecError::InvalidPid("PID must be >= 1".to_string()));
    }
    limits.validate()?;
    let budget = check_v1_budget(pid, limits, max_instructions)?;

    let mut st = EventDecodeState {
        total: 0,
        deltas: 0,
        children: 0,
        blocked: Vec::new(),
        stack: Vec::new(),
        first: false,
        emitted: 0,
    };
    let mut c128 = if let Some(v) = pid.to_u128() {
        v
    } else {
        let mut cursor = pid.clone();
        while cursor.bit_len() > 128 {
            st.step(&mut cursor, limits, budget, &mut sink)?;
        }
        cursor.to_u128().expect("cursor fits in u128")
    };
    while c128 != 0 || st.first {
        st.step(&mut c128, limits, budget, &mut sink)?;
    }

    if emit_eof_returns {
        for _ in 0..st.stack.len() {
            sink(Event::Return)?;
        }
    }
    Ok(())
}

/// Decode a PID under `Limits` into an AST (`Vec<Node>`).
pub fn decode(
    pid: &Nat,
    limits: &Limits,
    max_instructions: Option<usize>,
) -> Result<Vec<Node>, CodecError> {
    if pid.is_zero() {
        return Err(CodecError::InvalidPid("PID must be >= 1".to_string()));
    }
    limits.validate()?;
    let budget = check_v1_budget(pid, limits, max_instructions)?;
    if limits.is_flat() {
        return decode_flat(pid, limits, budget);
    }

    let mut bodies: Vec<Vec<Node>> = vec![Vec::new()];
    let mut headers: Vec<Row> = Vec::new();
    decode_events_with(pid, limits, budget, false, |ev| {
        match ev {
            Event::Ordinary(row) => {
                bodies.last_mut().unwrap().push(Node::Ordinary(row));
            }
            Event::Call(header) => {
                headers.push(header);
                bodies.push(Vec::new());
            }
            Event::Return => {
                let body = bodies.pop().unwrap();
                let header = headers.pop().unwrap();
                bodies.last_mut().unwrap().push(Node::Call { header, body });
            }
        }
        Ok(())
    })?;

    while let Some(header) = headers.pop() {
        let body = bodies.pop().unwrap();
        bodies.last_mut().unwrap().push(Node::Call { header, body });
    }
    Ok(bodies.pop().unwrap())
}

struct EncoderState {
    limits: Limits,
    result: Nat,
    weight: Nat,
    deltas: u64,
    children: u64,
    labels: BTreeMap<u32, u32>,
    label_order: Vec<u32>,
    blocked: Vec<u32>,
    stack: Vec<SmallVec<[u32; 2]>>,
    first: bool,
}

impl EncoderState {
    fn new(limits: Limits) -> Self {
        Self {
            limits,
            result: Nat::ZERO,
            weight: Nat::ONE,
            deltas: 0,
            children: 0,
            labels: BTreeMap::new(),
            label_order: Vec::new(),
            blocked: Vec::new(),
            stack: Vec::new(),
            first: false,
        }
    }

    fn rank_roles(&mut self, row: &Row) -> Result<(Nat, Nat), CodecError> {
        let mut total = self.labels.len() as u32;
        let mut rank = Nat::ZERO;
        let mut weight = Nat::ONE;
        let mut available = total - (self.blocked.len() as u32);
        let mut previous: SmallVec<[u32; 6]> = SmallVec::new();
        let groups = [&row.sources, &row.guards, &row.targets];
        let maximum = self.limits.max_variables;

        for group in groups {
            let mut old: SmallVec<[u32; 2]> = SmallVec::new();
            let mut fresh: SmallVec<[u32; 2]> = SmallVec::new();
            for &v in group {
                if let Some(&idx) = self.labels.get(&v) {
                    if self.blocked.binary_search(&idx).is_ok() {
                        return Err(CodecError::InvalidTree(
                            "ancestor controls are inaccessible".to_string(),
                        ));
                    }
                    old.push(idx);
                } else {
                    fresh.push(v);
                }
            }
            old.sort_unstable();
            fresh.sort_unstable();

            if let Some(max_v) = maximum {
                if (total as u64) + (fresh.len() as u64) > max_v {
                    return Err(CodecError::IncompatibleSublanguage(
                        "variable limit exceeded".to_string(),
                    ));
                }
            }

            let mut start: u32 = 0;
            let mut remaining = group.len() as u64;
            for &variable in &old {
                let position = variable
                    - (bisect_left(&self.blocked, variable) as u32)
                    - (bisect_left(&previous, variable) as u32);
                let can_fresh = maximum.is_none_or(|m| m - (total as u64) >= remaining);
                let mut last = (available - start) as u64;
                if let Some(max_v) = maximum {
                    let cut = remaining.saturating_sub(1 + (max_v - (total as u64)));
                    last -= cut;
                }
                let radix = last + u64::from(can_fresh);
                let choice = (position - start) as u64 + u64::from(can_fresh);
                if choice >= radix {
                    return Err(CodecError::IncompatibleSublanguage(
                        "operand is outside the available alphabet".to_string(),
                    ));
                }
                if choice != 0 {
                    let term = weight.mul_ref(&Nat::from_u64(choice));
                    rank = rank.add_ref(&term);
                }
                weight = weight.mul_ref(&Nat::from_u64(radix));
                start = position + 1;
                remaining -= 1;
            }
            if !fresh.is_empty() {
                let mut radix = (available - start + 1) as u64;
                if let Some(max_v) = maximum {
                    let cut = remaining.saturating_sub(1 + (max_v - (total as u64)));
                    radix -= cut;
                }
                weight = weight.mul_ref(&Nat::from_u64(radix));
            }
            for v in fresh {
                self.labels.insert(v, total);
                self.label_order.push(v);
                total += 1;
            }
            available -= old.len() as u32;
            if !old.is_empty() {
                previous.extend(old);
                previous.sort_unstable();
            }
        }
        Ok((rank, weight))
    }

    fn push_event(&mut self, event: &Event) -> Result<(), CodecError> {
        let capacity = self
            .limits
            .max_variables
            .map(|m| m - (self.blocked.len() as u64));
        let allow_calls = self
            .limits
            .max_depth
            .is_none_or(|d| (self.stack.len() as u64) < d)
            && self.limits.max_children.is_none_or(|c| self.children < c);
        let allow_deltas = self.limits.max_deltas.is_none_or(|d| self.deltas < d);
        let alphabet = build_alphabet(capacity, allow_deltas, allow_calls);
        let has_return = !self.stack.is_empty() && !self.first;
        let radix = (alphabet.len() + usize::from(has_return)) as u64;

        match event {
            Event::Return => {
                if !has_return {
                    return Err(CodecError::InvalidTree("unexpected RETURN".to_string()));
                }
                self.weight = self.weight.mul_ref(&Nat::from_u64(radix));
                let controls = self.stack.pop().unwrap();
                for v in controls {
                    remove_sorted(&mut self.blocked, v);
                }
                self.first = false;
                Ok(())
            }
            Event::Ordinary(row) | Event::Call(row) => {
                row.validate_disjoint()?;
                let is_call = matches!(event, Event::Call(_));
                let sid = shape_id(
                    is_call,
                    row.sources.len(),
                    row.guards.len(),
                    row.targets.len(),
                )
                .ok_or_else(|| CodecError::InvalidTree("invalid instruction shape".to_string()))?;
                let pos = alphabet.iter().position(|&x| x == sid).ok_or_else(|| {
                    CodecError::IncompatibleSublanguage(
                        "instruction is outside this sublanguage".to_string(),
                    )
                })?;
                let digit = (pos as u64) + u64::from(!self.first);
                if digit != 0 {
                    let term = self.weight.mul_ref(&Nat::from_u64(digit));
                    self.result = self.result.add_ref(&term);
                }
                self.weight = self.weight.mul_ref(&Nat::from_u64(radix));

                let (op_digit, op_weight) = self.rank_roles(row)?;
                if !op_digit.is_zero() {
                    let term = self.weight.mul_ref(&op_digit);
                    self.result = self.result.add_ref(&term);
                }
                self.weight = self.weight.mul_ref(&op_weight);

                if is_call {
                    let mut controls: SmallVec<[u32; 2]> = SmallVec::new();
                    for &v in row.sources.iter().chain(row.targets.iter()) {
                        let idx = self.labels[&v];
                        controls.push(idx);
                        insert_sorted(&mut self.blocked, idx);
                    }
                    self.stack.push(controls);
                    self.children += 1;
                    self.first = true;
                } else {
                    self.deltas += u64::from(sid & 1);
                    self.first = false;
                }
                Ok(())
            }
        }
    }
}

fn stream_tree_events<F>(nodes: &[Node], sink: &mut F) -> Result<(), CodecError>
where
    F: FnMut(Event) -> Result<(), CodecError>,
{
    if nodes.is_empty() {
        return Err(CodecError::InvalidTree(
            "each program body must be nonempty".to_string(),
        ));
    }
    let mut stack: Vec<(&[Node], usize)> = vec![(nodes, 0)];
    let mut pending_returns: usize = 0;

    while let Some((slice, idx)) = stack.last_mut() {
        if *idx == slice.len() {
            stack.pop();
            if !stack.is_empty() {
                pending_returns += 1;
            }
            continue;
        }
        while pending_returns > 0 {
            sink(Event::Return)?;
            pending_returns -= 1;
        }
        let node = &slice[*idx];
        *idx += 1;
        match node {
            Node::Ordinary(row) => sink(Event::Ordinary(row.clone()))?,
            Node::Call { header, body } => {
                if body.is_empty() {
                    return Err(CodecError::InvalidTree(
                        "each program body must be nonempty".to_string(),
                    ));
                }
                sink(Event::Call(header.clone()))?;
                stack.push((body, 0));
            }
        }
    }
    Ok(())
}

/// Encode an AST into `(pid, index_to_original_label)` under `limits`.
pub fn encode(nodes: &[Node], limits: &Limits) -> Result<(Nat, Vec<u32>), CodecError> {
    limits.validate()?;
    let mut enc = EncoderState::new(*limits);
    stream_tree_events(nodes, &mut |ev| enc.push_event(&ev))?;
    Ok((enc.result, enc.label_order))
}

/// Streaming translation between sublanguages without building an AST.
pub fn translate(pid: &Nat, source: &Limits, target: &Limits) -> Result<Nat, CodecError> {
    source.validate()?;
    target.validate()?;
    let mut enc = EncoderState::new(*target);
    decode_events_with(pid, source, None, false, |ev| enc.push_event(&ev))?;
    Ok(enc.result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::BitBudget;

    #[test]
    fn roundtrip_96_128_256_bit_and_u128_handoff_boundaries() {
        let budget = BitBudget::default();
        let p2 = |k: u64| Nat::from_u64(2).pow_u64_budget(k, &budget).unwrap();
        let pids = [
            Nat::ONE,
            Nat::from_u64(u64::MAX),
            Nat::from_u128(u64::MAX as u128 + 1),
            p2(95).add_u64(0x1234_5678_9ABC_DEF1),
            p2(127).add_u64(0xDEAD_BEEF_CAFE_BABE),
            Nat::from_u128(u128::MAX),
            p2(128).add_u64(1),
            p2(128).add_u64(0x7FFF_FFFF_FFFF_FFFF),
            p2(255).add_ref(&p2(129)).add_u64(0xF00D_CAFE_1337_4242),
        ];
        let lims = [
            Limits::default(),
            Limits::l0(),
            Limits::d0(),
            Limits {
                max_depth: Some(0),
                max_deltas: Some(2),
                max_variables: Some(6),
                max_children: None,
            },
            Limits {
                max_depth: Some(2),
                max_deltas: Some(3),
                max_variables: Some(8),
                max_children: Some(4),
            },
        ];
        for pid in &pids {
            for lim in &lims {
                let tree = decode(pid, lim, None).unwrap();
                let (re_pid, _) = encode(&tree, lim).unwrap();
                assert_eq!(&re_pid, pid, "roundtrip failed for pid={pid} lim={lim:?}");

                // Verify streaming event decoder matches AST encoder too.
                let mut enc = EncoderState::new(*lim);
                decode_events_with(pid, lim, None, false, |ev| enc.push_event(&ev)).unwrap();
                assert_eq!(&enc.result, pid);
            }
        }
    }

    #[test]
    fn limits_l1h1_d0_valid_and_non_flat() {
        let lim = Limits::l1h1_d0();
        assert!(lim.validate().is_ok());
        assert!(!lim.is_flat());
        assert_eq!(lim.max_depth, Some(1));
        assert_eq!(lim.max_deltas, Some(0));
        assert_eq!(lim.max_variables, None);
        assert_eq!(lim.max_children, Some(1));
    }
}
