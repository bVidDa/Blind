//! Standard `bbchallenge` Turing machine parser and ultra-fast exact simulator
//! with mathematically sound `PeriodicCycler` and `TranslatedCycler` certification.
//!
//! Zero-float (`u8`/`u64`/`i64` exact arithmetic only).

use std::collections::{HashMap, VecDeque};

use serde::{Deserialize, Serialize};

/// Head movement direction on the doubly-infinite tape.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Dir {
    Left,
    Right,
}

impl Dir {
    #[must_use]
    pub const fn delta(self) -> i64 {
        match self {
            Self::Left => -1,
            Self::Right => 1,
        }
    }

    #[must_use]
    pub const fn as_char(self) -> char {
        match self {
            Self::Left => 'L',
            Self::Right => 'R',
        }
    }
}

/// Single Turing machine transition `(write, dir, next_state)`.
///
/// When `next_state` is `None`, the transition halts. If `is_undefined` is `true`
/// (parsed from `---` or `...`), halting leaves the current tape cell unmodified.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Transition {
    pub write: u8,
    pub dir: Dir,
    pub next_state: Option<u8>,
    pub is_undefined: bool,
}

impl Transition {
    /// Format as canonical 3-character `bbchallenge` transition token.
    #[must_use]
    pub fn canonical_token(self) -> String {
        if self.is_undefined {
            return "---".to_owned();
        }
        let next_ch = match self.next_state {
            None => 'Z',
            Some(q) => char::from(b'A' + q),
        };
        format!("{}{}{}", self.write, self.dir.as_char(), next_ch)
    }
}

/// Validated `bbchallenge` Turing machine (supports `BB(2)`..`BB(6)+` and multi-symbol `3x3`, etc.).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TuringMachine {
    pub num_states: u8,
    pub num_symbols: u8,
    /// `table[state][symbol]` gives the transition for `(state, symbol)`.
    pub table: Vec<Vec<Transition>>,
}

impl TuringMachine {
    /// Parse a standard `bbchallenge` underscore-separated TM specification.
    ///
    /// Examples:
    /// - `1RB1LE_1LC0RB_1RD1LA_1LA1RZ_1RE0RA` (`BB(5)`)
    /// - `1RB1LB_1LA0LC_1RH1LD_1RD0RA` (`BB(4)` champion, 107 steps)
    /// - `1RB2LB1LC_1LA2RB1RB_1RZ2LA0LC` (`3x3` 3-symbol TM)
    /// - `---` or `...` for undefined halt transitions.
    pub fn parse(spec: &str) -> Result<Self, String> {
        let cleaned = spec.trim();
        if cleaned.is_empty() {
            return Err("Turing machine specification must not be empty".to_owned());
        }
        let rows: Vec<&str> = cleaned.split('_').collect();
        if rows.is_empty() || rows.len() > 25 {
            return Err(format!("unsupported state count: {}", rows.len()));
        }
        let num_states = u8::try_from(rows.len())
            .map_err(|_| format!("unsupported state count: {}", rows.len()))?;

        let row_len = rows[0].len();
        if row_len < 6 || !row_len.is_multiple_of(3) {
            return Err(format!(
                "each state row must have 3*K ASCII chars (K >= 2), got {row_len}"
            ));
        }
        let num_symbols_usize = row_len / 3;
        if num_symbols_usize > 10 {
            return Err(format!("unsupported symbol count: {num_symbols_usize}"));
        }
        let num_symbols = u8::try_from(num_symbols_usize)
            .map_err(|_| format!("unsupported symbol count: {num_symbols_usize}"))?;

        let mut table = Vec::with_capacity(rows.len());
        for (s_idx, row) in rows.iter().enumerate() {
            if !row.is_ascii() {
                return Err(format!("row {s_idx} contains non-ASCII characters"));
            }
            if row.len() != row_len {
                return Err(format!(
                    "row {s_idx} length {} does not match expected {row_len}",
                    row.len()
                ));
            }
            let bytes = row.as_bytes();
            let mut tr_row = Vec::with_capacity(num_symbols_usize);
            for sym in 0..num_symbols_usize {
                let tok = &row[3 * sym..3 * sym + 3];
                if tok == "---" || tok == "..." {
                    tr_row.push(Transition {
                        write: u8::try_from(sym).unwrap_or(0),
                        dir: Dir::Right,
                        next_state: None,
                        is_undefined: true,
                    });
                    continue;
                }
                let w_byte = bytes[3 * sym];
                let d_byte = bytes[3 * sym + 1];
                let n_byte = bytes[3 * sym + 2].to_ascii_uppercase();

                if !w_byte.is_ascii_digit() {
                    return Err(format!(
                        "invalid write symbol '{}' in token '{tok}'",
                        char::from(w_byte)
                    ));
                }
                let write = w_byte - b'0';
                if write >= num_symbols {
                    return Err(format!(
                        "write symbol {write} out of range for {num_symbols}-symbol TM in '{tok}'"
                    ));
                }

                let dir = match d_byte.to_ascii_uppercase() {
                    b'L' => Dir::Left,
                    b'R' => Dir::Right,
                    _ => {
                        return Err(format!(
                            "invalid direction '{}' in token '{tok}'",
                            char::from(d_byte)
                        ));
                    }
                };

                let next_state = if n_byte == b'Z'
                    || n_byte == b'-'
                    || n_byte == b'.'
                    || (n_byte == b'H' && num_states <= 7)
                {
                    None
                } else if n_byte.is_ascii_uppercase() {
                    let cand = n_byte - b'A';
                    if cand >= num_states {
                        return Err(format!(
                            "next state '{}' out of range for {num_states}-state TM in '{tok}'",
                            char::from(n_byte)
                        ));
                    }
                    Some(cand)
                } else {
                    return Err(format!(
                        "invalid next state '{}' in token '{tok}'",
                        char::from(n_byte)
                    ));
                };

                tr_row.push(Transition {
                    write,
                    dir,
                    next_state,
                    is_undefined: false,
                });
            }
            table.push(tr_row);
        }

        let tm = Self {
            num_states,
            num_symbols,
            table,
        };
        tm.validate()?;
        Ok(tm)
    }

    /// Validate structural consistency of the transition table.
    pub fn validate(&self) -> Result<(), String> {
        if self.num_states == 0 || self.num_states > 25 {
            return Err(format!("invalid num_states: {}", self.num_states));
        }
        if self.num_symbols < 2 || self.num_symbols > 10 {
            return Err(format!("invalid num_symbols: {}", self.num_symbols));
        }
        if self.table.len() != usize::from(self.num_states) {
            return Err(format!(
                "table rows {} != num_states {}",
                self.table.len(),
                self.num_states
            ));
        }
        for (q, row) in self.table.iter().enumerate() {
            if row.len() != usize::from(self.num_symbols) {
                return Err(format!(
                    "table[{q}] len {} != num_symbols {}",
                    row.len(),
                    self.num_symbols
                ));
            }
            for (s, tr) in row.iter().enumerate() {
                if tr.write >= self.num_symbols {
                    return Err(format!(
                        "table[{q}][{s}].write {} >= num_symbols {}",
                        tr.write, self.num_symbols
                    ));
                }
                if let Some(ns) = tr.next_state {
                    if ns >= self.num_states {
                        return Err(format!(
                            "table[{q}][{s}].next_state {ns} >= num_states {}",
                            self.num_states
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Format into canonical `bbchallenge` string (`Z` for explicit halts, `---` for undefined).
    #[must_use]
    pub fn canonical_spec(&self) -> String {
        let mut rows = Vec::with_capacity(self.table.len());
        for row in &self.table {
            let mut s = String::with_capacity(row.len() * 3);
            for tr in row {
                s.push_str(&tr.canonical_token());
            }
            rows.push(s);
        }
        rows.join("_")
    }

    /// Fetch transition for `(state, symbol)`.
    #[must_use]
    #[inline]
    pub fn transition(&self, state: u8, sym: u8) -> Transition {
        self.table[usize::from(state)][usize::from(sym)]
    }
}

/// Exact outcome of [`simulate_tm`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SimOutcome {
    /// Machine halted at step `steps` with `ones` non-zero `1`-symbols on the tape.
    Halted { steps: u64, ones: u64 },
    /// Exact full-configuration `(state, head, full_tape)` recurrence: never halts.
    PeriodicCycler { preperiod: u64, period: u64 },
    /// Exact inductive translated cycler drifting by `shift != 0` every `period` steps: never halts.
    TranslatedCycler {
        preperiod: u64,
        period: u64,
        shift: i64,
        checked_window: usize,
    },
    /// Still running without certified cycle after `steps` steps.
    Running { steps: u64 },
}

/// Unnormalized zipper configuration matching Lean 4's `TMConfig` representation.
///
/// - `left[0]` is immediately to the left of the head (`head_pos - 1`).
/// - `right[0]` is immediately to the right of the head (`head_pos + 1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ZipperConfig {
    pub state: u8,
    pub left: Vec<u8>,
    pub head: u8,
    pub right: Vec<u8>,
    pub halted: bool,
}

impl ZipperConfig {
    /// Initial blank-tape configuration in state `A` (`0`).
    #[must_use]
    pub fn init() -> Self {
        Self {
            state: 0,
            left: Vec::new(),
            head: 0,
            right: Vec::new(),
            halted: false,
        }
    }

    /// Execute one exact step matching Lean 4 `tmStep` (no trailing-zero stripping on push).
    pub fn step(&mut self, tm: &TuringMachine) {
        if self.halted {
            return;
        }
        let tr = tm.transition(self.state, self.head);
        let Some(ns) = tr.next_state else {
            self.halted = true;
            return;
        };
        let w = tr.write;
        match tr.dir {
            Dir::Left => {
                let h_next = if self.left.is_empty() {
                    0
                } else {
                    self.left.remove(0)
                };
                self.right.insert(0, w);
                self.head = h_next;
                self.state = ns;
            }
            Dir::Right => {
                let h_next = if self.right.is_empty() {
                    0
                } else {
                    self.right.remove(0)
                };
                self.left.insert(0, w);
                self.head = h_next;
                self.state = ns;
            }
        }
    }
}

/// Fast O(1)-per-step deque-backed tape for high-speed exact simulation.
#[derive(Clone)]
pub(crate) struct FastTape {
    cells: VecDeque<u8>,
    origin: i64,
    pub(crate) state: u8,
    pub(crate) head: i64,
    pub(crate) ones: u64,
    pub(crate) min_visited: i64,
    pub(crate) max_visited: i64,
}

impl FastTape {
    pub(crate) fn new() -> Self {
        let mut cells = VecDeque::with_capacity(64);
        cells.push_back(0);
        Self {
            cells,
            origin: 0,
            state: 0,
            head: 0,
            ones: 0,
            min_visited: 0,
            max_visited: 0,
        }
    }

    #[inline]
    pub(crate) fn read(&self, pos: i64) -> u8 {
        if pos < self.origin {
            return 0;
        }
        let idx = usize::try_from(pos - self.origin).unwrap_or(usize::MAX);
        self.cells.get(idx).copied().unwrap_or(0)
    }

    #[inline]
    fn write_at_head(&mut self, val: u8) {
        let idx = usize::try_from(self.head - self.origin).expect("head within tape");
        let old = self.cells[idx];
        if old != val {
            if old == 1 {
                self.ones -= 1;
            }
            if val == 1 {
                self.ones += 1;
            }
            self.cells[idx] = val;
        }
    }

    #[inline]
    fn ensure_head_in_bounds(&mut self) {
        while self.head < self.origin {
            self.cells.push_front(0);
            self.origin -= 1;
        }
        let end = self.origin + i64::try_from(self.cells.len()).expect("tape fits in i64");
        while self.head >= end {
            self.cells.push_back(0);
            if self.head < self.origin + i64::try_from(self.cells.len()).expect("tape fits in i64")
            {
                break;
            }
        }
    }

    /// Step once. Returns `true` if the machine halted on this step.
    #[inline]
    pub(crate) fn step(&mut self, tm: &TuringMachine) -> bool {
        let sym = self.read(self.head);
        let tr = tm.transition(self.state, sym);
        if tr.next_state.is_none() {
            if !tr.is_undefined {
                self.write_at_head(tr.write);
                self.head += tr.dir.delta();
                self.ensure_head_in_bounds();
            }
            return true;
        }
        self.write_at_head(tr.write);
        self.head += tr.dir.delta();
        self.ensure_head_in_bounds();
        if self.head < self.min_visited {
            self.min_visited = self.head;
        }
        if self.head > self.max_visited {
            self.max_visited = self.head;
        }
        self.state = tr.next_state.unwrap_or(0);
        false
    }

    /// Canonical trimmed snapshot `(state, head, first_nz_pos, trimmed_slice)` for exact equality.
    fn canonical_snapshot(&self) -> (u8, i64, i64, Vec<u8>) {
        let mut first = None;
        let mut last = 0usize;
        for (i, &v) in self.cells.iter().enumerate() {
            if v != 0 {
                if first.is_none() {
                    first = Some(i);
                }
                last = i;
            }
        }
        match first {
            None => (self.state, self.head, 0, Vec::new()),
            Some(f) => {
                let mut slice = Vec::with_capacity(last - f + 1);
                for &cell in self.cells.iter().take(last + 1).skip(f) {
                    slice.push(cell);
                }
                (
                    self.state,
                    self.head,
                    self.origin + i64::try_from(f).unwrap_or(0),
                    slice,
                )
            }
        }
    }

    /// Left half-tape from outermost non-zero symbol inward toward `head - 1`.
    pub(crate) fn trimmed_left_outer_to_head(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let mut started = false;
        let start = self.origin;
        let end = self.head;
        for pos in start..end {
            let v = self.read(pos);
            if !started && v == 0 {
                continue;
            }
            started = true;
            out.push(v);
        }
        out
    }

    /// Right half-tape from outermost non-zero symbol inward toward `head + 1`.
    pub(crate) fn trimmed_right_outer_to_head(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let mut started = false;
        let top = self.origin + i64::try_from(self.cells.len()).unwrap_or(0) - 1;
        let mut pos = top;
        while pos > self.head {
            let v = self.read(pos);
            if !started && v == 0 {
                pos -= 1;
                continue;
            }
            started = true;
            out.push(v);
            pos -= 1;
        }
        out
    }

    /// Convert to unnormalized Lean-compatible [`ZipperConfig`] covering `[min_visited, max_visited]`.
    pub(crate) fn to_zipper(&self) -> ZipperConfig {
        let mut left = Vec::new();
        let mut pos = self.head - 1;
        while pos >= self.min_visited {
            left.push(self.read(pos));
            pos -= 1;
        }
        let mut right = Vec::new();
        let mut rpos = self.head + 1;
        while rpos <= self.max_visited {
            right.push(self.read(rpos));
            rpos += 1;
        }
        ZipperConfig {
            state: self.state,
            left,
            head: self.read(self.head),
            right,
            halted: false,
        }
    }
}

/// Independently verify a [`SimOutcome::PeriodicCycler`] by exact replay of `preperiod + period`.
#[must_use]
pub fn verify_periodic_cycler(tm: &TuringMachine, preperiod: u64, period: u64) -> bool {
    if period == 0 {
        return false;
    }
    let mut tape = FastTape::new();
    for _ in 0..preperiod {
        if tape.step(tm) {
            return false;
        }
    }
    let snap0 = tape.canonical_snapshot();
    for _ in 0..period {
        if tape.step(tm) {
            return false;
        }
    }
    tape.canonical_snapshot() == snap0
}

/// Independently verify a [`SimOutcome::TranslatedCycler`] by exact replay with full boundary checks.
///
/// Mathematical soundness contract:
/// - For `shift > 0` (right-drifting):
///   1. Machine does not halt during `0..preperiod + period`.
///   2. At `preperiod`, every cell strictly right of `h0` is blank (`0`).
///   3. During `preperiod..preperiod + period`, let `min_rel = min(pos - h0) <= 0` and
///      `max_rel = max(pos - h0)`. Set `W = (-min_rel) as usize`.
///   4. At `preperiod + period`: `state == q0`, `head == h0 + shift`, `head_sym == head_sym(preperiod)`,
///      every cell strictly right of `h0 + shift` is blank (`0`), and for all `1 <= d <= W`,
///      `tape_after[h0 + shift - d] == tape_before[h0 - d]`.
/// - Symmetric exact contract for `shift < 0` (left-drifting).
///
/// Returns `Some(checked_window)` (`W`) if 100% verified, or `None` otherwise.
#[must_use]
pub fn verify_translated_cycler(
    tm: &TuringMachine,
    preperiod: u64,
    period: u64,
    shift: i64,
) -> Option<usize> {
    if period == 0 || shift == 0 {
        return None;
    }
    let mut tape = FastTape::new();
    for _ in 0..preperiod {
        if tape.step(tm) {
            return None;
        }
    }
    let q0 = tape.state;
    let h0 = tape.head;
    let h0_sym = tape.read(h0);

    // Verify blank half-tape beyond h0 in the direction of shift.
    let tape_end = tape.origin + i64::try_from(tape.cells.len()).ok()?;
    if shift > 0 {
        for pos in (h0 + 1)..tape_end {
            if tape.read(pos) != 0 {
                return None;
            }
        }
    } else {
        for pos in tape.origin..h0 {
            if tape.read(pos) != 0 {
                return None;
            }
        }
    }

    // Snapshot the tape before running `period` steps.
    let before_origin = tape.origin;
    let before_cells: Vec<u8> = tape.cells.iter().copied().collect();
    let read_before = |pos: i64| -> u8 {
        if pos < before_origin {
            return 0;
        }
        let idx = usize::try_from(pos - before_origin).unwrap_or(usize::MAX);
        before_cells.get(idx).copied().unwrap_or(0)
    };

    let mut min_rel = 0i64;
    let mut max_rel = 0i64;
    for _ in 0..period {
        if tape.step(tm) {
            return None;
        }
        let rel = tape.head - h0;
        if rel < min_rel {
            min_rel = rel;
        }
        if rel > max_rel {
            max_rel = rel;
        }
    }

    if tape.state != q0 || tape.head != h0 + shift || tape.read(tape.head) != h0_sym {
        return None;
    }

    let after_end = tape.origin + i64::try_from(tape.cells.len()).ok()?;
    if shift > 0 {
        // Every cell strictly right of h0 + shift must be 0.
        for pos in (h0 + shift + 1)..after_end {
            if tape.read(pos) != 0 {
                return None;
            }
        }
        let window = usize::try_from(-min_rel).ok()?;
        for d in 1..=window {
            let d_i64 = i64::try_from(d).ok()?;
            if tape.read(h0 + shift - d_i64) != read_before(h0 - d_i64) {
                return None;
            }
        }
        Some(window)
    } else {
        // Every cell strictly left of h0 + shift must be 0.
        for pos in tape.origin..(h0 + shift) {
            if tape.read(pos) != 0 {
                return None;
            }
        }
        let window = usize::try_from(max_rel).ok()?;
        for d in 1..=window {
            let d_i64 = i64::try_from(d).ok()?;
            if tape.read(h0 + shift + d_i64) != read_before(h0 + d_i64) {
                return None;
            }
        }
        Some(window)
    }
}

/// Fast forward-only check of a translated cycler starting from a live record `tape` (O(period)).
fn quick_check_translated_from_live(
    tm: &TuringMachine,
    live: &FastTape,
    period: u64,
    shift: i64,
) -> Option<usize> {
    if period == 0 || shift == 0 {
        return None;
    }
    let q0 = live.state;
    let h0 = live.head;
    let h0_sym = live.read(h0);
    let mut probe = live.clone();
    let mut min_rel = 0i64;
    let mut max_rel = 0i64;
    for _ in 0..period {
        if probe.step(tm) {
            return None;
        }
        let rel = probe.head - h0;
        if rel < min_rel {
            min_rel = rel;
        }
        if rel > max_rel {
            max_rel = rel;
        }
    }
    if probe.state != q0 || probe.head != h0 + shift || probe.read(probe.head) != h0_sym {
        return None;
    }
    let after_end = probe.origin + i64::try_from(probe.cells.len()).ok()?;
    if shift > 0 {
        for pos in (h0 + shift + 1)..after_end {
            if probe.read(pos) != 0 {
                return None;
            }
        }
        let window = usize::try_from(-min_rel).ok()?;
        for d in 1..=window {
            let d_i64 = i64::try_from(d).ok()?;
            if probe.read(h0 + shift - d_i64) != live.read(h0 - d_i64) {
                return None;
            }
        }
        Some(window)
    } else {
        for pos in probe.origin..(h0 + shift) {
            if probe.read(pos) != 0 {
                return None;
            }
        }
        let window = usize::try_from(max_rel).ok()?;
        for d in 1..=window {
            let d_i64 = i64::try_from(d).ok()?;
            if probe.read(h0 + shift + d_i64) != live.read(h0 + d_i64) {
                return None;
            }
        }
        Some(window)
    }
}

/// Run exact simulation of `tm` up to `max_steps`, detecting halting, exact periodic cycles,
/// and exact translated cyclers.
#[must_use]
pub fn simulate_tm(tm: &TuringMachine, max_steps: u64) -> SimOutcome {
    const SNAP_LIMIT: u64 = 30_000;
    const MAX_SNAP_SPAN: i64 = 512;
    const RECORD_HISTORY: usize = 32;
    const MAX_QUICK_PERIOD: u64 = 20_000;
    const SIG_LEN: usize = 8;

    #[derive(Clone, Copy)]
    struct RecordEntry {
        step: u64,
        head: i64,
        /// Minimum head reached since this record (for right records) or maximum (for left records).
        extreme_since: i64,
        /// First `SIG_LEN` tape cells immediately behind the head at this record.
        behind_sig: [u8; SIG_LEN],
    }

    let read_sig = |tape: &FastTape, is_right: bool| -> [u8; SIG_LEN] {
        let mut sig = [0u8; SIG_LEN];
        for (i, slot) in sig.iter_mut().enumerate() {
            let d = i64::try_from(i + 1).unwrap_or(1);
            *slot = if is_right {
                tape.read(tape.head - d)
            } else {
                tape.read(tape.head + d)
            };
        }
        sig
    };

    let mut tape = FastTape::new();
    let mut seen: HashMap<(u8, i64, i64, Vec<u8>), u64> = HashMap::new();
    seen.insert(tape.canonical_snapshot(), 0);

    let q_count = usize::from(tm.num_states);
    let mut right_records: Vec<Vec<RecordEntry>> = vec![Vec::new(); q_count];
    let mut left_records: Vec<Vec<RecordEntry>> = vec![Vec::new(); q_count];
    let init_rec = RecordEntry {
        step: 0,
        head: 0,
        extreme_since: 0,
        behind_sig: [0u8; SIG_LEN],
    };
    right_records[0].push(init_rec);
    left_records[0].push(init_rec);

    let mut max_pos_ever = 0i64;
    let mut min_pos_ever = 0i64;
    let mut min_since_right_rec = 0i64;
    let mut max_since_left_rec = 0i64;

    for step in 1..=max_steps {
        if tape.step(tm) {
            return SimOutcome::Halted {
                steps: step,
                ones: tape.ones,
            };
        }

        if tape.head < min_since_right_rec {
            min_since_right_rec = tape.head;
        }
        if tape.head > max_since_left_rec {
            max_since_left_rec = tape.head;
        }

        // Exact periodic cycle detection (bounded memory, zero hash-collision risk).
        if step <= SNAP_LIMIT && (tape.max_visited - tape.min_visited) <= MAX_SNAP_SPAN {
            let snap = tape.canonical_snapshot();
            if let Some(&prev) = seen.get(&snap) {
                let period = step - prev;
                if verify_periodic_cycler(tm, prev, period) {
                    return SimOutcome::PeriodicCycler {
                        preperiod: prev,
                        period,
                    };
                }
            } else {
                seen.insert(snap, step);
            }
        }

        // Record-breaker translated cycler detection (O(1) signature filter + forward check).
        if tape.head > max_pos_ever {
            max_pos_ever = tape.head;
            for recs in &mut right_records {
                for r in recs.iter_mut() {
                    if min_since_right_rec < r.extreme_since {
                        r.extreme_since = min_since_right_rec;
                    }
                }
            }
            let cur_sig = read_sig(&tape, true);
            let q = usize::from(tape.state);
            for rec in right_records[q].iter().rev() {
                let period = step - rec.step;
                let shift = tape.head - rec.head;
                if period == 0 || shift <= 0 || period > MAX_QUICK_PERIOD {
                    continue;
                }
                let est_w = usize::try_from((rec.head - rec.extreme_since).max(0)).unwrap_or(0);
                let check_len = est_w.min(SIG_LEN);
                if cur_sig[..check_len] != rec.behind_sig[..check_len] {
                    continue;
                }
                if quick_check_translated_from_live(tm, &tape, period, shift).is_some() {
                    // Try exact verification from earliest `rec.step`, or fallback to `step`.
                    if let Some(w) = verify_translated_cycler(tm, rec.step, period, shift) {
                        return SimOutcome::TranslatedCycler {
                            preperiod: rec.step,
                            period,
                            shift,
                            checked_window: w,
                        };
                    }
                    if let Some(w) = verify_translated_cycler(tm, step, period, shift) {
                        return SimOutcome::TranslatedCycler {
                            preperiod: step,
                            period,
                            shift,
                            checked_window: w,
                        };
                    }
                }
            }
            if right_records[q].len() >= RECORD_HISTORY {
                right_records[q].remove(0);
            }
            right_records[q].push(RecordEntry {
                step,
                head: tape.head,
                extreme_since: tape.head,
                behind_sig: cur_sig,
            });
            min_since_right_rec = tape.head;
        } else if tape.head < min_pos_ever {
            min_pos_ever = tape.head;
            for recs in &mut left_records {
                for r in recs.iter_mut() {
                    if max_since_left_rec > r.extreme_since {
                        r.extreme_since = max_since_left_rec;
                    }
                }
            }
            let cur_sig = read_sig(&tape, false);
            let q = usize::from(tape.state);
            for rec in left_records[q].iter().rev() {
                let period = step - rec.step;
                let shift = tape.head - rec.head;
                if period == 0 || shift >= 0 || period > MAX_QUICK_PERIOD {
                    continue;
                }
                let est_w = usize::try_from((rec.extreme_since - rec.head).max(0)).unwrap_or(0);
                let check_len = est_w.min(SIG_LEN);
                if cur_sig[..check_len] != rec.behind_sig[..check_len] {
                    continue;
                }
                if quick_check_translated_from_live(tm, &tape, period, shift).is_some() {
                    if let Some(w) = verify_translated_cycler(tm, rec.step, period, shift) {
                        return SimOutcome::TranslatedCycler {
                            preperiod: rec.step,
                            period,
                            shift,
                            checked_window: w,
                        };
                    }
                    if let Some(w) = verify_translated_cycler(tm, step, period, shift) {
                        return SimOutcome::TranslatedCycler {
                            preperiod: step,
                            period,
                            shift,
                            checked_window: w,
                        };
                    }
                }
            }
            if left_records[q].len() >= RECORD_HISTORY {
                left_records[q].remove(0);
            }
            left_records[q].push(RecordEntry {
                step,
                head: tape.head,
                extreme_since: tape.head,
                behind_sig: cur_sig,
            });
            max_since_left_rec = tape.head;
        }
    }

    SimOutcome::Running { steps: max_steps }
}

/// Extract exact unnormalized zipper configuration at step `steps` (returns `None` if halted).
#[must_use]
pub fn zipper_at_step(tm: &TuringMachine, steps: u64) -> Option<ZipperConfig> {
    let mut tape = FastTape::new();
    for _ in 0..steps {
        if tape.step(tm) {
            return None;
        }
    }
    Some(tape.to_zipper())
}
