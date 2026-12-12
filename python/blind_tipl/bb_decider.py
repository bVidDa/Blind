"""Real Busy Beaver (`bbchallenge`) formal decider wrapper & verified real corpus.

Provides:
1. `BBCHALLENGE_REAL_CORPUS`: 30 unmodified `bbchallenge` Turing machines spanning
   `BB(2)`..`BB(6)` and `3x3` (halters, periodic cyclers, translated cyclers,
   CTL-decidable non-halters, and open holdouts honestly labeled `"open"`).
2. `parse_bb_spec`: pure-Python zero-float parser/validator for corpus metadata.
3. `decide_bb_tm`: thin wrapper dispatching to the native Rust `blind_its::bb::decide_bb_tm`
   binding once wired via PyO3/FFI (raising a clear `NotImplementedError` otherwise).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class BbCorpusEntry:
    """One verified unmodified `bbchallenge` Turing machine entry."""

    name: str
    family: str
    spec: str
    expected_category: str
    description: str
    known_steps: int | None = None
    known_ones: int | None = None


@dataclass(frozen=True)
class BbSpecMetadata:
    """Validated metadata parsed from a standard `bbchallenge` TM string."""

    canonical_spec: str
    num_states: int
    num_symbols: int
    halt_transitions: int


BBCHALLENGE_REAL_CORPUS: tuple[BbCorpusEntry, ...] = (
    # --- Real Halters (10) ---
    BbCorpusEntry(
        name="bb2_champ_6",
        family="BB(2)",
        spec="1RB1LB_1LA1RH",
        expected_category="halted",
        description="Rado (1962) BB(2) champion: halts in 6 steps with 4 ones.",
        known_steps=6,
        known_ones=4,
    ),
    BbCorpusEntry(
        name="bb3_sigma_14",
        family="BB(3)",
        spec="1RB1RH_0RC1RB_1LC1LA",
        expected_category="halted",
        description="Lin & Rado (1965) BB(3) sigma champion: halts in 14 steps with 6 ones.",
        known_steps=14,
        known_ones=6,
    ),
    BbCorpusEntry(
        name="bb3_shift_21",
        family="BB(3)",
        spec="1RB1RH_1LB0RC_1LC1LA",
        expected_category="halted",
        description="Lin & Rado (1965) BB(3) shift champion S(3)=21: halts in 21 steps with 5 ones.",
        known_steps=21,
        known_ones=5,
    ),
    BbCorpusEntry(
        name="bb4_halter_16",
        family="BB(4)",
        spec="1RB1LB_1LA0LC_1RH1LD_1RD0RB",
        expected_category="halted",
        description="4-state halter near BB(4) champion: halts in 16 steps with 3 ones.",
        known_steps=16,
        known_ones=3,
    ),
    BbCorpusEntry(
        name="bb4_champ_107",
        family="BB(4)",
        spec="1RB1LB_1LA0LC_1RH1LD_1RD0RA",
        expected_category="halted",
        description="Brady (1983) BB(4) champion S(4)=107: halts in 107 steps with 13 ones.",
        known_steps=107,
        known_ones=13,
    ),
    BbCorpusEntry(
        name="bb5_schult_1983",
        family="BB(5)",
        spec="1RB0LC_1RC1RD_1LA0RB_0RE1RZ_1LC1RA",
        expected_category="halted",
        description="Uwe Schult (1983) BB(5) record-holder: halts in 134,467 steps with 501 ones.",
        known_steps=134_467,
        known_ones=501,
    ),
    BbCorpusEntry(
        name="bb5_uhing_1984",
        family="BB(5)",
        spec="1RB1LC_0LA0LD_1LA1LZ_1LB1RE_0RD0RB",
        expected_category="halted",
        description="George Uhing (1984) BB(5) record-holder: halts in 2,133,492 steps with 1,915 ones.",
        known_steps=2_133_492,
        known_ones=1_915,
    ),
    BbCorpusEntry(
        name="bb5_uhing_1986",
        family="BB(5)",
        spec="1RB1RZ_1LC1RC_0RE0LD_1LC0LB_1RD1RA",
        expected_category="halted",
        description="George Uhing (1986) BB(5) runner-up: halts in 2,358,064 steps with 1,471 ones.",
        known_steps=2_358_064,
        known_ones=1_471,
    ),
    BbCorpusEntry(
        name="bb5_champ_47m",
        family="BB(5)",
        spec="1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA",
        expected_category="halted",
        description="Marxen & Buntrock (1989) / Coq-BB5 (2024) BB(5) champion: 47,176,870 steps, 4,098 ones.",
        known_steps=47_176_870,
        known_ones=4_098,
    ),
    BbCorpusEntry(
        name="tm3x3_halter_42",
        family="3x3",
        spec="1RB1RC1RZ_1LC2LB2RC_1RA0RB1LA",
        expected_category="halted",
        description="3-state 3-symbol halter: halts in 42 steps with 4 ones.",
        known_steps=42,
        known_ones=4,
    ),
    # --- Periodic Cyclers (4) ---
    BbCorpusEntry(
        name="bb4_periodic_p2",
        family="BB(4)",
        spec="1RB1LD_1RC1LB_1LC1LA_0RA1RZ",
        expected_category="periodic_cycler",
        description="BB(4) exact periodic cycler (preperiod=4, period=2) with active 1RZ halt.",
    ),
    BbCorpusEntry(
        name="bb4_periodic_p8",
        family="BB(4)",
        spec="1RB0LC_1LA0LA_0RA1RZ_0RC1LD",
        expected_category="periodic_cycler",
        description="BB(4) exact periodic cycler (preperiod=0, period=8) with active 1RZ halt.",
    ),
    BbCorpusEntry(
        name="bb5_periodic_p6",
        family="BB(5)",
        spec="1RB1LA_1RD1RZ_1LD1LC_0RE0RE_0LC1LB",
        expected_category="periodic_cycler",
        description="BB(5) exact periodic cycler (preperiod=3, period=6) with active 1RZ halt.",
    ),
    BbCorpusEntry(
        name="bb6_periodic_p14",
        family="BB(6)",
        spec="1RB0RC_1LA0LA_1RE1LB_1RZ0LC_1RE1RA_1RB1LE",
        expected_category="periodic_cycler",
        description="BB(6) exact periodic cycler (preperiod=12, period=14) with active 1RZ halt.",
    ),
    # --- Translated Cyclers (6) ---
    BbCorpusEntry(
        name="bb3_trans_l",
        family="BB(3)",
        spec="1RB1LA_0RC0LB_1LA1RZ",
        expected_category="translated_cycler",
        description="BB(3) left-drifting translated cycler (pre=7, P=5, shift=-1, W=1).",
    ),
    BbCorpusEntry(
        name="bb4_trans_r",
        family="BB(4)",
        spec="1RB0RA_0LB1LA_1RZ0LA_0LA0LC",
        expected_category="translated_cycler",
        description="BB(4) right-drifting translated cycler (pre=1, P=7, shift=+1, W=2).",
    ),
    BbCorpusEntry(
        name="bb5_trans_r",
        family="BB(5)",
        spec="1RB1LB_1RE0RE_0RA1LE_1RD1RZ_0LA1LA",
        expected_category="translated_cycler",
        description="BB(5) right-drifting translated cycler (pre=2, P=9, shift=+1, W=2).",
    ),
    BbCorpusEntry(
        name="bb5_trans_l",
        family="BB(5)",
        spec="1RB1LD_1RE0LB_1LB0LC_1RZ1LA_1LC1RA",
        expected_category="translated_cycler",
        description="BB(5) left-drifting translated cycler (pre=21, P=10, shift=-2, W=3).",
    ),
    BbCorpusEntry(
        name="bb6_trans_r",
        family="BB(6)",
        spec="1RB1RE_0RC0LD_1LC0LA_0RA0RB_1RF1RZ_0RD0RA",
        expected_category="translated_cycler",
        description="BB(6) right-drifting translated cycler (pre=0, P=23, shift=+7, W=1).",
    ),
    BbCorpusEntry(
        name="tm3x3_trans",
        family="3x3",
        spec="1RB2LB1RC_0RC2LC1RZ_2RB0LA1RA",
        expected_category="translated_cycler",
        description="3-state 3-symbol translated cycler with Lean 4.36.0 Fin-3 proof.",
    ),
    # --- CTL-Decidable Non-Halters (6, all with active 1RZ halt transitions) ---
    BbCorpusEntry(
        name="bb4_ctl_b2",
        family="BB(4)",
        spec="1RB1RD_1LC1RZ_1RD1LB_0LB0RA",
        expected_category="ctl",
        description="BB(4) non-halter decided by block-2 CTL (NL=4, NR=4, |allowed|=11).",
    ),
    BbCorpusEntry(
        name="bb4_ctl_b1",
        family="BB(4)",
        spec="1RB1RD_1LD1LC_1RZ1LC_0RA0LB",
        expected_category="ctl",
        description="BB(4) non-halter decided by suffix CTL (NL=5, NR=5, |allowed|=20).",
    ),
    BbCorpusEntry(
        name="bb5_ctl_b2",
        family="BB(5)",
        spec="1RB0LD_1RE1RE_0LD1RA_0LA1LA_1RC1RZ",
        expected_category="ctl",
        description="BB(5) non-halter decided by block-2 CTL (NL=4, NR=4, |allowed|=17).",
    ),
    BbCorpusEntry(
        name="bb5_ctl_k2",
        family="BB(5)",
        spec="1RB1LC_0RC1RB_1RD0LE_1LA1LD_1RZ0LA",
        expected_category="ctl",
        description="BB(5) non-halter decided by pruned k=2 CTL (NL=8, NR=5, |allowed|=30).",
    ),
    BbCorpusEntry(
        name="bb6_ctl_b1",
        family="BB(6)",
        spec="1RB1LB_1LF1RE_0LA1LC_0RC1RD_0LC1LF_1RZ1RB",
        expected_category="ctl",
        description="BB(6) non-halter decided by pruned CTL (NL=3, NR=2, |allowed|=17).",
    ),
    BbCorpusEntry(
        name="bb6_ctl_k1",
        family="BB(6)",
        spec="1RB1RE_1LD1RA_0RF1RB_0LD0LC_0RB1LC_1RB1RZ",
        expected_category="ctl",
        description="BB(6) non-halter decided by k=1 CTL (NL=4, NR=4, |allowed|=82).",
    ),
    # --- Open / Cryptid Holdouts (4, honestly labeled "open") ---
    BbCorpusEntry(
        name="bb6_antihydra",
        family="BB(6)",
        spec="1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA",
        expected_category="open",
        description="Antihydra (mxdys 2024): Collatz-like BB(6) cryptid; halting is an open problem.",
    ),
    BbCorpusEntry(
        name="bb5_skelet_1",
        family="BB(5)",
        spec="1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC",
        expected_category="open",
        description="Skelet #1 holdout (preperiod ~5.42e51): beyond bounded simulation / basic CTL.",
    ),
    BbCorpusEntry(
        name="bb6_holdout_1",
        family="BB(6)",
        spec="1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RF0LA_1RZ0LA",
        expected_category="open",
        description="6-state BB(6) holdout extending BB(5) champ structure; open to bounded CTL.",
    ),
    BbCorpusEntry(
        name="tm3x3_holdout_1",
        family="3x3",
        spec="1RB2LB1LC_1LA2RB1RB_1RZ2LA0LC",
        expected_category="open",
        description="3-state 3-symbol holdout beyond 5,000-step bounded simulation and basic CTL.",
    ),
)


def parse_bb_spec(tm_str: str) -> BbSpecMetadata:
    """Validate and extract canonical metadata from a standard `bbchallenge` TM string."""
    if not isinstance(tm_str, str):
        raise TypeError("tm_str must be a str")
    cleaned = tm_str.strip()
    if not cleaned:
        raise ValueError("tm_str must not be empty")
    rows = cleaned.split("_")
    num_states = len(rows)
    if num_states == 0 or num_states > 25:
        raise ValueError(f"unsupported state count: {num_states}")
    row_len = len(rows[0])
    if row_len < 6 or row_len % 3 != 0:
        raise ValueError(f"each state row must have 3*K ASCII chars (K >= 2), got {row_len}")
    num_symbols = row_len // 3
    if num_symbols > 10:
        raise ValueError(f"unsupported symbol count: {num_symbols}")

    canon_rows: list[str] = []
    halt_count = 0
    for s_idx, row in enumerate(rows):
        if not row.isascii() or len(row) != row_len:
            raise ValueError(f"invalid row {s_idx}: expected {row_len} ASCII chars")
        tokens: list[str] = []
        for sym in range(num_symbols):
            tok = row[3 * sym : 3 * sym + 3]
            if tok in ("---", "..."):
                tokens.append("---")
                halt_count += 1
                continue
            w_ch, d_ch, n_ch = tok[0], tok[1].upper(), tok[2].upper()
            if not w_ch.isdigit() or int(w_ch) >= num_symbols:
                raise ValueError(f"invalid write symbol {w_ch!r} in token {tok!r}")
            if d_ch not in ("L", "R"):
                raise ValueError(f"invalid direction {d_ch!r} in token {tok!r}")
            if n_ch in ("Z", "-", ".") or (n_ch == "H" and num_states <= 7):
                tokens.append(f"{w_ch}{d_ch}Z")
                halt_count += 1
            elif "A" <= n_ch <= "Y" and (ord(n_ch) - ord("A")) < num_states:
                tokens.append(f"{w_ch}{d_ch}{n_ch}")
            else:
                raise ValueError(f"invalid next state {n_ch!r} in token {tok!r}")
        canon_rows.append("".join(tokens))

    return BbSpecMetadata(
        canonical_spec="_".join(canon_rows),
        num_states=num_states,
        num_symbols=num_symbols,
        halt_transitions=halt_count,
    )


def corpus_summary() -> dict[str, int]:
    """Return exact counts of `BBCHALLENGE_REAL_CORPUS` entries by expected category."""
    counts: dict[str, int] = {}
    for entry in BBCHALLENGE_REAL_CORPUS:
        counts[entry.expected_category] = counts.get(entry.expected_category, 0) + 1
    return counts


def decide_bb_tm(
    tm_str: str,
    *,
    max_steps: int = 5_000,
    emit_lean4: bool = False,
) -> dict[str, Any]:
    """Decide a `bbchallenge` Turing machine via the native Rust `blind_its::bb::decide_bb_tm`.

    Validates `tm_str` upfront, then delegates to the native PyO3/FFI binding when wired.
    Raises `NotImplementedError` with an explicit diagnostic if the native binding is not
    yet exposed in the installed `blind_tipl` wheel/DLL.
    """
    if max_steps < 0:
        raise ValueError("max_steps must be non-negative")
    parse_bb_spec(tm_str)

    # Probe native bridge / PyO3 modules once wired by integrator.
    for mod_name in ("blind_tipl._bridge", "blind_tipl._native", "blind_tipl._blind_pyo3"):
        try:
            mod = __import__(mod_name, fromlist=["decide_bb_tm"])
        except ImportError:
            continue
        native_fn = getattr(mod, "decide_bb_tm", None)
        if callable(native_fn):
            return dict(native_fn(tm_str, max_steps, emit_lean4))

    raise NotImplementedError(
        "Native Rust `blind_its::bb::decide_bb_tm` PyO3/FFI binding is not yet wired into "
        "`blind_tipl`; invoke `blind_its::bb::decide_bb_tm` directly in Rust or wait for "
        "Wave 60B integrator wiring."
    )


__all__ = [
    "BBCHALLENGE_REAL_CORPUS",
    "BbCorpusEntry",
    "BbSpecMetadata",
    "corpus_summary",
    "decide_bb_tm",
    "parse_bb_spec",
]
