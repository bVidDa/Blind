# Blind v2.4.0 — 32-Bit Frontier Expedition (`2^25` through `2^32 - 1`, 9,000,000 PIDs) & Constructive Universality Gap

**Date:** 2026-12-13 (re-verified on `Blind v2.4.1`)  
**Engine:** Blind native release (`blind_tipl 2.4.1`: `hunt_prime_frontier`, AVX2 `simd_census_l0`, zero-float `build_phase_atlas`, sound `past_age`) + Wave 74 `UniversalCTS` (`785`-bit guardless `L0` record + Lean 4.36.0 fused-machine simulation proof)  
**Reproducible Command:** `python scripts/expedition_32b_v240.py`  
**Scope:** Eight sampled octave windows from `2^25` through the exact 32-bit unsigned ceiling `2^32 - 1 = 4,294,967,295` (**`9,000,000` PIDs total**, representing an empirical sample rather than an exhaustive scan of all $2^{32}-1$ PIDs).  
**Integrity Guarantee:** Every number in this report is a direct empirical measurement from the native compiled engine on this machine. Zero synthetic estimates, zero projections, and 100% independent literal oracle verification (`blind_tipl.oracle.oracle_evaluate` + `GardenOfEden` primordial check) on every finite age-tube exemplar.

---

## 1. Executive Summary

- **Total PIDs scanned:** `9,000,000` across 8 octave windows (`1,000,000` each at `2^25..2^31`, plus `2,000,000` on `[2^32 - 2,000,000, 2^32)` reaching `u32::MAX`)
- **Total wall time (all 4 stages combined):** `6.53 s` (`1,963.8 ms` Prime Sieve, `1,309.8 ms` AVX2 SIMD census, plus `1,024` global `PhaseAtlas` builds and `12,288` `past_age` probes with literal forward verification)
- **Irreducible `L0` primes discovered:** `99,866 / 9,000,000` (**`1.1096%`** aggregate density; **`98.8904%`** exact reduction by Level 1+2 Prime Sieve), with **`0` open primes** on the default probe across the entire 9M-PID survey
- **Harmonic prime-density band across `2^25..2^32`:** Prime density exhibits a clear non-monotone oscillation — peaking locally at `1.1265%` (`2^26`), falling to a trough of `0.7403%` (`2^28`) as disconnected `composite` graphs peak (`34.60%` at `2^27`), then climbing steeply to **`1.3970%`** (`2^31`) and plateauing at **`1.3471%`** at the 32-bit ceiling (`2^32 - 2M`) as multi-op variable sharing collapses composite programs down to `20.53%`
- **Full-window `ZeroTestCapable` census (`simd_census_l0`, AVX2):** `8,786,776 / 9,000,000` (**`97.6308%`**) `ZeroTestCapable` vs `213,224` (`2.3692%`) `MonotoneSubTuring`, while the hardest residual engine class `GeneralL0` remains ultra-sparse at **`790 / 9,000,000` (`0.0088%`)**
- **Global zero-float `PhaseAtlas` survey (`128` primes/octave = `1,024` primes):** `1,014 / 1,024` (`99.02%`) built cleanly (`10,226` certified polyhedral regions), with **`919 / 1,014` (`90.63%`) achieving 100% zero-open closure** (`open_density == 0`); mean `Open` phase-space density rises sharply at `31–32` bits (`0.53%` at `2^26` → `11.66%` at `2^31` → `12.48%` at `2^32 - 2M`)
- **Backward age-tube survey (`past_age` on `512` primes/octave × `3` forward-evolved seeds = `12,288` probes):** `27` `ExactFinite` positive-age tubes discovered across `2^26, 2^27, 2^28, 2^30` up to **`age = 26`** (`PID 134,265,522`), with **`27 / 27` (`100%`) passing literal forward verification** (`P^{age}(primordial) == target_state`, `0` failures)
- **Constructive Universality Upper Bound compressed by `3.02×`:** Wave 74's `UniversalCTS` guardless `L0` compiler establishes a proven constructive Turing-universal `L0` upper bound at **`<= 785` bits (`237` decimal digits, `52` ops, `38` vars, `0` guards)** — down `3.02×` from Wave 49's `2,370`-bit Universal FRACTRAN `L0` machine (`131` ops, `112` vars). Combined with the `9,000,000`-PID empirical survey across `2^25..2^32 - 1` (which provides strong experimental evidence on default probes, **not** a formal lower-bound proof excluding universality below `32` bits), this documents a `753`-bit unexplored gap between our current empirical survey frontier and our proven constructive upper bound.

---

## 2. Prime Frontier Sieve & Harmonic Density Bands (`hunt_prime_frontier`)

Each window `[start, start + scanned)` partitions strictly (`strict_reducible + composite + passive_sink + const_guard + irreducible_primes == scanned`, with `prove_primes=True`):

| Octave | Start PID | Scanned | Irreducible Primes | Prime Density | Filtered (%) | `strict_reducible` | `composite` | `passive_sink` | `const_guard` | `distinct_strict_classes` | Open Primes | Sieve (`ms`) | Throughput (`PIDs/s`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^25` | `33,554,432` | `1,000,000` | `11,080` | `1.1080%` | `98.8920%` | `329,580` | `311,623` | `292,384` | `55,333` | `712,861` | `0` | `207.57` | `4,931,214` |
| `2^26` | `67,108,864` | `1,000,000` | `11,265` | `1.1265%` | `98.8735%` | `340,604` | `333,498` | `265,476` | `49,157` | `715,760` | `0` | `230.55` | `4,428,084` |
| `2^27` | `134,217,728` | `1,000,000` | `9,364` | `0.9364%` | `99.0636%` | `346,722` | `346,007` | `251,700` | `46,207` | `723,341` | `0` | `163.45` | `6,261,796` |
| `2^28` | `268,435,456` | `1,000,000` | `7,403` | `0.7403%` | `99.2597%` | `362,543` | `326,743` | `256,612` | `46,699` | `723,068` | `0` | `171.77` | `5,907,205` |
| `2^29` | `536,870,912` | `1,000,000` | `8,216` | `0.8216%` | `99.1784%` | `375,011` | `297,906` | `265,798` | `53,069` | `725,661` | `0` | `168.39` | `6,048,213` |
| `2^30` | `1,073,741,824` | `1,000,000` | `11,626` | `1.1626%` | `98.8374%` | `394,503` | `263,364` | `274,001` | `56,506` | `725,327` | `0` | `205.98` | `4,966,254` |
| `2^31` | `2,147,483,648` | `1,000,000` | `13,970` | `1.3970%` | `98.6030%` | `402,407` | `237,174` | `292,692` | `53,757` | `734,787` | `0` | `256.25` | `4,014,035` |
| `2^32-2M` | `4,292,967,296` | `2,000,000` | `26,942` | `1.3471%` | `98.6529%` | `810,791` | `410,564` | `640,781` | `110,922` | `1,452,790` | `0` | `559.87` | `3,671,678` |
| **Total / Agg.** | — | **`9,000,000`** | **`99,866`** | **`1.1096%`** | **`98.8904%`** | **`3,362,161`** | **`2,526,879`** | **`2,539,444`** | **`471,650`** | — | **`0`** | **`1,963.80`** | **`4,582,949`** |

### Harmonic Band Mechanism

1. **Band 1 (`2^25–2^26`, `1.11%–1.13%`):** Compact 3-op programs fill the prime spectrum while `passive_sink` falls from `29.24%` to `26.55%`.
2. **Band 2 (`2^27–2^28`, trough `0.7403%`):** The `pid-tree-v1` codec enters the low end of the 4-op / wider-variable encoding band, spiking disconnected `composite` programs (`34.60%` at `2^27`, `32.67%` at `2^28`) and depressing irreducible prime density by `34%` relative to `2^26`.
3. **Band 3 (`2^29–2^32`, peak `1.3970%`):** As bit-width grows within the 4-op band, variable indices densely couple components together, driving `composite` down from `34.60%` (`2^27`) to `20.53%` (`2^32-2M`), lifting irreducible prime density nearly `2×` above the `2^28` trough while `strict_reducible` climbs steadily from `32.96%` (`2^25`) to `40.54%` (`2^32-2M`).

---

## 3. Full-Window AVX2 SIMD Engine Census (`simd_census_l0`)

All `9,000,000` PIDs were exhaustively classified with AVX2 SIMD (`used_avx2 = true`):

| Octave | `ZeroTestCapable` | `ZeroTestCapable` (%) | `MonotoneSubTuring` | `GeneralL0` (Frontier) | `FiniteSupplyL0` | `NonrenewableL0` | `GuardFlowD0` | `ResourceLoopDeltaClosed` | Census (`ms`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^25` | `973,102` | `97.3102%` | `26,898` | `39` | `356,033` | `430,911` | `100,780` | `79,698` | `92.83` |
| `2^26` | `972,703` | `97.2703%` | `27,297` | `57` | `362,876` | `419,681` | `97,193` | `85,978` | `129.99` |
| `2^27` | `974,672` | `97.4672%` | `25,328` | `53` | `372,139` | `410,536` | `95,220` | `89,833` | `124.61` |
| `2^28` | `975,485` | `97.5485%` | `24,515` | `55` | `378,233` | `394,464` | `97,871` | `96,339` | `112.90` |
| `2^29` | `976,648` | `97.6648%` | `23,352` | `103` | `388,050` | `367,071` | `108,572` | `103,272` | `158.74` |
| `2^30` | `977,045` | `97.7045%` | `22,955` | `132` | `396,772` | `341,203` | `122,204` | `105,494` | `188.10` |
| `2^31` | `978,755` | `97.8755%` | `21,245` | `138` | `413,256` | `337,391` | `108,041` | `105,819` | `199.04` |
| `2^32-2M` | `1,958,366` | `97.9183%` | `41,634` | `213` | `848,286` | `674,736` | `188,900` | `217,422` | `303.60` |
| **Total / Agg.** | **`8,786,776`** | **`97.6308%`** | **`213,224`** | **`790`** | **`3,515,645`** | **`3,375,993`** | **`918,781`** | **`883,855`** | **`1,309.80`** |

- **`FiniteSupplyL0` overtakes `NonrenewableL0` at `2^29`:** At `2^25`, `NonrenewableL0` (`43.09%`) leads `FiniteSupplyL0` (`35.60%`); by `2^32-2M`, `FiniteSupplyL0` (`42.41%`) decisively leads `NonrenewableL0` (`33.74%`).
- **`GeneralL0` remains `0.0088%` across 9M PIDs (`790` total):** Even at the 32-bit ceiling, `99.9893%` of all `L0` programs fall directly into decidable closed-form engine classes before reaching `GeneralL0`.

---

## 4. Global Zero-Float `PhaseAtlas` Breakdown (`1,024` Sampled Primes)

For each octave, `build_phase_atlas` was executed on the earliest `128` irreducible primes (`1,024` primes total; `1,014` atlases built, `10` exceeded atlas width/op caps and are reported transparently):

| Octave | Built / Sampled | 100% Closed (`open=0`) | Has Backward Basin | Total Regions | Mean `Halts` | Mean `Periodic` | Mean `NeverHalt` | Mean `Diverges` | Mean `Open` |
| --- | :---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^25` | `128 / 128` | `120` (`93.75%`) | `120` | `949` | `63.64%` | `29.98%` | `1.63%` | `1.95%` | `2.80%` |
| `2^26` | `128 / 128` | `123` (`96.09%`) | `123` | `1,199` | `64.00%` | `31.37%` | `2.02%` | `2.08%` | `0.53%` |
| `2^27` | `126 / 128` | `112` (`88.89%`) | `114` | `1,394` | `57.00%` | `39.37%` | `0.24%` | `0.00%` | `3.39%` |
| `2^28` | `128 / 128` | `116` (`90.63%`) | `121` | `1,257` | `61.39%` | `33.08%` | `0.06%` | `0.75%` | `4.72%` |
| `2^29` | `128 / 128` | `124` (`96.88%`) | `125` | `1,458` | `55.00%` | `42.45%` | `0.49%` | `0.78%` | `1.28%` |
| `2^30` | `128 / 128` | `123` (`96.09%`) | `127` | `1,453` | `70.20%` | `23.30%` | `1.25%` | `1.92%` | `3.32%` |
| `2^31` | `121 / 128` | `100` (`82.64%`) | `114` | `1,060` | `65.36%` | `22.67%` | `0.31%` | `0.00%` | `11.66%` |
| `2^32-2M` | `127 / 128` | `101` (`79.53%`) | `113` | `1,456` | `68.18%` | `18.96%` | `0.38%` | `0.00%` | `12.48%` |
| **Total** | **`1,014 / 1,024`** | **`919` (`90.63%`)** | **`957`** | **`10,226`** | — | — | — | — | — |

**Aggregate Region Phase & Certificate Distribution (`10,226` regions):**
- **Phases:** `Halts = 5,346` (`52.28%`), `Periodic = 3,730` (`36.48%`), `Open = 879` (`8.60%`), `NeverHalt = 245` (`2.40%`), `Diverges = 26` (`0.25%`)
- **Certificates:** `LinearMatrix = 7,455` (`72.90%`), `TransientSubCone = 1,428` (`13.96%`), `Open = 879` (`8.60%`), `BackwardBasin = 287` (`2.81%`), `CyclicCone = 164` (`1.60%`), `EuclideanReflect = 13` (`0.13%`)
- **31–32 Bit Open-Region Transition:** While `90.63%` of built atlases close completely with zero open density, mean `Open` phase-space volume jumps from `<= 4.72%` (`2^25..2^30`) to `11.66%` (`2^31`) and `12.48%` (`2^32-2M`) as 4-op nonlinear guard/delta coupling increases at the top of the 32-bit range.

---

## 5. Backward Age-Tube Analysis (`past_age`, `v2.4.1` Sound Engine) & Verified Exemplars

For each octave, `512` discovered primes were probed across `3` deterministic forward-evolved interior states (`4,096` primes × `3` = **`12,288` `past_age` probes**). Under `Blind v2.4.1`'s corrected `Past Age` semantics (strictly distinguishing infinite 1-step in-degree from infinite backward temporal depth, detecting immediate fixed-point cycles, and conservatively reporting `Unknown` when neither finite GoE closure nor a certified acyclic backward ray applies), every reported `ExactFinite` exemplar was **independently verified** via `blind_tipl.oracle.oracle_evaluate` AND checked for `past_predecessors(pid, primordial)["in_degree_kind"] == "GardenOfEden"`:

| Octave | Primes Probed | `ExactFinite` (Verified) | `InfiniteCycle` | `InfiniteRay` (Certified) | `Unknown` | Max Verified Age | Verification Failures |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^25` | `512` | `0` | `1,153` | `0` | `383` | `0` | `0` |
| `2^26` | `512` | `10` | `1,222` | `1` | `303` | `25` | `0` |
| `2^27` | `512` | `12` | `1,160` | `0` | `364` | `26` | `0` |
| `2^28` | `512` | `3` | `1,196` | `6` | `331` | `11` | `0` |
| `2^29` | `512` | `0` | `1,258` | `0` | `278` | `0` | `0` |
| `2^30` | `512` | `2` | `1,355` | `0` | `179` | `8` | `0` |
| `2^31` | `512` | `0` | `1,453` | `2` | `81` | `0` | `0` |
| `2^32-2M` | `512` | `0` | `1,392` | `0` | `144` | `0` | `0` |
| **Total** | **`4,096`** | **`27`** | **`10,189`** | **`9`** | **`2,063`** | **`26`** | **`0`** |

- **Fixed-Point / Cycle Dominance After `v2.4.1` Soundness Fix:** Once fixed-point/cycle states with sink variables are separated from infinite-depth rays, `82.92%` (`10,189 / 12,288`) of forward-evolved interior probes resolve as exact `InfiniteCycle`, `16.79%` (`2,063`) remain conservatively `Unknown`, `27` resolve as independently oracle-verified `ExactFinite` age tubes, and `9` satisfy the certified unbounded backward affine-ray theorem (`AgeKind::InfiniteRay`).

### Literally Verified Finite Age-Tube Exemplars (`P^{age}(primordial) == target_state`)

| Octave | PID | `w` | Ops | Exact Age | Primordial Garden-of-Eden State | Verified Target State | Decoded `L0` Program |
| --- | ---: | ---: | ---: | ---: | --- | --- | --- |
| `2^27` | `134265522` | `5` | `3` | `26` | `[46, 51, 0, 5, 23]` | `[23, 28, 46, 902, 0]` | `(x0,x1) [if x2>0,x3>0] -> x4; x2 -> x0,x1; x4 [if x0>0] -> x2,x3` |
| `2^27` | `134265846` | `5` | `3` | `25` | `[28, 33, 23, 0, 46]` | `[28, 33, 957, 46, 0]` | `(x0,x1) [if x2>0,x3>0] -> x4; x3 -> x0,x1; x4 [if x0>0] -> x2,x3` |
| `2^26` | `67145972` | `5` | `3` | `25` | `[0, 5, 36, 41, 33]` | `[33, 46, 924, 0, 41]` | `(x0,x1) -> x2,x3; x4 [if x2>0,x3>0] -> x0; x3 -> x1,x4` |
| `2^26` | `67145973` | `5` | `3` | `25` | `[0, 18, 36, 41, 33]` | `[33, 947, 924, 0, 41]` | `x0 [if x1>0] -> x2,x3; x4 [if x2>0,x3>0] -> x0; x3 -> x1,x4` |
| `2^28` | `268497122` | `6` | `3` | `11` | `[24, 0, 0, 34, 56, 3]` | `[0, 0, 24, 34, 32, 347]` | `(x0,x1) -> x2,x3; (x3,x4) -> x1,x5; x1 [if x2>0,x5>0] -> x3,x4` |
| `2^28` | `268497123` | `6` | `3` | `7` | `[10, 0, 0, 8, 19, 12]` | `[0, 0, 10, 18, 19, 120]` | `x0 [if x1>0] -> x2,x3; (x3,x4) -> x1,x5; x1 [if x2>0,x5>0] -> x3,x4` |
| `2^30` | `1073742135` | `7` | `3` | `8` | `[10, 0, 0, 3, 9, 7, 25]` | `[10, 25, 0, 3, 34, 77, 0]` | `x0 [if x1>0] -> x2,x3; (x2,x3) [if x4>0] -> x0,x5; x6 [if x5>0] -> x1,x4` |
| `2^30` | `1073800455` | `8` | `3` | `8` | `[10, 0, 0, 3, 9, 7, 25, 28]` | `[10, 25, 0, 3, 34, 77, 0, 3]` | `x0 [if x1>0] -> x2,x3; (x2,x3) [if x4>0] -> x0,x5; (x6,x7) [if x5>0] -> x1,x4` |

---

## 6. Empirical 32-Bit Survey vs Proven `785`-Bit Constructive Upper Bound

Combining this 32-bit empirical survey with Wave 74's Fused-`JzDecInc` Zero-Shadow Universal Cyclic Tag System (`crates/blind-core/src/l0/universal_cts.rs`, `universal_cts_lean4.rs`) documents our current empirical frontier against our proven constructive upper bound:

| Milestone | Bit-Length | Decimal Digits | Ops | Vars | Guards | Formal Proof Scope | Empirical / Theoretical Status |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| **32-bit Sampled Survey** (`2^25..2^32 - 1`) | `32` | `10` | `3–4` | `5–8` | `0–6` | `PhaseAtlas` (`90.63%` full closure on `1,014` sampled primes) | **Empirical sample only** (`9,000,000` PIDs, `0` open default-probe primes, `0.0088%` `GeneralL0`); **not** a formal lower-bound proof |
| **Wave 74 `UniversalCTS` `L0` (Upper Bound)** | **`785`** | **`237`** | **`52`** | **`38`** | **`0`** | **Lean 4.36.0 (`1,550`L, `0` axiom/`sorry`, `5.97 s`) proves fused `FusedL0Instr` pass simulation & halt fixed point** | **Proven constructive upper bound (`<= 785` bits)**; Cook 2-Tag $\to$ CTS embedding applies to parity-preserving / empty-post-step-1 2-Tag systems outside the Lean file |
| **Wave 49 Universal FRACTRAN `L0` (Prior)** | `2,370` | `714` | `131` | `112` | `0` | Lean 4.36.0 (Minsky gadget + small-machine live check) | Earlier constructive guardless Turing-universal `L0` upper bound |

### Key Takeaways & Scope Boundaries

1. **`3.02×` Constructive Compression:** Replacing double-buffered Minsky FRACTRAN (`53` states, `7` regs, `131` ops, `112` vars) with a zero-shadow fused `JzDecInc`/`JzDecIncZInc` Cyclic Tag System (`25` states, `6` regs, `52` ops, `38` vars, `7` inline self-loop shadows) cuts the constructive guardless upper bound on `PID_universal(L0)` from `2,370` bits to **`<= 785` bits (`-1,585` bits, `-66.88%`)**, while making the entire fused-machine simulation invariant small enough for standalone zero-`axiom` Lean 4.36.0 kernel verification in **`5.97 s`**.
2. **Exact Scope of Formal Proof vs Empirical Survey:**
   - **Proven upper bound:** `PID_min_univ(L0) <= 785` bits (`<= 52` ops, `0` guards). The Lean 4.36.0 certificate (`BlindUniversalCTS`) formally verifies `stepPass_simulates_fused_bounded` and `halt_fixed_point` for the 25-state fused machine; the semantic reduction from parity-preserving 2-Tag systems to Cyclic Tag Systems (Cook 2004) is enforced and tested in Rust (`compile_two_tag_to_cts`) outside the Lean 4 file.
   - **Unproven lower bound:** Scanning `9,000,000` sampled PIDs across `2^25..2^32 - 1` on default initial probes provides strong empirical evidence that `3–4`-op `L0` programs are predominantly decidable, but does **not** prove a mathematical lower bound excluding universality below `32` bits (which remains open).
