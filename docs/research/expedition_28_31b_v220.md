# Blind v2.2.0 — 28–31 Bit Prime Frontier Expedition (4,000,000 PIDs)

**Date:** 2026-12-13  
**Engine:** Blind v2.2.0 (`hunt_prime_frontier` zero-alloc stack decoder + parallel `classify_prime_sieve_l0`, `simd_census_l0` AVX2, `past_forest_profile`, `prime_decompose_level3`)  
**Scope:** Four contiguous 1,000,000-PID L0 windows at `2^28`, `2^29`, `2^30`, and `2^31` (**4,000,000 PIDs total**).  
**Integrity Guarantee:** Every number in this report is a direct empirical measurement from the native release build on this machine. Zero projections or synthetic estimates.

---

## 1. Executive Summary

- **Total PIDs scanned:** `4,000,000` (`1,000,000` per bit-width across `2^28`, `2^29`, `2^30`, `2^31`)
- **Total Prime Sieve wall time:** `270.07 ms` across all 4 windows (**`14,811,227 PIDs/s`** aggregate throughput; `14.53M – 15.08M PIDs/s` per window)
- **Total irreducible L0 primes discovered:** `41,215` (**`1.0304%`** of scanned space; **`98.9696%`** exact reduction by Level 1+2 Prime Sieve)
- **Prime density rises with bit-width** across this band: `0.7403%` (`2^28`) → `0.8216%` (`2^29`) → `1.1626%` (`2^30`) → `1.3970%` (`2^31`), driven by a steady drop in `composite` programs (`32.67%` → `23.72%`) as higher-bit programs form denser single-component graphs.
- **Full-window `ZeroTestCapable` census (`simd_census_l0` AVX2):** `3,907,933 / 4,000,000` (**`97.6983%`**) `ZeroTestCapable` vs `92,067` (`2.3017%`) `MonotoneSubTuring` in `578.85 ms` (`6,910,224 PIDs/s` aggregate).
- **Past-Forest taxonomy of discovered 28–31b primes** (all `512` recorded exemplar primes per window = **`2,048`** profiled primes total):
  - **`ZeroTestCapable`:** `2,048 / 2,048` (**`100.00%`**)
  - **Asymptotic exact GoE density:** `1/1` on `2,048 / 2,048` (**`100.00%`**)
  - **Conservative fraction (`is_conservative == true`) drops sharply with bit-width:** `30.66%` (`2^28`) → `24.61%` (`2^29`) → `12.70%` (`2^30`) → `4.49%` (`2^31`)
  - **Finite-box GoE (`box_goe_permille`):** median increases from `865‰` (`2^28`) to `931‰` (`2^30`) and `917‰` (`2^31`)
  - **Exact backward halting basin saturation (`basin_saturated == true`):** `1,912 / 2,048` (**`93.36%`**)

---

## 2. Prime Frontier Sieve Breakdown (`hunt_prime_frontier`)

Each window `[2^b, 2^b + 1,000,000)` is partitioned exactly (`strict_reducible + composite + passive_sink + const_guard + irreducible_primes == 1,000,000`):

| Window | Start PID (`2^b`) | Scanned | Irreducible Primes | Prime Density | Filtered (%) | `strict_reducible` | `composite` | `passive_sink` | `const_guard` | `distinct_strict_classes` | Throughput (`PIDs/s`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^28` | `268,435,456` | `1,000,000` | `7,403` | `0.7403%` | `99.2597%` | `362,543` | `326,743` | `256,612` | `46,699` | `723,068` | `14,534,377` |
| `2^29` | `536,870,912` | `1,000,000` | `8,216` | `0.8216%` | `99.1784%` | `375,011` | `297,906` | `265,798` | `53,069` | `725,661` | `15,079,704` |
| `2^30` | `1,073,741,824` | `1,000,000` | `11,626` | `1.1626%` | `98.8374%` | `394,503` | `263,364` | `274,001` | `56,506` | `725,327` | `14,679,632` |
| `2^31` | `2,147,483,648` | `1,000,000` | `13,970` | `1.3970%` | `98.6030%` | `402,407` | `237,174` | `292,692` | `53,757` | `734,787` | `14,963,989` |
| **Total / Agg.** | — | **`4,000,000`** | **`41,215`** | **`1.0304%`** | **`98.9696%`** | **`1,534,464`** | **`1,125,187`** | **`1,089,103`** | **`210,031`** | — | **`14,811,227`** |

### Structural Observations

1. **Composite Collapse:** Disconnected `composite` programs drop steadily from `32.67%` at `2^28` to `23.72%` at `2^31` (`-8.96 pp`). Higher bit-width L0 encodings contain more instructions sharing variables, coupling components together.
2. **Strict Equivalence Compression:** Across every 1,000,000-PID window, `distinct_strict_classes` remains tightly clustered around `723k–735k` (`~27%` exact structural quotient collapse before component factorization).
3. **Sustained >14.5M PIDs/s Throughput:** Stack-allocated `decode_l0_u64_to_compact` plus zero-allocation `classify_prime_sieve_l0` sustains `~14.8M PIDs/s` across all 4 windows (`66–69 ms` per 1,000,000 PIDs) with zero degradation at 31 bits.

---

## 3. Full-Window AVX2 SIMD Engine Census (`simd_census_l0`)

Every 1,000,000-PID window was also classified exhaustively by `simd_census_l0` (`used_avx2 = true`):

| Window | `ZeroTestCapable` | `ZeroTestCapable` (%) | `MonotoneSubTuring` | `GeneralL0` (Frontier) | `FiniteSupplyL0` | `NonrenewableL0` | `GuardFlowD0` | `ResourceLoopDeltaClosed` | Elapsed (`ms`) | Throughput (`PIDs/s`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^28` | `975,485` | `97.5485%` | `24,515` | `55` | `378,233` | `394,464` | `97,871` | `96,339` | `109.04` | `9,171,022` |
| `2^29` | `976,648` | `97.6648%` | `23,352` | `103` | `388,050` | `367,071` | `108,572` | `103,272` | `151.98` | `6,579,878` |
| `2^30` | `977,045` | `97.7045%` | `22,955` | `132` | `396,772` | `341,203` | `122,204` | `105,494` | `151.82` | `6,586,960` |
| `2^31` | `978,755` | `97.8755%` | `21,245` | `138` | `413,256` | `337,391` | `108,041` | `105,819` | `166.02` | `6,023,382` |
| **Total / Agg.** | **`3,907,933`** | **`97.6983%`** | **`92,067`** | **`428`** | **`1,576,311`** | **`1,440,129`** | **`436,688`** | **`410,924`** | **`578.85`** | **`6,910,224`** |

Notice that `GeneralL0` (the hardest residual L0 engine class) remains extremely sparse even at 31 bits: only `428 / 4,000,000` (`0.0107%`), growing modestly from `55` (`2^28`) to `138` (`2^31`).

---

## 4. Past-Forest Taxonomy of Discovered 28–31b Irreducible Primes

`hunt_prime_frontier` retains the earliest `512` irreducible prime PIDs per window (`2,048` primes total across `2^28..2^31`). Every recorded prime was profiled with `past_forest_profile(..., stop_variable=0, limits="l0")` and `pool.inspect(..., limits=L0)`, plus `prime_decompose_level3` on the first `64` primes of each window:

| Window | Profiled Primes | `ZeroTestCapable` | `FlatL0` / `GuardFlowD0` | `is_conservative` | Conservative (%) | `box_goe_permille` (min / med / mean / max) | `exact_goe_density == 1/1` | `basin_saturated` | Level-3 Pruned (first 64) |
| --- | ---: | ---: | --- | ---: | ---: | --- | ---: | ---: | ---: |
| `2^28` | `512` | `512 / 512` (`100%`) | `507` / `5` | `157 / 512` | `30.66%` | `644 / 865 / 857.0 / 994` | `512 / 512` | `464 / 512` (`90.63%`) | `0 / 64` |
| `2^29` | `512` | `512 / 512` (`100%`) | `507` / `5` | `126 / 512` | `24.61%` | `644 / 890 / 867.9 / 998` | `512 / 512` | `480 / 512` (`93.75%`) | `0 / 64` |
| `2^30` | `512` | `512 / 512` (`100%`) | `501` / `11` | `65 / 512` | `12.70%` | `677 / 931 / 915.3 / 994` | `512 / 512` | `501 / 512` (`97.85%`) | `0 / 64` |
| `2^31` | `512` | `512 / 512` (`100%`) | `510` / `2` | `23 / 512` | `4.49%` | `669 / 917 / 897.6 / 996` | `512 / 512` | `467 / 512` (`91.21%`) | `3 / 64` |
| **Total** | **`2,048`** | **`2,048 / 2,048`** | **`2,025` / `23`** | **`371 / 2,048`** | **`18.12%`** | `644 – 998` | **`2,048 / 2,048`** | **`1,912 / 2,048` (`93.36%`)** | **`3 / 256`** |

### Width & Component Engine Distribution of Profiled Primes

| Window | Widths (`w: count`) | Top Component Engine Classes (`class: count`) |
| --- | --- | --- |
| `2^28` | `3:6, 4:2, 5:203, 6:175, 7:104, 8:22` | `FiniteSupplyL0:384`, `NonrenewableL0:284`, `ResourceLoopDeltaClosed:103`, `GuardFlowD0:17`, `GradedKerFaceL0:8`, `PostPass1PrefixL0:7` |
| `2^29` | `4:2, 5:258, 6:121, 7:95, 8:36` | `FiniteSupplyL0:486`, `NonrenewableL0:246`, `ResourceLoopDeltaClosed:64`, `PostPass1PrefixL0:6`, `GuardFlowD0:5`, `ResourceLoopAutonomousD0:4` |
| `2^30` | `4:6, 5:282, 6:97, 7:94, 8:33` | `FiniteSupplyL0:547`, `NonrenewableL0:363`, `ResourceLoopDeltaClosed:54`, `GuardFlowD0:20`, `PostPass1PrefixL0:11`, `GradedKerFaceL0:4` |
| `2^31` | `5:303, 6:156, 7:18, 8:35` | `FiniteSupplyL0:568`, `NonrenewableL0:179`, `ResourceLoopDeltaClosed:110`, `ResourceLoopAutonomousD0:12`, `SynchronizedPairL0:6`, `GradedKerFaceL0:3` |

### Key Past-Forest Findings

1. **100% Zero-Test Capability Among High-Bit Irreducible Primes:** Every single profiled irreducible prime (`2,048 / 2,048`) is `ZeroTestCapable` (`98.88%` `FlatL0`, `1.12%` `GuardFlowD0`). Pure monotone sub-Turing programs do not survive irreducibility at 28–31 bits.
2. **Sharp Dissipative Transition (`is_conservative`):** Conservative primes fall nearly 7× from `30.66%` at `2^28` to `4.49%` at `2^31`, reflecting the higher probability that at least one instruction in a 3–4 op irreducible prime has zero targets (`ntarget == 0`), creating infinite-ray backward dissipation.
3. **Near-Total Backward Halting Basin Saturation:** Even on 5–8 variable `ZeroTestCapable` irreducible primes at 28–31 bits, Axiom 18 (`BackwardBasinSaturation`) saturates cleanly on `93.36%` of cases (`1,912 / 2,048`) at `stop_variable = 0`.
4. **Emergence of Level-3 Arithmetic Cone Pruning at 31 Bits:** In the first 64 primes of each window, Level-3 homogeneous cone pruning (`prime_decompose_level3`) found `0 / 64` extra prunable ops at `2^28..2^30`, rising to `3 / 64` (`4.69%`) at `2^31` where longer 4-op chains create arithmetically dead branches invisible to Level 1+2 boolean coexistence.

---

## 5. Representative 28–31b Irreducible Prime Exemplars

| Window | PID | Width | Ops | Conservative | `box_goe_permille` | Exact GoE | Basin Saturated (`cones` / `layers`) | Engine Classes |
| --- | ---: | ---: | ---: | :---: | ---: | :---: | :---: | --- |
| `2^28` | `268436342` | `5` | `4` | `false` | `910` | `1/1` | `true` (`1` / `1`) | `NonrenewableL0` |
| `2^28` | `268436343` | `5` | `4` | `false` | `910` | `1/1` | `true` (`2` / `1`) | `NonrenewableL0` |
| `2^28` | `268436360` | `5` | `4` | `false` | `890` | `1/1` | `true` (`5` / `2`) | `FiniteSupplyL0`, `FiniteSupplyL0` |
| `2^29` | `536871006` | `7` | `3` | `false` | `695` | `1/1` | `true` (`2` / `1`) | `FiniteSupplyL0` |
| `2^29` | `536871656` | `5` | `4` | `false` | `910` | `1/1` | `true` (`1` / `1`) | `NonrenewableL0` |
| `2^30` | `1073742126` | `7` | `3` | `false` | `859` | `1/1` | `true` (`2` / `1`) | `FiniteSupplyL0`, `FiniteSupplyL0` |
| `2^30` | `1073742130` | `7` | `3` | `true` | `882` | `1/1` | `true` (`2` / `1`) | `ResourceLoopDeltaClosed` |
| `2^31` | `2147483934` | `6` | `3` | `false` | `814` | `1/1` | `true` (`4` / `2`) | `FiniteSupplyL0` |
| `2^31` | `2147485861` | `6` | `4` | `false` | `937` | `1/1` | `true` (`1` / `1`) | `FiniteSupplyL0`, `FiniteSupplyL0` |
| `2^31` | `2147485972` | `6` | `4` | `false` | `904` | `1/1` | `true` (`6` / `2`) | `FiniteSupplyL0` |
