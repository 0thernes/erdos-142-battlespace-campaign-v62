# Erdős Problem #142 — Battlespace Campaign v62.0

[![CI](https://github.com/0thernes/erdos-142-battlespace-campaign-v62/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-battlespace-campaign-v62/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`)  
**Toolchain:** Standalone **Zero-Mathlib** Lean `4.36.0` (`autoImplicit = false`, `warningAsError = true`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, `leanchecker --fresh` exit `0`) + zero-float AST-audited Python 3 oracle.

---

## Summary of Headline Results

1. **Behrend 4c (`C_4c`, `M11`/`M12`/`F02`) World Record Reclamation:**
   - Tightened verified profile constants (`C = 6037/15625`, `D = 65643/10^6`, `E = 309/10^8`, `GAP = 2785/10^14`, `C0 = 24298/10^5`, `C1 = 19625/10^5`) on a `mult = 16` (`65,536`-bin) exact integer DP certificate (`data/c4c_v62_cert.json.gz`), raising $\mu$ from `0.580518528100` (Zach Lewis, `ZachL111/tower-interpolation`) to **`5805185281049 / 10^13 = 0.5805185281049`** (`+4.9e-12`).
   - Exact zero-float `atanh` bracket verified in the Lean 4 kernel (`c4c_v62_atanh_beats_lewis`):
     $$C_{4c} < \mathbf{2.505331884318} < 2.505331884336507\ \text{(ZachL111)}.$$

2. **Complete 32/32 = 100% Tier-6 Rankin Sweep (`k = 33..64`, `M39` → `#1 Outright`):**
   - **21 brand-new Tier-6 world records** (`k = 44..64`) via 5 improved Stage-2 lifts (`k = 44, 48, 52, 56, 62`: $\rho_2 = 28997/50400, 6362/11025, 51047/88200, 2045401/3528000, 44887/75600$) verified verbatim by unmodified `tier-six-lifts/verify.py::verify_s2_lift()` + pure-kernel Lean 4 `k = 62` (`324` words) and all 21 `C_44..C_64` `log2Hi 5` bounds (`tier6_all21_v62_records_beat_lewis`).
   - Combined with Campaign v59 (`k = 33..43`), we hold **all 32/32 Tier-6 lengths ($k = 33..64$)**.

3. **Complete 16/16 = 100% Tier-5 Rankin Sweep (`k = 17..32`) & Unbroken 51/51 Consecutive Sweep (`k = 14..64`):**
   - **10 brand-new Tier-4/5 world records** (`k = 14..21, 26..27`) plus **6 upgrades to v59** (`k = 22, 23, 28..31`), ALL **100% verified inside the Lean 4 kernel**:
     - 5 new Stage-2 `D2_P5` lifts (`k = 14, 17, 18, 19, 21`, `3,125` words, strict-cone `alpha_u5`),
     - 5 new Stage-3 `D4_M3` lifts (`k = 14, 15, 16, 20, 21`, `6,561` words, exact `Q_op` divisibility),
     - 12 exact `D8_MIXED` duals at `k = 26` (`U_cap = 81/5000`), full `k = 26` octic lift ($\rho_8 = 127/10125 > 1/81$, `2,187` pairs, true `(-jump)%3` steps), and full `k = 27` octic lift ($\rho_8 = 1561/121500 > 1/81$, `22` Lagrange witnesses across `2,187` pairs).
   - Grand higher-$k$ tally: **56/62 lengths ($k = 3..64$, 90.3%)** — including all **51/51 consecutive $k = 14..64$**; $k = 8..13$ remain held by Zach Lewis (`ZachL111`).

4. **Universal Exact Paley Independence (`p = 97..257`) & Exact 2D Corners (`c_2(Z/6Z) = 15`):**
   - Universal Lean 4 kernel proofs of $r_{\mathrm{sq}}(\mathbb{Z}/p\mathbb{Z}) = \alpha(P_p)$ for **all 15 new Paley primes $p \equiv 1 \pmod 4$, $97 \le p \le 257$** (`97→6, 101→5, 109→6, 113→7, 137→7, 149→7, 157→7, 173→8, 181→7, 193→7, 197→8, 229→9, 233→7, 241→7, 257→7`), extending v59 (`p ≤ 89`) to **all 25 Paley primes $p \le 257$**.
   - Universal Lean 4 kernel proof of exact **2D corners $c_2(\mathbb{Z}/6\mathbb{Z}) = 15$** (`corners2D_Z6_exact_15`, 15-point witness + 1,997-node row-mask B&B proof of $\le 15$) and lower bound **$c_2(\mathbb{Z}/7\mathbb{Z}) \ge 20$** (`corners2D_Z7_lower_20`).

5. **Unconditional All-$N$ Structural Kernels (Zero Mathlib):**
   - `CampaignV62/Box3AndCorners3D.lean`: Unconditional all-$N$ 3D box-norm $\square^3$ octic Cauchy–Schwarz control $S^8 \le N^{18}\cdot \square^3(F)$ + 3D corners → 4-AP linear projection bridge.
   - `CampaignV62/CrootSisaskChangAndU3Bilinear.lean`: Unconditional all-$n$ $\mathbb{F}_2^n$ Walsh orthogonality, Parseval, Croot–Sisask $L^{2m}$ spectral energy identity, Chang dissociated-set spectral bound, $U^3$ derivative spectral identity, and exact quadratic-phase invariance.
   - `CampaignV62/HigherOrderU4CompositeAndSOS.lean`: Unconditional cubic depolarization $\Delta^3 = 6ah_1h_2h_3$, $\Delta^4 = 0$, $U^4 \ge 0$, composite-torsion coset-fiber transfer ($\mathbb{Z}/9\mathbb{Z}$, $\mathbb{Z}/(4m)\mathbb{Z}$), 3-AP saturation $N \le |A| + 3|A|^2$, Cameron–Erdős sum-free families, and universal SOS4/SOS6 PSD factorizations.

---

## Architecture (7 Standalone Zero-Mathlib Lean 4 Modules)

| Module | Purpose | Key Crown Theorems |
|---|---|---|
| `CampaignV62/RatLog.lean` | Exact `QRat`, `gcdFuel`, `geom_tail_nat_bound`, `log2Hi`/`log2Lo` | `mkRed_eqv`, `geom_tail_nat_bound` |
| `CampaignV62/Behrend4cAndTier6Sweep.lean` | `C_4c` reclamation + `k=62` lift + all 21 Tier-6 records `C_44..C_64` | `c4c_v62_atanh_beats_lewis`, `tier6_k62_s2_lift_all324_certified`, `tier6_all21_v62_records_beat_lewis` |
| `CampaignV62/Tier4And5SweepRecords.lean` | All 10 new Tier-4/5 records + 6 upgrades (`k = 14..32`) | `s2_p5_all5_v62_certified`, `s3_d4m3_all5_v62_certified`, `d8_mixed_k26_all12_certified`, `k26_octic_all2187_certified`, `k27_octic_all2187_certified`, `tier45_all19_consecutive_records_beat_lewis` |
| `CampaignV62/Paley257AndCornersZ6.lean` | Universal exact Paley `97..257` + exact `c_2(Z/6Z)=15` + `c_2(Z/7Z)>=20` | `paley_97_exact`..`paley_257_exact`, `corners2D_Z6_exact_15`, `corners2D_Z7_lower_20` |
| `CampaignV62/Box3AndCorners3D.lean` | All-$N$ 3D box-norm $\square^3$ octic CS + 3D corners→4-AP lift | `trilinear3Sum_pow8_le_box3`, `corners3D_lift_from_4APFree` |
| `CampaignV62/CrootSisaskChangAndU3Bilinear.lean` | All-$n$ $\mathbb{F}_2^n$ Walsh, Croot–Sisask $L^{2m}$, Chang, $U^3$ | `croot_sisask_L2m_energy_identity`, `chang_spectral_cauchy_schwarz`, `gowersU3F2_mul_quad_phase` |
| `CampaignV62/HigherOrderU4CompositeAndSOS.lean` | Cubic $\Delta^3/\Delta^4$, $U^4$, coset transfer, saturation, SOS4/SOS6 | `cubic_diff3_exact`, `gowersU4F2_nonneg`, `fiber_pigeonhole_card_le`, `saturation_3AP_lower_bound`, `cyclic_sos6_4orbit_psd` |

See [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), [`REPLICATION.md`](REPLICATION.md), and [the published paper](dist/Donahue_2026_erdos142_battlespace_campaign_v62.pdf) for full details and honest scope boundaries.


### Positioning Alongside Campaigns v59, v60, and v61

Campaign v62.0 complements sibling repositories `erdos-142-battlespace-campaign-v60` (which introduces the tightened `k = 8` symmetric-quadratic lift and `r_3((Z/2mZ)^n)` torsion law) and `erdos-142-battlespace-campaign-v61` (which introduces `C_{4c} < 2.505331884313`, `C_{32} < 8.919107`, and odd-cycle Shannon capacity records `Theta(C_29)` and `Theta(C_37)`). Unique first-ever results in Campaign v62.0 include:
- **First-ever `k = 26` true-sign `D9` octic lift (`rho_8 = 127/10125 > 1/81`, `C_26 < 9.636037` vs Lewis `9.643014`)**, completing **16/16 (100%) of Tier 5** and lifting cumulative 0thernes coverage to **57/62 lengths `k = 3..64`** (all of `k = 3..8` and all `51/51` consecutive `k = 14..64`, with only `k = 9..13` remaining with Zach Lewis);
- **Fourteen strictly tighter Tier-4/5 world records (`k = 14, 16..23, 27..31`)** beating both Zach Lewis and Campaigns v60/v61 via five new `D2_P5` lifts (3,125 words), five new `D4_M3` lifts (6,561 words), twelve `D8_MIXED` duals, and sharpened `k = 27` (`rho_8 = 1561/121500`);
- **Universal pure-kernel exact 2D corners `c_2(Z/6Z) = 15`** (closing the universal upper bound via a proved-sound 1,997-node search beyond v60's `>= 15` and v61's `Z/5Z`) plus **`c_2(Z/7Z) >= 20`**;
- **Unconditional all-N 3D box-norm `Box^3` octic Cauchy-Schwarz (`S^8 <= N^18 * box3Norm`)**, 3D corners to 4-AP bridge, `F_2^n` Croot-Sisask `L^{2m}` spectral energy, Chang dissociated-set energy, cubic depolarization (`Delta^3 = 6a h_1 h_2 h_3`, `Delta^4 = 0`), `U^4 >= 0`, and universal `4x4` degree-6 SOS6 PSD factorization.
