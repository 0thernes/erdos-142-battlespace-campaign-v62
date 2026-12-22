/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Root module for Campaign v62.0 (`erdos-142-battlespace-campaign-v62`).
Imports all 7 standalone zero-Mathlib Lean 4.36.0 modules:
  1. `CampaignV62.RatLog`                         — Exact `QRat`, `gcdFuel`, `geom_tail_nat_bound`, `log2Hi`/`log2Lo`
  2. `CampaignV62.Behrend4cAndTier6Sweep`         — `C_4c < 2.505331884318` reclamation + `k=62` lift + ALL 21 NEW Tier-6 records `C_44..C_64` (32/32 Outright!)
  3. `CampaignV62.Tier4And5SweepRecords`          — ALL 10 NEW Tier-4/5 records `k=14..21, 26..27` + 6 upgrades (`16/16` Tier-5 sweep, `51/51` `k=14..64`)
  4. `CampaignV62.Paley257AndCornersZ6`           — Universal exact Paley `r_sq(ℤ/pℤ)=α(P_p)` for ALL 15 NEW primes `97..257` + exact `c₂(ℤ/6ℤ)=15` + `c₂(ℤ/7ℤ)≥20`
  5. `CampaignV62.Box3AndCorners3D`               — Unconditional all-`N` 3D box-norm `□³` octic CS (`S⁸ ≤ N¹⁸ · □³`) + 3D corners→4-AP lift
  6. `CampaignV62.CrootSisaskChangAndU3Bilinear`  — Unconditional `𝔽₂ⁿ` Walsh/Parseval + Croot–Sisask `L^{2m}` + Chang + `U³` derivative/quadratic-phase invariance
  7. `CampaignV62.HigherOrderU4CompositeAndSOS`   — Unconditional cubic depolarization + `U⁴` spectral identity + composite coset transfer + 3-AP saturation + SOS4/SOS6 PSD

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero floats.
-/

import CampaignV62.RatLog
import CampaignV62.Behrend4cAndTier6Sweep
import CampaignV62.Tier4And5SweepRecords
import CampaignV62.Paley257AndCornersZ6
import CampaignV62.Box3AndCorners3D
import CampaignV62.CrootSisaskChangAndU3Bilinear
import CampaignV62.HigherOrderU4CompositeAndSOS
