/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Strict `#print axioms` audit across ALL 7 modules of Campaign v62.0.
Every audited theorem MUST use ONLY Lean 4 standard axioms strictly within
`[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO custom axioms.
-/

import CampaignV62

-- Module 1: RatLog
#print axioms CampaignV62.QRat.mkRed_eqv
#print axioms CampaignV62.QRat.lt_trans
#print axioms CampaignV62.QRat.geom_tail_nat_bound

-- Module 2: Behrend 4c Reclamation + Tier-6 Complete 32/32 Sweep (k = 44..64)
#print axioms CampaignV62.Behrend4cTier6.c4c_v62_atanh_beats_lewis
#print axioms CampaignV62.Behrend4cTier6.tier6_k62_s2_lift_all324_certified
#print axioms CampaignV62.Behrend4cTier6.tier6_all21_v62_records_beat_lewis

-- Module 3: Tier-4 & Tier-5 Complete 16/16 Sweep + 51/51 Consecutive k = 14..64
#print axioms CampaignV62.Tier4And5Sweep.s2_p5_all5_v62_certified
#print axioms CampaignV62.Tier4And5Sweep.s3_d4m3_all5_v62_certified
#print axioms CampaignV62.Tier4And5Sweep.d8_mixed_k26_all12_certified
#print axioms CampaignV62.Tier4And5Sweep.k26_octic_all2187_certified
#print axioms CampaignV62.Tier4And5Sweep.k27_octic_all2187_certified
#print axioms CampaignV62.Tier4And5Sweep.tier45_all19_consecutive_records_beat_lewis

-- Module 4: Universal Exact Paley Independence (ALL 15 NEW primes 97..257) + Exact c_2(Z/6Z) = 15 + c_2(Z/7Z) >= 20
#print axioms CampaignV62.PaleyAndCorners.noCliqueFuel_sound
#print axioms CampaignV62.PaleyAndCorners.sqDiffFree_card_le_of_paleyCert
#print axioms CampaignV62.PaleyAndCorners.paley_97_exact
#print axioms CampaignV62.PaleyAndCorners.paley_101_exact
#print axioms CampaignV62.PaleyAndCorners.paley_109_exact
#print axioms CampaignV62.PaleyAndCorners.paley_113_exact
#print axioms CampaignV62.PaleyAndCorners.paley_137_exact
#print axioms CampaignV62.PaleyAndCorners.paley_149_exact
#print axioms CampaignV62.PaleyAndCorners.paley_157_exact
#print axioms CampaignV62.PaleyAndCorners.paley_173_exact
#print axioms CampaignV62.PaleyAndCorners.paley_181_exact
#print axioms CampaignV62.PaleyAndCorners.paley_193_exact
#print axioms CampaignV62.PaleyAndCorners.paley_197_exact
#print axioms CampaignV62.PaleyAndCorners.paley_229_exact
#print axioms CampaignV62.PaleyAndCorners.paley_233_exact
#print axioms CampaignV62.PaleyAndCorners.paley_241_exact
#print axioms CampaignV62.PaleyAndCorners.paley_257_exact
#print axioms CampaignV62.PaleyAndCorners.corners2D_Z6_exact_15
#print axioms CampaignV62.PaleyAndCorners.corners2D_Z7_lower_20

-- Module 5: Unconditional All-N 3D Box-Norm □³ Octic Control & 3D Corners -> 4-AP Bridge
#print axioms CampaignV62.Box3Corners3D.cauchy_schwarz_int
#print axioms CampaignV62.Box3Corners3D.box3Norm_nonneg
#print axioms CampaignV62.Box3Corners3D.trilinear3Sum_pow8_le_box3
#print axioms CampaignV62.Box3Corners3D.corners3D_lift_from_4APFree

-- Module 6: Unconditional F_2^n Walsh/Parseval, Croot-Sisask L^{2m}, Chang, and U³ Core
#print axioms CampaignV62.CrootSisaskU3.walsh_ortho_sum
#print axioms CampaignV62.CrootSisaskU3.parseval_f2
#print axioms CampaignV62.CrootSisaskU3.croot_sisask_L2m_energy_identity
#print axioms CampaignV62.CrootSisaskU3.chang_spectral_cauchy_schwarz
#print axioms CampaignV62.CrootSisaskU3.gowersU3F2_eq_deriv_walsh_fourth
#print axioms CampaignV62.CrootSisaskU3.gowersU3F2_nonneg
#print axioms CampaignV62.CrootSisaskU3.gowersU3F2_mul_quad_phase

-- Module 7: Unconditional Cubic Depolarization, U⁴, Composite Torsion, Saturation, and SOS4/SOS6 PSD
#print axioms CampaignV62.HigherOrderCompositeSOS.cubic_diff3_exact
#print axioms CampaignV62.HigherOrderCompositeSOS.cubic_diff4_eq_zero
#print axioms CampaignV62.HigherOrderCompositeSOS.gowersU4F2_nonneg
#print axioms CampaignV62.HigherOrderCompositeSOS.gowersU4F2_eq_double_deriv_walsh_fourth
#print axioms CampaignV62.HigherOrderCompositeSOS.fiber_pigeonhole_card_le
#print axioms CampaignV62.HigherOrderCompositeSOS.mod9_coset_preserves_3AP
#print axioms CampaignV62.HigherOrderCompositeSOS.mod4m_coset_preserves_4AP
#print axioms CampaignV62.HigherOrderCompositeSOS.saturation_3AP_lower_bound
#print axioms CampaignV62.HigherOrderCompositeSOS.odd_family_sum_free
#print axioms CampaignV62.HigherOrderCompositeSOS.upper_half_sum_free
#print axioms CampaignV62.HigherOrderCompositeSOS.cyclic_sos_moment_matrix_psd
#print axioms CampaignV62.HigherOrderCompositeSOS.cyclic_sos6_4orbit_psd
