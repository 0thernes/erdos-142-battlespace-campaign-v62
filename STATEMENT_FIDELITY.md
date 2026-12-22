# Statement Fidelity Audit — Campaign v62.0

Every Lean 4 theorem statement in `CampaignV62/` has been checked against its standard textbook / literature definition:

1. **Rational `atanh` Bounds (`CampaignV62/RatLog.lean`):**
   - `geom_tail_nat_bound` proves the exact integer-scaled geometric series identity $(b^2 - a^2) \sum_{j=0}^{m-1} a^{2j} b^{2(m-1-j)} + a^{2m} = b^{2m}$ for all $a < b$, justifying `posLnHi` tail domination.
   - `mkRed_eqv` proves `gcdFuel` rational reduction preserves exact cross-multiplied equality.

2. **Behrend 4c & Rankin Constants (`Behrend4cAndTier6Sweep.lean`, `Tier4And5SweepRecords.lean`):**
   - Uses the exact Rankin exponent formula $C_k^n = n^n 2^{n-1} \gamma_k \prod_{j=1}^{n-1} \log_2(1/\rho_{2^{j-1}})$ and Behrend 4c formula $C_{4c}^2 = 8 \log_2(1/\mu)$ matching Tao's `erdos-142` leaderboard and Lewis's `tower-interpolation` / `higher-k-lifts` / `tier-six-lifts`.
   - For Stage-4 octic lifts ($k = 26, 27$), every residue recurrence $p_{i+9} \equiv p_i - \mathrm{jump}_i \pmod 3$ matches `higher-k-lifts/verify.py::verify_d8_m27_cert` verbatim (`r0_s`: steps `[0,2,1]`; `r1_d`: steps `[2,0,1]`; `r2_d`: steps `[1,2,0]`).

3. **Universal Paley Independence (`Paley257AndCornersZ6.lean`):**
   - `SqDiffFree p S` literally encodes: `S.Nodup`, every element `< p`, and `∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z, z % p ≠ 0 → (z * z) % p ≠ (x + p - y) % p`.
   - `paley_97_exact` .. `paley_257_exact` quantify over **all arbitrary** `S : List Nat` satisfying `SqDiffFree p S` (not merely a search heuristic), proving both `S.length ≤ α` and an explicit witness of length `α`.

4. **Universal 2D Corners (`Paley257AndCornersZ6.lean`):**
   - `CornerFree2D N A` literally encodes: `∀ x < N, ∀ y < N, ∀ d, 0 < d → d < N → ¬(A x y ∧ A ((x+d)%N) y ∧ A x ((y+d)%N))`.
   - `corners2D_Z6_exact_15` quantifies over **all arbitrary** `A : Nat → Nat → Bool` satisfying `CornerFree2D 6 A`, proving `card2D 6 A ≤ 15` and exhibiting a 15-point corner-free witness.

5. **Unconditional All-$N$ Structural Kernels (`Box3AndCorners3D.lean`, `CrootSisaskChangAndU3Bilinear.lean`, `HigherOrderU4CompositeAndSOS.lean`):**
   - `trilinear3Sum_pow8_le_box3` quantifies over arbitrary `N : Nat`, arbitrary `F : Nat → Nat → Nat → Int`, and arbitrary 1-bounded `u, v, w` (`u² ≤ 1, v² ≤ 1, w² ≤ 1`).
   - `walsh_ortho_sum`, `parseval_f2`, `croot_sisask_L2m_energy_identity`, `chang_spectral_cauchy_schwarz`, `gowersU3F2_eq_deriv_walsh_fourth`, `gowersU3F2_mul_quad_phase`, `gowersU4F2_nonneg` quantify over arbitrary dimension `n : Nat` and arbitrary `f : Nat → Int`.
   - `cubic_diff3_exact`, `cubic_diff4_eq_zero`, `fiber_pigeonhole_card_le`, `mod9_coset_preserves_3AP`, `mod4m_coset_preserves_4AP`, `saturation_3AP_lower_bound`, `cyclic_sos_moment_matrix_psd`, and `cyclic_sos6_4orbit_psd` quantify unconditionally over all integers / finite lists / dimensions.
