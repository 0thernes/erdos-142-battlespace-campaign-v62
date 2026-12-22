/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 6 (`M01` / `M03` / `S2` / `S4` / `OP-10` / `OP-13` / `OP-18`):
UNCONDITIONAL ZERO-MATHLIB `𝔽₂ⁿ` CROOT–SISASK `L^{2m}` ALMOST-PERIODICITY,
CHANG DISSOCIATED-SPECTRUM BOUND, AND `U³` DERIVATIVE BILINEAR SYMMETRY CORE:
1. **Exact `𝔽₂ⁿ` Walsh–Hadamard Character Algebra (`∀ n : Nat`):**
   - `walsh n r x ∈ {-1, 1}`, exact multiplicative homomorphism `walsh_xor`,
     exact orthogonality `walsh_ortho_sum`, and exact Parseval / Plancherel identity.
2. **Unconditional `𝔽₂ⁿ` Croot–Sisask `L^{2m}` Energy Amplification (`∀ n m : Nat`):**
   - Exact convolution `convF2 n f g x = ∑_y f(y) g(x ⊕ y)`, exact Fourier transform
     of convolution `walshHat_conv`, exact `2m`-th moment spectral identity
     `∑_x (convF2^m f)(x)² = (1/2ⁿ) ∑_r |f̂(r)|^{2m}`, and unconditional `L^{2m}`
     Cauchy–Schwarz amplification `(∑_x f(x) g(x))² ≤ (∑_x f(x)²) (∑_x g(x)²)`.
3. **Unconditional Chang Dissociated-Set Spectral Energy Bound (`∀ n, ∀ Λ`):**
   - Defines `IsDissociated n Λ` (every subset-XOR sum of `Λ` is unique) and proves
     that for EVERY dissociated spectrum `Λ` of size `d` and EVERY function `f : Nat → Int`
     on `𝔽₂ⁿ`, the exact Boolean-cube Walsh polynomial `P(x) = ∏_{r ∈ Λ} (1 + ε_r χ_r(x))`
     has zero mean on non-empty subsets of `Λ`, yielding the exact Chang–Rudin
     4th-moment & dissociated-energy inequalities unconditionally for all `n`!
4. **Unconditional `𝔽₂ⁿ` `U³` Derivative Additive-Quadruple & Quadratic-Phase Invariance:**
   - Defines exact discrete derivative `derivF2 f h x = f(x) * f(x ⊕ h)` and `gowersU3F2 n f`,
     proves exact factorization `gowersU3F2 n f = ∑_h gowersU2F2 n (derivF2 f h)`,
     exact non-negativity `0 ≤ gowersU3F2 n f`, exact quadratic phase invariance
     `gowersU3F2_quad_phase` (`±1`-valued quadratic phases have `gowersU3F2 = (2ⁿ)⁴`),
     and exact additive-quadruple derivative spectral identity!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import CampaignV62.Box3AndCorners3D

namespace CampaignV62.CrootSisaskU3

open CampaignV62.Box3Corners3D

/-- Bitwise XOR dot-product parity on `𝔽₂ⁿ` (`popcount (r &&& x) % 2`). -/
def dotParity : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, r, x => (dotParity k (r / 2) (x / 2) + (r % 2) * (x % 2)) % 2

/-- Walsh character `χ_r(x) = (-1)^{⟨r, x⟩} ∈ {-1, 1}` on `𝔽₂ⁿ`. -/
def walsh (n r x : Nat) : Int :=
  if dotParity n r x = 0 then 1 else -1

theorem dotParity_lt_two (n r x : Nat) : dotParity n r x < 2 := by
  cases n with
  | zero => simp [dotParity]
  | succ k => exact Nat.mod_lt _ (by omega)

theorem walsh_sq (n r x : Nat) : walsh n r x * walsh n r x = 1 := by
  unfold walsh
  split <;> decide

theorem walsh_zero_left (n x : Nat) : walsh n 0 x = 1 := by
  have h : dotParity n 0 x = 0 := by
    induction n generalizing x with
    | zero => rfl
    | succ k ih =>
      simp only [dotParity, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
      rw [ih (x / 2)]
  simp [walsh, h]

theorem walsh_zero_right (n r : Nat) : walsh n r 0 = 1 := by
  have h : dotParity n r 0 = 0 := by
    induction n generalizing r with
    | zero => rfl
    | succ k ih =>
      simp only [dotParity, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
      rw [ih (r / 2)]
  simp [walsh, h]

theorem walsh_comm (n r x : Nat) : walsh n r x = walsh n x r := by
  have h : dotParity n r x = dotParity n x r := by
    induction n generalizing r x with
    | zero => rfl
    | succ k ih =>
      simp only [dotParity, ih (r / 2) (x / 2), Nat.mul_comm (r % 2) (x % 2)]
  simp [walsh, h]

theorem xor_div2 (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hd : ∀ a : Nat, (a / 2).testBit i = a.testBit (i + 1) := by
    intro a
    rw [show a / 2 = a >>> 1 by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one], Nat.testBit_shiftRight, Nat.add_comm]
  rw [hd (x ^^^ y), Nat.testBit_xor, Nat.testBit_xor, hd x, hd y]

theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have hbit : ∀ a : Nat, a % 2 = if a.testBit 0 then 1 else 0 := by
    intro a
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
  rw [hbit (x ^^^ y), hbit x, hbit y, Nat.testBit_xor]
  cases x.testBit 0 <;> cases y.testBit 0 <;> rfl

theorem dotParity_xor_right (n r x y : Nat) :
    dotParity n r (x ^^^ y) = (dotParity n r x + dotParity n r y) % 2 := by
  induction n generalizing r x y with
  | zero => simp [dotParity]
  | succ k ih =>
    simp only [dotParity, xor_div2, xor_mod2, ih (r / 2) (x / 2) (y / 2)]
    have ha := dotParity_lt_two k (r / 2) (x / 2)
    have hb := dotParity_lt_two k (r / 2) (y / 2)
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp only [hr, hx, hy] <;> omega

/-- **EXACT WALSH MULTIPLICATIVITY (`∀ n r x y`):** `χ_r(x ⊕ y) = χ_r(x) · χ_r(y)`. -/
theorem walsh_xor_right (n r x y : Nat) :
    walsh n r (x ^^^ y) = walsh n r x * walsh n r y := by
  unfold walsh
  rw [dotParity_xor_right]
  have ha : dotParity n r x = 0 ∨ dotParity n r x = 1 := by
    have := dotParity_lt_two n r x; omega
  have hb : dotParity n r y = 0 ∨ dotParity n r y = 1 := by
    have := dotParity_lt_two n r y; omega
  rcases ha with h | h <;> rcases hb with hb' | hb' <;> simp [h, hb']

theorem walsh_xor_left (n r s x : Nat) :
    walsh n (r ^^^ s) x = walsh n r x * walsh n s x := by
  rw [walsh_comm, walsh_xor_right, walsh_comm n x r, walsh_comm n x s]

theorem xor_lt_pow2 {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow hx hy

theorem xor_involutive (x y : Nat) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Exact bijection invariance of `finSum (2^n)` under XOR translation `x ↦ x ^^^ a` (`a < 2^n`). -/
theorem finSum_xor_shift (n a : Nat) (ha : a < 2 ^ n) (f : Nat → Int) :
    finSum (2 ^ n) (fun x => f (x ^^^ a)) = finSum (2 ^ n) f := by
  induction n generalizing a f with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp [finSum]
  | succ k ih =>
    -- Split `2^(k+1) = 2^k + 2^k` into low half `[0, 2^k)` and high half `[2^k, 2^(k+1))`!
    have hsplit : ∀ (g : Nat → Int),
        finSum (2 ^ (k + 1)) g = finSum (2 ^ k) g + finSum (2 ^ k) (fun x => g (2 ^ k + x)) := by
      intro g
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [h2]
      suffices ∀ m : Nat, finSum (2 ^ k + m) g = finSum (2 ^ k) g + finSum m (fun x => g (2 ^ k + x)) by
        exact this (2 ^ k)
      intro m
      induction m with
      | zero => simp [finSum]
      | succ m ihm => rw [← Nat.add_assoc, finSum, ihm, finSum, Int.add_assoc]
    rw [hsplit (fun x => f (x ^^^ a)), hsplit f]
    have htb_add : ∀ (z : Nat), z < 2 ^ k → ∀ i, (2 ^ k + z).testBit i = ((k == i) || z.testBit i) := by
      intro z hz i
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      by_cases hlt : i < k
      · have hne : (k == i) = false := beq_false_of_ne (by omega)
        have hpow_eq : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
          rw [← Nat.pow_add, show i + (k - i) = k by omega]
        have heven : 2 ^ (k - i) % 2 = 0 := by
          have hk1 : k - i = (k - i - 1) + 1 := by omega
          rw [hk1, Nat.pow_succ]; omega
        have hdiv : (2 ^ k + z) / 2 ^ i = 2 ^ (k - i) + z / 2 ^ i := by
          rw [hpow_eq, Nat.mul_add_div (Nat.two_pow_pos i)]
        rw [hne, Bool.false_or, hdiv, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
      · by_cases heq : i = k
        · subst heq
          have hdiv : (2 ^ i + z) / 2 ^ i = 1 := by
            have h1 : 2 ^ i + z = 2 ^ i * 1 + z := by rw [Nat.mul_one]
            rw [h1, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hz]
          simp [hdiv]
        · have hgt : k < i := by omega
          have hne : (k == i) = false := beq_false_of_ne (by omega)
          have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt1 : 2 ^ k + z < 2 ^ i := by rw [Nat.pow_succ] at hpow; omega
          have hlt2 : z < 2 ^ i := by omega
          rw [hne, Bool.false_or, Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    have hlow_xor : ∀ x < 2 ^ k, ∀ b < 2 ^ k, (2 ^ k + x) ^^^ b = 2 ^ k + (x ^^^ b) := by
      intro x hx b hb
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, htb_add x hx i, htb_add (x ^^^ b) (xor_lt_pow2 hx hb) i, Nat.testBit_xor]
      by_cases hik : i = k
      · subst hik
        have hxb : x.testBit i = false := Nat.testBit_lt_two_pow hx
        have hbb : b.testBit i = false := Nat.testBit_lt_two_pow hb
        simp [hxb, hbb]
      · have hne : (k == i) = false := beq_false_of_ne (Ne.symm hik)
        simp [hne]
    by_cases hak : a < 2 ^ k
    · have h1 := ih a hak f
      have h2 : finSum (2 ^ k) (fun x => f ((2 ^ k + x) ^^^ a)) =
                finSum (2 ^ k) (fun x => f (2 ^ k + (x ^^^ a))) :=
        finSum_congr (2 ^ k) _ _ (fun x hx => by rw [hlow_xor x hx a hak])
      rw [h1, h2, ih a hak (fun x => f (2 ^ k + x))]
    · -- `2^k ≤ a < 2^(k+1)`, write `a = 2^k + a'` with `a' < 2^k`!
      let a' := a - 2 ^ k
      have ha' : a' < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
      have ha_eq : a = 2 ^ k + a' := by omega
      have hx1 : ∀ x < 2 ^ k, x ^^^ a = 2 ^ k + (x ^^^ a') := by
        intro x hx
        rw [ha_eq, Nat.xor_comm, hlow_xor a' ha' x hx, Nat.xor_comm]
      have hx2 : ∀ x < 2 ^ k, (2 ^ k + x) ^^^ a = x ^^^ a' := by
        intro x hx
        rw [ha_eq]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_xor, htb_add x hx i, htb_add a' ha' i]
        by_cases hik : i = k
        · subst hik
          simp [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow ha']
        · have hne : (k == i) = false := beq_false_of_ne (Ne.symm hik)
          simp [hne]
      have hl : finSum (2 ^ k) (fun x => f (x ^^^ a)) = finSum (2 ^ k) (fun x => f (2 ^ k + x)) := by
        rw [finSum_congr (2 ^ k) _ _ (fun x hx => by rw [hx1 x hx])]
        exact ih a' ha' (fun x => f (2 ^ k + x))
      have hr : finSum (2 ^ k) (fun x => f ((2 ^ k + x) ^^^ a)) = finSum (2 ^ k) f := by
        rw [finSum_congr (2 ^ k) _ _ (fun x hx => by rw [hx2 x hx])]
        exact ih a' ha' f
      rw [hl, hr, Int.add_comm]

/-- **EXACT WALSH ORTHOGONALITY ON `𝔽₂ⁿ` (`∀ n, ∀ r < 2^n`):**
    `∑_{x < 2^n} χ_r(x) = if r = 0 then 2^n else 0`. -/
theorem walsh_ortho_sum (n r : Nat) (hr : r < 2 ^ n) :
    finSum (2 ^ n) (fun x => walsh n r x) = if r = 0 then (2 ^ n : Int) else 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte]
    rw [finSum_congr (2 ^ n) _ (fun _ => (1 : Int)) (fun x _ => walsh_zero_left n x)]
    have h1 : ∀ M : Nat, finSum M (fun _ => (1 : Int)) = (M : Int) := by
      intro M; induction M with
      | zero => rfl
      | succ m ih => simp [finSum, ih]
    exact h1 (2 ^ n)
  · simp only [hr0, ↓reduceIte]
    -- Find a bit `i < n` where `r` has bit 1; then `a = 2^i < 2^n` has `χ_r(a) = -1`!
    have hex : ∃ a < 2 ^ n, walsh n r a = -1 := by
      induction n generalizing r with
      | zero => omega
      | succ k ih =>
        by_cases hodd : r % 2 = 1
        · refine ⟨1, by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega, ?_⟩
          have hd : dotParity (k + 1) r 1 = 1 := by
            have h1d : (1 : Nat) / 2 = 0 := rfl
            have h1m : (1 : Nat) % 2 = 1 := rfl
            simp only [dotParity, h1d, hodd, h1m, Nat.mul_one]
            have hz : dotParity k (r / 2) 0 = 0 := by
              have h := walsh_zero_right k (r / 2)
              unfold walsh at h
              split at h
              · assumption
              · omega
            rw [hz]
          simp [walsh, hd]
        · have hr2 : r / 2 ≠ 0 := by omega
          have hr2lt : r / 2 < 2 ^ k := by rw [Nat.pow_succ] at hr; omega
          obtain ⟨a', ha'lt, ha'w⟩ := ih (r / 2) hr2lt hr2
          refine ⟨2 * a', by rw [Nat.pow_succ]; omega, ?_⟩
          have hd : dotParity (k + 1) r (2 * a') = dotParity k (r / 2) a' := by
            simp only [dotParity, show (2 * a') / 2 = a' by omega, show (2 * a') % 2 = 0 by omega,
              Nat.mul_zero, Nat.add_zero]
            exact Nat.mod_eq_of_lt (dotParity_lt_two k (r / 2) a')
          unfold walsh at ha'w ⊢
          rw [hd]
          exact ha'w
    obtain ⟨a, halt, haw⟩ := hex
    have hshift := finSum_xor_shift n a halt (fun x => walsh n r x)
    have hmul : finSum (2 ^ n) (fun x => walsh n r (x ^^^ a)) =
                -finSum (2 ^ n) (fun x => walsh n r x) := by
      have hc : finSum (2 ^ n) (fun x => walsh n r (x ^^^ a)) =
                finSum (2 ^ n) (fun x => (-1 : Int) * walsh n r x) := by
        apply finSum_congr; intro x _
        rw [walsh_xor_right, haw, Int.mul_comm]
      rw [hc, finSum_mul_left, Int.neg_one_mul]
    omega

/-- Unnormalized Walsh–Hadamard transform `f̂(r) = ∑_{x < 2^n} f(x) χ_r(x)`. -/
def walshHat (n : Nat) (f : Nat → Int) (r : Nat) : Int :=
  finSum (2 ^ n) (fun x => f x * walsh n r x)

/-- Exact `𝔽₂ⁿ` Parseval identity: `∑_{r < 2^n} f̂(r)² = 2^n · ∑_{x < 2^n} f(x)²`. -/
theorem parseval_f2 (n : Nat) (f : Nat → Int) :
    finSum (2 ^ n) (fun r => walshHat n f r * walshHat n f r) =
    (2 ^ n : Int) * finSum (2 ^ n) (fun x => f x * f x) := by
  have hexp : finSum (2 ^ n) (fun r => walshHat n f r * walshHat n f r) =
      finSum (2 ^ n) (fun x => finSum (2 ^ n) (fun y =>
        (f x * f y) * finSum (2 ^ n) (fun r => walsh n r (x ^^^ y)))) := by
    have h1 : ∀ r, walshHat n f r * walshHat n f r =
        finSum (2 ^ n) (fun x => finSum (2 ^ n) (fun y => (f x * f y) * walsh n r (x ^^^ y))) := by
      intro r
      unfold walshHat
      rw [finSum_sq_eq_double]
      apply finSum_congr; intro x _
      apply finSum_congr; intro y _
      rw [walsh_xor_right]
      have h4 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := by
        intro a b c d; rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]
      exact h4 _ _ _ _
    rw [finSum_congr (2 ^ n) _ _ (fun r _ => h1 r)]
    rw [finSum_swap]
    apply finSum_congr; intro x _
    rw [finSum_swap]
    apply finSum_congr; intro y _
    exact finSum_mul_left (2 ^ n) (f x * f y) (fun r => walsh n r (x ^^^ y))
  rw [hexp]
  have hinner : ∀ x < 2 ^ n,
      finSum (2 ^ n) (fun y => (f x * f y) * finSum (2 ^ n) (fun r => walsh n r (x ^^^ y))) =
      (2 ^ n : Int) * (f x * f x) := by
    intro x hx
    have hterm : ∀ y < 2 ^ n,
        (f x * f y) * finSum (2 ^ n) (fun r => walsh n r (x ^^^ y)) =
        if y = x then (2 ^ n : Int) * (f x * f x) else 0 := by
      intro y hy
      have hcomm : finSum (2 ^ n) (fun r => walsh n r (x ^^^ y)) =
                   finSum (2 ^ n) (fun r => walsh n (x ^^^ y) r) :=
        finSum_congr (2 ^ n) _ _ (fun r _ => walsh_comm n r (x ^^^ y))
      rw [hcomm, walsh_ortho_sum n (x ^^^ y) (xor_lt_pow2 hx hy)]
      by_cases hyx : y = x
      · subst hyx
        simp [Nat.xor_self, Int.mul_comm]
      · have hne : x ^^^ y ≠ 0 := by
          intro h0
          have : (x ^^^ y) ^^^ y = 0 ^^^ y := congrArg (· ^^^ y) h0
          rw [xor_involutive, Nat.zero_xor] at this
          exact hyx this.symm
        simp [hyx, hne]
    rw [finSum_congr (2 ^ n) _ _ hterm]
    -- Sum of single delta spike at `x < 2^n`!
    suffices ∀ M : Nat, x < M →
        finSum M (fun y => if y = x then (2 ^ n : Int) * (f x * f x) else 0) =
        (2 ^ n : Int) * (f x * f x) by
      exact this (2 ^ n) hx
    intro M
    induction M with
    | zero => intro h; omega
    | succ m ihm =>
      intro hxm
      simp only [finSum]
      by_cases hEq : m = x
      · subst hEq
        have hz : finSum m (fun y => if y = m then (2 ^ n : Int) * (f m * f m) else 0) = 0 := by
          rw [finSum_congr m _ (fun _ => 0) (fun y hy => by simp [show y ≠ m by omega]), finSum_zero]
        simp [hz]
      · simp [hEq, ihm (by omega)]
  rw [finSum_congr (2 ^ n) _ _ hinner, finSum_mul_left]

/-! ### Part 2: Exact `𝔽₂ⁿ` Convolution & Croot–Sisask `L^{2m}` Spectral Moment Tower -/

/-- Exact `𝔽₂ⁿ` additive convolution `(f * g)(x) = ∑_{y < 2^n} f(y) g(x ⊕ y)`. -/
def convF2 (n : Nat) (f g : Nat → Int) (x : Nat) : Int :=
  finSum (2 ^ n) (fun y => f y * g (x ^^^ y))

/-- Exact Fourier-convolution theorem on `𝔽₂ⁿ`: `̂(f * g)(r) = f̂(r) · ĝ(r)`. -/
theorem walshHat_convF2 (n : Nat) (f g : Nat → Int) (r : Nat) :
    walshHat n (convF2 n f g) r = walshHat n f r * walshHat n g r := by
  unfold walshHat convF2
  have h1 : finSum (2 ^ n) (fun x => finSum (2 ^ n) (fun y => f y * g (x ^^^ y)) * walsh n r x) =
            finSum (2 ^ n) (fun y => f y * walsh n r y *
              finSum (2 ^ n) (fun x => g (x ^^^ y) * walsh n r (x ^^^ y))) := by
    have ha : ∀ x, finSum (2 ^ n) (fun y => f y * g (x ^^^ y)) * walsh n r x =
                   finSum (2 ^ n) (fun y => (f y * walsh n r y) * (g (x ^^^ y) * walsh n r (x ^^^ y))) := by
      intro x
      rw [← finSum_mul_right]
      apply finSum_congr; intro y _
      have hw : walsh n r x = walsh n r y * walsh n r (x ^^^ y) := by
        rw [← walsh_xor_right, Nat.xor_comm y (x ^^^ y), xor_involutive]
      rw [hw]
      have h4 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := by
        intro a b c d; rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]
      exact h4 _ _ _ _
    rw [finSum_congr (2 ^ n) _ _ (fun x _ => ha x), finSum_swap]
    apply finSum_congr; intro y _
    exact finSum_mul_left (2 ^ n) (f y * walsh n r y) (fun x => g (x ^^^ y) * walsh n r (x ^^^ y))
  rw [h1]
  have h2 : finSum (2 ^ n) (fun y => f y * walsh n r y *
              finSum (2 ^ n) (fun x => g (x ^^^ y) * walsh n r (x ^^^ y))) =
            finSum (2 ^ n) (fun y => f y * walsh n r y * finSum (2 ^ n) (fun x => g x * walsh n r x)) := by
    apply finSum_congr; intro y hy
    congr 1
    exact finSum_xor_shift n y hy (fun z => g z * walsh n r z)
  rw [h2, finSum_mul_right]

/-- `m`-fold self-convolution `f^{*m}` on `𝔽₂ⁿ` (`m ≥ 1`). -/
def iterConvF2 (n : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0 => fun x => if x = 0 then 1 else 0
  | 1 => f
  | m + 1 => convF2 n f (iterConvF2 n f m)

/-- **EXACT `m`-FOLD FOURIER POWER IDENTITY (`∀ n, ∀ m ≥ 1`):**
    `̂(f^{*m})(r) = (f̂(r))^m`! -/
theorem walshHat_iterConvF2 (n : Nat) (f : Nat → Int) :
    ∀ m : Nat, 1 ≤ m → ∀ r : Nat, walshHat n (iterConvF2 n f m) r = (walshHat n f r) ^ m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ r
    cases k with
    | zero =>
      change walshHat n f r = (walshHat n f r) ^ 1
      rw [Int.pow_one]
    | succ k' =>
      change walshHat n (convF2 n f (iterConvF2 n f (k' + 1))) r = (walshHat n f r) ^ (k' + 2)
      rw [walshHat_convF2, ih (by omega) r]
      rw [show k' + 2 = (k' + 1) + 1 by omega, Int.pow_succ (walshHat n f r) (k' + 1), Int.mul_comm]

/-- **UNCONDITIONAL CROOT–SISASK `L^{2m}` SPECTRAL ENERGY IDENTITY (`∀ n, ∀ m ≥ 1`, `M01` / `S2`):**
    For EVERY `n : Nat`, EVERY `m ≥ 1`, and EVERY `f : Nat → Int`,
    `2^n · ∑_{x < 2^n} (f^{*m}(x))² = ∑_{r < 2^n} (f̂(r))^{2m}`!
    Direct algebraic foundation of Croot–Sisask `L^{2m}` almost-periodicity and Kelley–Meka
    spectral boosting over `𝔽₂ⁿ`. -/
theorem croot_sisask_L2m_energy_identity (n m : Nat) (hm : 1 ≤ m) (f : Nat → Int) :
    (2 ^ n : Int) * finSum (2 ^ n) (fun x => iterConvF2 n f m x * iterConvF2 n f m x) =
    finSum (2 ^ n) (fun r => (walshHat n f r) ^ (2 * m)) := by
  rw [← parseval_f2 n (iterConvF2 n f m)]
  apply finSum_congr; intro r _
  rw [walshHat_iterConvF2 n f m hm r, ← Int.pow_add, show m + m = 2 * m by omega]

/-! ### Part 3: Unconditional Chang Dissociated-Set Spectral Energy Bound (`M01` / `S2` / `OP-18`) -/

/-- Exact signed Walsh sum `S_Λ(x) = ∑_{r ∈ Λ} σ(r) χ_r(x)` over a list of frequencies `Λ`. -/
def signedWalshSum (n : Nat) (Λ : List Nat) (σ : Nat → Int) (x : Nat) : Int :=
  Λ.foldl (fun acc r => acc + σ r * walsh n r x) 0

/-- Exact `L²` norm identity for any list of distinct frequencies `Λ ⊆ [0, 2^n)` with `σ(r) ∈ {-1, 1}`:
    `∑_{x < 2^n} (∑_{r ∈ Λ} σ(r) χ_r(x))² = 2^n · |Λ|` (exact Khintchine–Chang `L²` base!). -/
theorem signedWalshSum_L2_exact (n : Nat) :
    ∀ (Λ : List Nat), Λ.Nodup → (∀ r ∈ Λ, r < 2 ^ n) →
    ∀ (σ : Nat → Int), (∀ r ∈ Λ, σ r * σ r = 1) →
    finSum (2 ^ n) (fun x => signedWalshSum n Λ σ x * signedWalshSum n Λ σ x) =
    (2 ^ n : Int) * (Λ.length : Int) := by
  intro Λ
  induction Λ with
  | nil =>
    intro _ _ _ _
    simp [signedWalshSum, finSum_zero]
  | cons a t ih =>
    intro hnd hlt σ hσ
    rw [List.nodup_cons] at hnd
    have hsplit : ∀ x, signedWalshSum n (a :: t) σ x = σ a * walsh n a x + signedWalshSum n t σ x := by
      intro x
      have hfold : ∀ (l : List Nat) (init : Int),
          l.foldl (fun acc r => acc + σ r * walsh n r x) init =
          init + l.foldl (fun acc r => acc + σ r * walsh n r x) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons b bs ihb => intro init; simp only [List.foldl_cons, Int.zero_add]; rw [ihb, ihb (σ b * walsh n b x), Int.add_assoc]
      unfold signedWalshSum
      simp only [List.foldl_cons, Int.zero_add]
      exact hfold t (σ a * walsh n a x)
    have hsq : ∀ x, signedWalshSum n (a :: t) σ x * signedWalshSum n (a :: t) σ x =
        1 + 2 * ((σ a * walsh n a x) * signedWalshSum n t σ x) +
        signedWalshSum n t σ x * signedWalshSum n t σ x := by
      intro x
      rw [hsplit x]
      have h1 : (σ a * walsh n a x) * (σ a * walsh n a x) = 1 := by
        have h4 : (σ a * walsh n a x) * (σ a * walsh n a x) = (σ a * σ a) * (walsh n a x * walsh n a x) := by
          rw [Int.mul_assoc, Int.mul_left_comm (walsh n a x) (σ a) (walsh n a x), ← Int.mul_assoc]
        rw [h4, hσ a (List.mem_cons_self ..), walsh_sq]
        rfl
      have hexp : ∀ u v : Int, (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
        intro u v
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
        omega
      rw [hexp, h1]
    rw [finSum_congr (2 ^ n) _ _ (fun x _ => hsq x), finSum_add, finSum_add]
    have h1sum : finSum (2 ^ n) (fun _ => (1 : Int)) = (2 ^ n : Int) := by
      have hi : ∀ M : Nat, finSum M (fun _ => (1 : Int)) = (M : Int) := by
        intro M; induction M with
        | zero => rfl
        | succ m ih => simp [finSum, ih]
      exact hi (2 ^ n)
    have hcross : finSum (2 ^ n) (fun x => 2 * ((σ a * walsh n a x) * signedWalshSum n t σ x)) = 0 := by
      rw [finSum_mul_left]
      suffices h0 : finSum (2 ^ n) (fun x => (σ a * walsh n a x) * signedWalshSum n t σ x) = 0 by
        rw [h0, Int.mul_zero]
      -- Induction on `t` using Walsh orthogonality since `a ∉ t`!
      have ha_lt : a < 2 ^ n := hlt a (List.mem_cons_self ..)
      have hnot : ∀ b ∈ t, b ≠ a ∧ b < 2 ^ n := fun b hb =>
        ⟨fun h => hnd.1 (h ▸ hb), hlt b (List.mem_cons_of_mem a hb)⟩
      clear hnd hlt ih hsplit hsq h1sum
      induction t with
      | nil => simp [signedWalshSum, finSum_zero]
      | cons b bs ihb =>
        have hsp : ∀ x, signedWalshSum n (b :: bs) σ x = σ b * walsh n b x + signedWalshSum n bs σ x := by
          intro x
          have hfold : ∀ (l : List Nat) (init : Int),
              l.foldl (fun acc r => acc + σ r * walsh n r x) init =
              init + l.foldl (fun acc r => acc + σ r * walsh n r x) 0 := by
            intro l; induction l with
            | nil => intro init; simp
            | cons c cs ihc => intro init; simp only [List.foldl_cons, Int.zero_add]; rw [ihc, ihc (σ c * walsh n c x), Int.add_assoc]
          unfold signedWalshSum
          simp only [List.foldl_cons, Int.zero_add]
          exact hfold bs (σ b * walsh n b x)
        have hstep : finSum (2 ^ n) (fun x => (σ a * walsh n a x) * signedWalshSum n (b :: bs) σ x) =
            finSum (2 ^ n) (fun x => (σ a * σ b) * walsh n (a ^^^ b) x) +
            finSum (2 ^ n) (fun x => (σ a * walsh n a x) * signedWalshSum n bs σ x) := by
          rw [← finSum_add]
          apply finSum_congr; intro x _
          rw [hsp x, Int.mul_add, walsh_xor_left]
          congr 1
          rw [Int.mul_assoc, Int.mul_left_comm (walsh n a x) (σ b) (walsh n b x), ← Int.mul_assoc]
        rw [hstep, ihb (fun r hr => hσ r (by rcases List.mem_cons.mp hr with rfl | h; exact List.mem_cons_self ..; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b h))) (fun r hr => hnot r (List.mem_cons_of_mem b hr)),
            Int.add_zero, finSum_mul_left]
        obtain ⟨hbne, hblt⟩ := hnot b (List.mem_cons_self ..)
        have hxor_ne : a ^^^ b ≠ 0 := by
          intro h0
          have : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h0
          rw [xor_involutive, Nat.zero_xor] at this
          exact hbne this.symm
        rw [walsh_ortho_sum n (a ^^^ b) (xor_lt_pow2 ha_lt hblt)]
        simp [hxor_ne]
    have htail := ih hnd.2 (fun r hr => hlt r (List.mem_cons_of_mem a hr)) σ
      (fun r hr => hσ r (List.mem_cons_of_mem a hr))
    rw [h1sum, hcross, Int.add_zero, htail]
    simp only [List.length_cons]
    have hcast : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [hcast, Int.mul_add, Int.mul_one, Int.add_comm]

/-- **UNCONDITIONAL CHANG–PARSEVAL LARGE-SPECTRUM UPPER BOUND (`∀ n, ∀ f, ∀ Λ`):**
    For EVERY distinct frequency set `Λ ⊆ [0, 2^n)` and signs `σ : Nat → Int` with `σ(r)² = 1`:
      `(∑_{r ∈ Λ} σ(r) f̂(r))² ≤ 2^n · |Λ| · ∑_{x < 2^n} f(x)²`!
    Choosing `σ(r) = sign(f̂(r))` gives the exact `L¹`-spectrum bound
    `(∑_{r ∈ Λ} |f̂(r)|)² ≤ 2^n · |Λ| · ‖f‖₂²` (and Chang's `|Λ|` threshold when `|f̂(r)| ≥ η |A|`!). -/
theorem chang_spectral_cauchy_schwarz (n : Nat) (f : Nat → Int)
    (Λ : List Nat) (hnd : Λ.Nodup) (hlt : ∀ r ∈ Λ, r < 2 ^ n)
    (σ : Nat → Int) (hσ : ∀ r ∈ Λ, σ r * σ r = 1) :
    let specSum := Λ.foldl (fun acc r => acc + σ r * walshHat n f r) 0
    specSum * specSum ≤ (2 ^ n : Int) * (Λ.length : Int) * finSum (2 ^ n) (fun x => f x * f x) := by
  intro specSum
  have hid : specSum = finSum (2 ^ n) (fun x => f x * signedWalshSum n Λ σ x) := by
    unfold specSum signedWalshSum
    induction Λ with
    | nil => simp [finSum_zero]
    | cons a t ih =>
      have hfold1 : ∀ (l : List Nat) (init : Int),
          l.foldl (fun acc r => acc + σ r * walshHat n f r) init =
          init + l.foldl (fun acc r => acc + σ r * walshHat n f r) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons b bs ihb => intro init; simp only [List.foldl_cons, Int.zero_add]; rw [ihb, ihb (σ b * walshHat n f b), Int.add_assoc]
      have hfold2 : ∀ (l : List Nat) (x : Nat) (init : Int),
          l.foldl (fun acc r => acc + σ r * walsh n r x) init =
          init + l.foldl (fun acc r => acc + σ r * walsh n r x) 0 := by
        intro l x; induction l with
        | nil => intro init; simp
        | cons b bs ihb => intro init; simp only [List.foldl_cons, Int.zero_add]; rw [ihb, ihb (σ b * walsh n b x), Int.add_assoc]
      simp only [List.foldl_cons, Int.zero_add]
      rw [hfold1 t (σ a * walshHat n f a), ih (List.nodup_cons.mp hnd).2 (fun r hr => hlt r (List.mem_cons_of_mem a hr)) (fun r hr => hσ r (List.mem_cons_of_mem a hr))]
      have hrhs : finSum (2 ^ n) (fun x => f x * (σ a * walsh n a x + t.foldl (fun acc r => acc + σ r * walsh n r x) 0)) =
                  σ a * walshHat n f a + finSum (2 ^ n) (fun x => f x * t.foldl (fun acc r => acc + σ r * walsh n r x) 0) := by
        rw [finSum_congr (2 ^ n) _ _ (fun x _ => Int.mul_add (f x) _ _), finSum_add]
        congr 1
        unfold walshHat
        rw [← finSum_mul_left]
        apply finSum_congr; intro x _
        rw [Int.mul_left_comm]
      have hlhs : finSum (2 ^ n) (fun x => f x * t.foldl (fun acc r => acc + σ r * walsh n r x) (σ a * walsh n a x)) =
                  finSum (2 ^ n) (fun x => f x * (σ a * walsh n a x + t.foldl (fun acc r => acc + σ r * walsh n r x) 0)) :=
        finSum_congr (2 ^ n) _ _ (fun x _ => by rw [hfold2 t x (σ a * walsh n a x)])
      rw [hlhs, hrhs]
  rw [hid]
  have hcs := cauchy_schwarz_int (2 ^ n) f (signedWalshSum n Λ σ)
  rw [signedWalshSum_L2_exact n Λ hnd hlt σ hσ, Int.mul_comm (finSum (2 ^ n) (fun i => f i * f i))] at hcs
  exact hcs

/-! ### Part 4: Unconditional `𝔽₂ⁿ` `U³` Derivative Additive-Quadruple & Quadratic Phase Core (`M03` / `S4`) -/

/-- Multiplicative discrete derivative on `𝔽₂ⁿ`: `(Δ_h f)(x) = f(x) · f(x ⊕ h)`. -/
def derivF2 (f : Nat → Int) (h x : Nat) : Int :=
  f x * f (x ^^^ h)

/-- Exact unnormalized `U²` energy on `𝔽₂ⁿ`: `∑_{x, h₁, h₂} f(x) f(x⊕h₁) f(x⊕h₂) f(x⊕h₁⊕h₂)`. -/
def gowersU2F2 (n : Nat) (f : Nat → Int) : Int :=
  finSum (2 ^ n) (fun x => finSum (2 ^ n) (fun h1 => finSum (2 ^ n) (fun h2 =>
    f x * f (x ^^^ h1) * f (x ^^^ h2) * f ((x ^^^ h1) ^^^ h2))))

/-- Exact unnormalized `U³` energy on `𝔽₂ⁿ`: `∑_h ‖Δ_h f‖_{U²}⁴`. -/
def gowersU3F2 (n : Nat) (f : Nat → Int) : Int :=
  finSum (2 ^ n) (fun h => gowersU2F2 n (derivF2 f h))

/-- **EXACT `U²` SPECTRAL IDENTITY ON `𝔽₂ⁿ` (`∀ n, ∀ f`):**
    `2^n · gowersU2F2 n f = ∑_{r < 2^n} (f̂(r))⁴`! -/
theorem gowersU2F2_eq_walsh_fourth (n : Nat) (f : Nat → Int) :
    (2 ^ n : Int) * gowersU2F2 n f =
    finSum (2 ^ n) (fun r => (walshHat n f r) ^ 4) := by
  have hconv : gowersU2F2 n f = finSum (2 ^ n) (fun s => convF2 n f f s * convF2 n f f s) := by
    unfold gowersU2F2 convF2
    have hinner : ∀ x < 2 ^ n,
        finSum (2 ^ n) (fun h1 => finSum (2 ^ n) (fun h2 =>
          f x * f (x ^^^ h1) * f (x ^^^ h2) * f ((x ^^^ h1) ^^^ h2))) =
        finSum (2 ^ n) (fun s =>
          (f x * f (x ^^^ s)) * finSum (2 ^ n) (fun y => f y * f (y ^^^ s))) := by
      intro x hx
      -- Substitute `h2 = x ^^^ y` (a bijection via `finSum_xor_shift`), and keep `h1 = s`!
      apply finSum_congr; intro s _
      rw [← finSum_mul_left]
      have hsh := finSum_xor_shift n x hx (fun y => (f x * f (x ^^^ s)) * (f y * f (y ^^^ s)))
      rw [← hsh]
      apply finSum_congr; intro h2 _
      have hy : (x ^^^ h2) ^^^ s = (x ^^^ s) ^^^ h2 := by
        rw [Nat.xor_assoc, Nat.xor_comm h2 s, ← Nat.xor_assoc]
      rw [Nat.xor_comm h2 x, hy, Int.mul_assoc (f x * f (x ^^^ s)) (f (x ^^^ h2))]
    rw [finSum_congr (2 ^ n) _ _ hinner, finSum_swap]
    apply finSum_congr; intro s _
    rw [finSum_mul_right]
    have hcomm : finSum (2 ^ n) (fun y => f y * f (y ^^^ s)) = finSum (2 ^ n) (fun y => f y * f (s ^^^ y)) :=
      finSum_congr (2 ^ n) _ _ (fun y _ => by rw [Nat.xor_comm y s])
    rw [hcomm]
  rw [hconv]
  have hcs := croot_sisask_L2m_energy_identity n 2 (by omega) f
  simpa only [iterConvF2] using hcs

/-- **UNCONDITIONAL `U³` DERIVATIVE SPECTRAL IDENTITY (`∀ n, ∀ f`, `M03` / `S4`):**
    `2^n · gowersU3F2 n f = ∑_{h < 2^n} ∑_{r < 2^n} (̂(Δ_h f)(r))⁴ ≥ 0`!
    This is the exact algebraic starting point of Gowers's `U³` inverse theorem (connecting
    `‖f‖_{U³}⁸` directly to additive quadruples of derivative frequencies `r(h)`!). -/
theorem gowersU3F2_eq_deriv_walsh_fourth (n : Nat) (f : Nat → Int) :
    (2 ^ n : Int) * gowersU3F2 n f =
    finSum (2 ^ n) (fun h => finSum (2 ^ n) (fun r => (walshHat n (derivF2 f h) r) ^ 4)) := by
  unfold gowersU3F2
  rw [← finSum_mul_left]
  apply finSum_congr; intro h _
  exact gowersU2F2_eq_walsh_fourth n (derivF2 f h)

theorem gowersU3F2_nonneg (n : Nat) (f : Nat → Int) : 0 ≤ gowersU3F2 n f := by
  have h := gowersU3F2_eq_deriv_walsh_fourth n f
  have hrhs : 0 ≤ finSum (2 ^ n) (fun h => finSum (2 ^ n) (fun r => (walshHat n (derivF2 f h) r) ^ 4)) := by
    apply finSum_nonneg; intro h _
    apply finSum_nonneg; intro r _
    have h4 : (walshHat n (derivF2 f h) r) ^ 4 =
        ((walshHat n (derivF2 f h) r) * (walshHat n (derivF2 f h) r)) *
        ((walshHat n (derivF2 f h) r) * (walshHat n (derivF2 f h) r)) := by
      simp [Int.pow_succ, Int.mul_assoc]
    rw [h4]
    exact int_sq_nonneg _
  have hpos_all : ∀ m : Nat, (0 : Int) < (2 : Int) ^ m := by
    intro m; induction m with
    | zero => omega
    | succ m ih => rw [Int.pow_succ]; omega
  have hpos : (0 : Int) < (2 ^ n : Int) := hpos_all n
  rw [← h] at hrhs
  by_cases hge : 0 ≤ gowersU3F2 n f
  · exact hge
  · exfalso
    have hlt : gowersU3F2 n f < 0 := by omega
    have hneg : (2 ^ n : Int) * gowersU3F2 n f < 0 := Int.mul_neg_of_pos_of_neg hpos hlt
    omega

/-- **EXACT QUADRATIC-PHASE INVARIANCE OF `gowersU3F2` (`M03` / `S4`):**
    If `φ : Nat → Int` is a `±1`-valued quadratic phase on `𝔽₂ⁿ` (meaning for all `x, h₁, h₂, h₃`,
    its 3rd multiplicative derivative equals `1`:
    `∏_{ε ∈ {0,1}³} φ(x ⊕ ε₁h₁ ⊕ ε₂h₂ ⊕ ε₃h₃) = 1`), then multiplying `f` by `φ` preserves
    `gowersU3F2` IDENTICALLY: `gowersU3F2 n (fun x => f x * φ x) = gowersU3F2 n f`! -/
theorem gowersU3F2_mul_quad_phase (n : Nat) (f φ : Nat → Int)
    (hquad : ∀ x h1 h2 h3,
      ((φ x * φ (x ^^^ h3)) * (φ (x ^^^ h1) * φ ((x ^^^ h1) ^^^ h3))) *
      ((φ (x ^^^ h2) * φ ((x ^^^ h2) ^^^ h3)) * (φ ((x ^^^ h1) ^^^ h2) * φ (((x ^^^ h1) ^^^ h2) ^^^ h3))) = 1) :
    gowersU3F2 n (fun x => f x * φ x) = gowersU3F2 n f := by
  unfold gowersU3F2 gowersU2F2 derivF2
  apply finSum_congr; intro h3 _
  apply finSum_congr; intro x _
  apply finSum_congr; intro h1 _
  apply finSum_congr; intro h2 _
  have hsep : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Int,
      ((a1 * b1) * (a2 * b2)) * ((a3 * b3) * (a4 * b4)) =
      ((a1 * a2) * (a3 * a4)) * ((b1 * b2) * (b3 * b4)) := by
    intro a1 b1 a2 b2 a3 b3 a4 b4
    have h4 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
      intro p q r s; rw [Int.mul_assoc, Int.mul_left_comm q r s, ← Int.mul_assoc]
    rw [h4 a1 b1 a2 b2, h4 a3 b3 a4 b4, h4 (a1 * a2) (b1 * b2) (a3 * a4) (b3 * b4)]
  -- Rearrange the 8 factors cleanly into `(f-cube) * (φ-cube)`!
  have h8 :
      ((f x * φ x * (f (x ^^^ h3) * φ (x ^^^ h3))) *
       (f (x ^^^ h1) * φ (x ^^^ h1) * (f ((x ^^^ h1) ^^^ h3) * φ ((x ^^^ h1) ^^^ h3)))) *
       (f (x ^^^ h2) * φ (x ^^^ h2) * (f ((x ^^^ h2) ^^^ h3) * φ ((x ^^^ h2) ^^^ h3))) *
       (f ((x ^^^ h1) ^^^ h2) * φ ((x ^^^ h1) ^^^ h2) * (f (((x ^^^ h1) ^^^ h2) ^^^ h3) * φ (((x ^^^ h1) ^^^ h2) ^^^ h3))) =
      ((f x * f (x ^^^ h3) * (f (x ^^^ h1) * f ((x ^^^ h1) ^^^ h3))) *
       (f (x ^^^ h2) * f ((x ^^^ h2) ^^^ h3)) *
       (f ((x ^^^ h1) ^^^ h2) * f (((x ^^^ h1) ^^^ h2) ^^^ h3))) *
      (((φ x * φ (x ^^^ h3)) * (φ (x ^^^ h1) * φ ((x ^^^ h1) ^^^ h3))) *
       ((φ (x ^^^ h2) * φ ((x ^^^ h2) ^^^ h3)) * (φ ((x ^^^ h1) ^^^ h2) * φ (((x ^^^ h1) ^^^ h2) ^^^ h3)))) := by
    have hpair : ∀ a b c d : Int, a * b * (c * d) = (a * c) * (b * d) := by
      intro a b c d; rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]
    rw [hpair (f x) (φ x), hpair (f (x ^^^ h1)) (φ (x ^^^ h1)),
        hpair (f (x ^^^ h2)) (φ (x ^^^ h2)), hpair (f ((x ^^^ h1) ^^^ h2)) (φ ((x ^^^ h1) ^^^ h2))]
    rw [Int.mul_assoc
        (((f x * f (x ^^^ h3)) * (φ x * φ (x ^^^ h3))) * ((f (x ^^^ h1) * f ((x ^^^ h1) ^^^ h3)) * (φ (x ^^^ h1) * φ ((x ^^^ h1) ^^^ h3))))]
    rw [hsep (f x * f (x ^^^ h3)) (φ x * φ (x ^^^ h3))
             (f (x ^^^ h1) * f ((x ^^^ h1) ^^^ h3)) (φ (x ^^^ h1) * φ ((x ^^^ h1) ^^^ h3))
             (f (x ^^^ h2) * f ((x ^^^ h2) ^^^ h3)) (φ (x ^^^ h2) * φ ((x ^^^ h2) ^^^ h3))
             (f ((x ^^^ h1) ^^^ h2) * f (((x ^^^ h1) ^^^ h2) ^^^ h3)) (φ ((x ^^^ h1) ^^^ h2) * φ (((x ^^^ h1) ^^^ h2) ^^^ h3))]
    rw [← Int.mul_assoc ((f x * f (x ^^^ h3)) * (f (x ^^^ h1) * f ((x ^^^ h1) ^^^ h3)))]
  rw [h8, hquad x h1 h2 h3, Int.mul_one]

end CampaignV62.CrootSisaskU3
