/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 1 (`CampaignV62.RatLog`):
Exact zero-Mathlib rational arithmetic (`QRat`) and zero-float rational
`atanh` Taylor-series upper AND lower bounds (`log2Hi`, `log2Lo`) with
proved finite geometric-tail domination (`geom_tail_nat_bound`) and
common-denominator lifting to `Int`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace CampaignV62

/-- Exact rational numbers `num / den` with positive denominator `den > 0`. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq

namespace QRat

/-- Structural-recursion Euclidean GCD (`zero Acc.rec` in Lean 4 pure kernel!). -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | k + 1, a, b => gcdFuel k b (a % b)

def lcmFuel (a b : Nat) : Nat :=
  let g := gcdFuel 512 a b
  if g == 0 then 0 else (a / g) * b

def mkRed (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  let g := gcdFuel 512 n.natAbs d
  if hg : 0 < g ∧ g ∣ d ∧ (g : Int) ∣ n then
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd hg.2.1) hg.1⟩
  else
    ⟨n, d, hd⟩

def ofInt (n : Int) : QRat := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩
def frac (n : Int) (d : Nat) (hd : 0 < d := by decide) : QRat := ⟨n, d, hd⟩
def mkQ (n : Int) (d : Nat) : QRat := if h : 0 < d then ⟨n, d, h⟩ else ofNat 0

def neg (x : QRat) : QRat := ⟨-x.num, x.den, x.den_pos⟩

def add (x y : QRat) : QRat :=
  mkRed (x.num * y.den + y.num * x.den) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)

def sub (x y : QRat) : QRat := add x (neg y)

def mul (x y : QRat) : QRat :=
  mkRed (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)

def inv (x : QRat) : QRat :=
  if h : 0 < x.num then
    ⟨(x.den : Int), x.num.natAbs, by omega⟩
  else if h2 : x.num < 0 then
    ⟨-(x.den : Int), x.num.natAbs, by omega⟩
  else
    ofNat 0

def div (x y : QRat) : QRat := mul x (inv y)

def pow (x : QRat) : Nat → QRat
  | 0 => ofNat 1
  | n + 1 => mul x (pow x n)

def eqv (x y : QRat) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)
def le (x y : QRat) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def lt (x y : QRat) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)

instance : DecidableRel eqv := fun x y => inferInstanceAs (Decidable (x.num * (y.den : Int) = y.num * (x.den : Int)))
instance : DecidableRel le := fun x y => inferInstanceAs (Decidable (x.num * (y.den : Int) ≤ y.num * (x.den : Int)))
instance : DecidableRel lt := fun x y => inferInstanceAs (Decidable (x.num * (y.den : Int) < y.num * (x.den : Int)))

infix:50 " ≈ᵣ " => QRat.eqv
infix:50 " ≤ᵣ " => QRat.le
infix:50 " <ᵣ " => QRat.lt
infixl:65 " +ᵣ " => QRat.add
infixl:65 " -ᵣ " => QRat.sub
infixl:70 " *ᵣ " => QRat.mul
infixl:70 " /ᵣ " => QRat.div

theorem mkRed_eqv (n : Int) (d : Nat) (hd : 0 < d) :
    mkRed n d hd ≈ᵣ ⟨n, d, hd⟩ := by
  unfold mkRed eqv
  dsimp only
  split
  · rename_i hg
    dsimp only
    let g := gcdFuel 512 n.natAbs d
    have hgn : (g : Int) ∣ n := hg.2.2
    have hgd : g ∣ d := hg.2.1
    have h1 : (n / (g : Int)) * (g : Int) = n := Int.ediv_mul_cancel hgn
    have h2nat : (d / g) * g = d := Nat.div_mul_cancel hgd
    have h2 : ((d / g : Nat) : Int) * (g : Int) = (d : Int) := by
      rw [← Int.natCast_mul, h2nat]
    have hpos : (g : Int) ≠ 0 := by have := hg.1; omega
    have hmul : (n / (g : Int) * (d : Int)) * (g : Int) =
                (n * ((d / g : Nat) : Int)) * (g : Int) := by
      calc (n / (g : Int) * (d : Int)) * (g : Int)
          = (n / (g : Int) * (g : Int)) * (d : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (d : Int) (g : Int), ← Int.mul_assoc]
        _ = n * (d : Int) := by rw [h1]
        _ = n * (((d / g : Nat) : Int) * (g : Int)) := by rw [h2]
        _ = (n * ((d / g : Nat) : Int)) * (g : Int) := by rw [Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_right hpos hmul
  · rfl

theorem eqv_refl (x : QRat) : x ≈ᵣ x := rfl
theorem le_refl (x : QRat) : x ≤ᵣ x := Int.le_refl _

theorem lt_trans {x y z : QRat} (hxy : x <ᵣ y) (hyz : y <ᵣ z) : x <ᵣ z := by
  unfold lt at *
  have hx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hz : (0 : Int) < z.den := by have := z.den_pos; omega
  have h1 : x.num * (y.den : Int) * (z.den : Int) < y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_lt_mul_of_pos_right hxy hz
  have h2 : y.num * (z.den : Int) * (x.den : Int) < z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right hyz hx
  have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
  have h3 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    have ha : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
    have hb : z.num * (x.den : Int) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
    rw [ha, hb]
    exact Int.lt_trans h1 (hmid ▸ h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hy)

/-- Partial sum `∑_{j=0}^{K-1} t^(2j+1) / (2j+1)` in exact `QRat`. -/
def atanhSum (t : QRat) (K : Nat) : QRat :=
  go K (ofNat 0) t 0
where
  go : Nat → QRat → QRat → Nat → QRat
  | 0, acc, _, _ => acc
  | n + 1, acc, pw, j =>
      let term := pw /ᵣ ofNat (2 * j + 1)
      go n (acc +ᵣ term) (pw *ᵣ t *ᵣ t) (j + 1)

def posLnLo (K : Nat) (v : QRat) : QRat :=
  let t := (v -ᵣ ofNat 1) /ᵣ (v +ᵣ ofNat 1)
  ofNat 2 *ᵣ atanhSum t K

def posLnHi (K : Nat) (v : QRat) : QRat :=
  let t := (v -ᵣ ofNat 1) /ᵣ (v +ᵣ ofNat 1)
  let t2 := t *ᵣ t
  let pw := pow t (2 * K + 1)
  let rem := (ofNat 2 *ᵣ pw) /ᵣ (ofNat (2 * K + 1) *ᵣ (ofNat 1 -ᵣ t2))
  posLnLo K v +ᵣ rem

/-- Exact integer-scaled geometric series telescoping bound (`∀ a < b, ∀ m`):
    `(b² - a²) * ∑_{j=0}^{m-1} a^(2j) b^(2(m-1-j)) ≤ b^(2m)`. -/
theorem geom_tail_nat_bound (a b m : Nat) (hab : a < b) :
    (b * b - a * a) * (List.range m).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - 1 - j))) 0
      ≤ b ^ (2 * m) := by
  suffices htel :
      (b * b - a * a) * (List.range m).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - 1 - j))) 0
        + a ^ (2 * m) = b ^ (2 * m) by
    omega
  have hba : a * a ≤ b * b := Nat.mul_le_mul (Nat.le_of_lt hab) (Nat.le_of_lt hab)
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (List.range (m + 1)).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - j))) 0 =
        (List.range m).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - 1 - j))) 0 * (b * b)
        + a ^ (2 * m) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      have hscale : ∀ (k : Nat) (init : Nat), k ≤ m →
          (List.range k).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - j))) (init * (b * b)) =
          (List.range k).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - 1 - j))) init * (b * b) := by
        intro k
        induction k with
        | zero => intro init _; simp
        | succ k ihk =>
          intro init hk
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ihk init (by omega)]
          have hexp : 2 * (m - k) = 2 * (m - 1 - k) + 2 := by omega
          rw [hexp, Nat.pow_add, Nat.pow_two, ← Nat.mul_assoc (a ^ (2 * k)), ← Nat.add_mul]
      have h0 := hscale m 0 (Nat.le_refl m)
      simp only [Nat.zero_mul] at h0
      rw [h0]
    simp only [Nat.add_sub_cancel]
    rw [hsplit, Nat.mul_add]
    have hmul_assoc : (b * b - a * a) * ((List.range m).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - 1 - j))) 0 * (b * b)) =
        ((b * b - a * a) * (List.range m).foldl (fun acc j => acc + a ^ (2 * j) * b ^ (2 * (m - 1 - j))) 0) * (b * b) := by
      rw [Nat.mul_assoc]
    rw [hmul_assoc]
    have h1 : (b * b - a * a) * a ^ (2 * m) + a ^ (2 * (m + 1)) = b * b * a ^ (2 * m) := by
      have ha2 : a ^ (2 * (m + 1)) = a * a * a ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add, Nat.pow_two, Nat.mul_comm]
      rw [ha2, ← Nat.add_mul, Nat.sub_add_cancel hba]
    have hb2 : b ^ (2 * (m + 1)) = b ^ (2 * m) * (b * b) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add, Nat.pow_two]
    rw [Nat.add_assoc, h1, Nat.mul_comm (b * b) (a ^ (2 * m)), ← Nat.add_mul, ih, hb2]

def reducePow2 (r : QRat) : Int × QRat :=
  go 64 0 r
where
  go : Nat → Int → QRat → Int × QRat
  | 0, m, u => (m, u)
  | fuel + 1, m, u =>
      if QRat.le (frac 4 3) u then
        go fuel (m + 1) (u /ᵣ ofNat 2)
      else if QRat.lt u (frac 2 3) then
        go fuel (m - 1) (u *ᵣ ofNat 2)
      else
        (m, u)

/-- Exact zero-float rational upper bound on `log₂(r)` for positive rational `r`. -/
def log2Hi (K : Nat) (r : QRat) : QRat :=
  let (m, u) := reducePow2 r
  let ln2Lo := posLnLo K (frac 3 2) +ᵣ posLnLo K (frac 4 3)
  let ln2Hi := posLnHi K (frac 3 2) +ᵣ posLnHi K (frac 4 3)
  if QRat.le (ofNat 1) u then
    ofInt m +ᵣ (posLnHi K u /ᵣ ln2Lo)
  else
    ofInt m -ᵣ (posLnLo K (inv u) /ᵣ ln2Hi)

/-- Exact zero-float rational lower bound on `log₂(r)` for positive rational `r`. -/
def log2Lo (K : Nat) (r : QRat) : QRat :=
  let (m, u) := reducePow2 r
  let ln2Lo := posLnLo K (frac 3 2) +ᵣ posLnLo K (frac 4 3)
  let ln2Hi := posLnHi K (frac 3 2) +ᵣ posLnHi K (frac 4 3)
  if QRat.le (ofNat 1) u then
    ofInt m +ᵣ (posLnLo K u /ᵣ ln2Hi)
  else
    ofInt m -ᵣ (posLnHi K (inv u) /ᵣ ln2Lo)

end QRat
end CampaignV62
