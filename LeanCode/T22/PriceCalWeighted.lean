import T22.PriceAdjusted
import T22.PriceWeighted
import T22.PriceTable

/-! Degree-19 shared chord tables for the stationary extension.
The extra polynomial is multiplied by three. Its ratio is rounded
down at precision 40 and the remaining ratios at precision 26. -/
noncomputable section
namespace T22.Price.Cal
open T22.Rank Finset CAP

abbrev J := Fin 20
abbrev Row := Fin 640
abbrev Segment := Fin 32
def row (s : Segment) (j : J) : Row := ⟨20*s.val+j.val,by omega⟩

def val (c : ℕ) (j : Row) : ℤ := (slot 64 c j : ℤ) - 2^28
def extraVal (c : ℕ) (j : Row) : ℤ := (slot 64 c j : ℤ) - 2^35

def fits (c : ℕ) : Bool :=
  Nat.blt c (1 <<< (64*640)) &&
  Nat.beq (c &&& ((2^64-2^29) * ones 64 640)) 0

def fitsExtra (c : ℕ) : Bool :=
  Nat.blt c (1 <<< (64*640)) &&
  Nat.beq (c &&& ((2^64-2^36) * ones 64 640)) 0

structure Table (v : Rank.Scalar.Kind) (r : ℝ) (p : J → Fin 7 → ℤ) (q e : J → ℤ) where
  w : J → ℝ
  d : J → ℝ
  c : J → Fin 7 → ℝ
  b : J → ℝ
  a : J → ℝ
  w_nonneg : ∀ j, 0 ≤ w j
  d_pos : ∀ j, 0 < d j
  den : ∑ j, w j * d j = r
  base : ∑ j, w j * b j = 1
  num : ∀ i, ∑ j, w j * c j i = -2*r*leg (i.val+1) (1-r^2/2)
  extra : ∑ j, w j * a j = r * Rank.Direct.amount v (1-r^2/2)
  base_lo : ∀ j, q j*d j ≤ 2^26*b j
  lo : ∀ j i, p j i*d j ≤ 2^26*c j i
  hi : ∀ j i, 2^26*c j i ≤ (p j i+1:ℝ)*d j
  extra_lo : ∀ j, e j*d j ≤ 2^40*a j

end T22.Price.Cal
