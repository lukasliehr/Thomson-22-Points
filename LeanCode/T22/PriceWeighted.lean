import T22.RankZone
import Mathlib.Tactic.Linarith

/-! Section 6.2. Integer row lower bounds with signed multipliers. -/
noncomputable section
namespace T22.Price
open Rank
open Finset

/-- One rounding unit must be charged when the multiplier is negative. -/
theorem rounded_mul (p z : ℤ) {d c : ℝ} (hl : p*d ≤ c) (hh : c ≤ (p+1:ℝ)*d) :
    ((z*p+min 0 z : ℤ):ℝ) * d ≤ z * c :=
  (le_total 0 z).elim
    (fun h => by simpa only [min_eq_left h, add_zero, Int.cast_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hl (show 0 ≤ (z:ℝ) by exact_mod_cast h))
    (fun h =>
      let he : ((z*p+min 0 z : ℤ):ℝ) * d = z*((p+1:ℝ)*d) := by
        rw [min_eq_right h, Int.cast_add, Int.cast_mul]
        ring
      he.trans_le (mul_le_mul_of_nonpos_left hh (by exact_mod_cast h)))

variable {α β : Type} [Fintype α] [Fintype β]

/-- Row data at a chord r. For the active segment the weights are the
nonnegative Bernstein basis values. All other rows have weight zero. -/
structure Table (n : α → ℕ) (r : ℝ) (p : β → α → ℤ) (q : β → ℤ) where
  w : β → ℝ
  d : β → ℝ
  c : β → α → ℝ
  b : β → ℝ
  w_nonneg : ∀ j, 0 ≤ w j
  d_pos : ∀ j, 0 < d j
  den : ∑ j, w j * d j = r
  base : ∑ j, w j * b j = 1
  num : ∀ i, ∑ j, w j * c j i = -2*r*leg (n i) (1-r^2/2)
  base_lo : ∀ j, q j*d j ≤ 2^26*b j
  lo : ∀ j i, p j i*d j ≤ 2^26*c j i
  hi : ∀ j i, 2^26*c j i ≤ (p j i+1:ℝ)*d j

def score (z : α → ℤ) (p : α → ℤ) (q : ℤ) : ℤ :=
  2^30 * q + ∑ i, (z i * p i + min 0 (z i))

variable {n : α → ℕ} {r : ℝ} {p : β → α → ℤ} {q : β → ℤ}

theorem row_le (T : Table n r p q) (z : α → ℤ) (j : β) :
    (score z (p j) (q j):ℝ) * T.d j ≤
    2^30 * (2^26 * T.b j) + ∑ i, (z i:ℝ) * (2^26 * T.c j i) :=
  let he := add_le_add
    (mul_le_mul_of_nonneg_left (T.base_lo j) (show (0:ℝ) ≤ 2^30 by positivity))
    (sum_le_sum (s := univ) (fun i _ => rounded_mul (p j i) (z i) (T.lo j i) (T.hi j i)))
  by simpa only [score, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_sum, add_mul, sum_mul, mul_assoc] using he

theorem weighted_sum (T : Table n r p q) (z : α → ℤ) :
    ∑ j, T.w j * (2^30 * (2^26 * T.b j) + ∑ i, (z i:ℝ) * (2^26 * T.c j i)) =
    (2:ℝ)^56 - r * (2^26 * ∑ i, 2 * ((z i:ℝ) * leg (n i) (1-r^2/2))) :=
  calc
    _ = 2^30 * (2^26 * ∑ j, T.w j * T.b j) +
        ∑ i, (z i:ℝ) * (2^26 * ∑ j, T.w j * T.c j i) := by
          simp only [mul_add, mul_sum, sum_add_distrib, mul_left_comm]
          exact congrArg (_ + ·) sum_comm
    _ = _ := by
      simp only [T.base, T.num, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ => by ring)

theorem price_le (T : Table n r p q) (hr : 0 < r) (z : α → ℤ) {m : ℤ}
    (hm : ∀ j, m ≤ score z (p j) (q j)) :
    (m:ℝ) + 2^26 * (∑ i, 2 * ((z i:ℝ) * leg (n i) (1-r^2/2))) ≤ 2^56 * r⁻¹ :=
  let h : r * (m:ℝ) ≤ 2^56 - r * (2^26 * (∑ i, 2 * ((z i:ℝ) * leg (n i) (1-r^2/2)))) :=
    calc
      _ = (∑ j, T.w j * T.d j) * (m:ℝ) := congrArg (· * (m:ℝ)) T.den.symm
      _ = ∑ j, T.w j * ((m:ℝ) * T.d j) := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ score z (p j) (q j) by
            exact_mod_cast hm j) (T.d_pos j).le).trans (row_le T z j))
          (T.w_nonneg j)).trans_eq (weighted_sum T z)
  by rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm, mul_add]; exact le_sub_iff_add_le.mp h

