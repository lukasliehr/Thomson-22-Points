import T22.LocalStrongPacked
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A14. Rounding and interpolation for a pair of labels. -/
namespace T22.Packed

open Finset

variable {ι : Type} [Fintype ι] {w : ι → ℤ} {b : ℕ → ι → ℤ}
    {m start count hint : ℕ}

/-- Downward rounding of 2^26 times an exact ratio, allowing equality
at the upper endpoint. -/
def Rounded (z : ℤ) (r : ℝ) : Prop :=
  (z : ℝ) ≤ 2^26 * r ∧ 2^26 * r ≤ (z : ℝ) + 1

def loss (w : ι → ℤ) : ℤ := ∑ k, min 0 (w k)

theorem round_bound {z : ℤ} {r : ℝ} (hr : Rounded z r) (a : ℤ) :
    (a : ℝ) * (z : ℝ) + (↑(min 0 a) : ℝ) ≤ 2^26 * ((a : ℝ) * r) :=
  (le_total 0 a).elim
    (fun h => by
      rw [min_eq_left h, Int.cast_zero]
      linarith [mul_le_mul_of_nonneg_left hr.1 (Int.cast_nonneg h : (0 : ℝ) ≤ a)])
    (fun h => by
      rw [min_eq_right h]
      linarith [mul_le_mul_of_nonpos_left hr.2 (Int.cast_nonpos.mpr h : (a : ℝ) ≤ 0)])

/-- The common positive denominator and the convex weights for one segment
of a chord grid. The source rows may include many other segments. -/
structure Interpolation (b : ℕ → ι → ℤ) (start count : ℕ) (y : ι → ℝ) where
  weight : Fin count → ℝ
  den : Fin count → ℝ
  num : Fin count → ι → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  pos : ∀ j, 0 < den j
  sum_pos : 0 < ∑ j, weight j * den j
  rounded : ∀ j k, Rounded (b (j.val + start) k) (num j k / den j)
  repr : ∀ k, (∑ j, weight j * num j k) = (∑ j, weight j * den j) * y k

variable {y : ι → ℝ}



theorem round_sum {j : ℕ} {r : ι → ℝ} (hr : ∀ k, Rounded (b j k) (r k)) :
    ((score b w j + loss w : ℤ) : ℝ) ≤ 2^26 * ∑ k, (w k : ℝ) * r k := by
  simp only [score, loss, Int.cast_add, Int.cast_sum, Int.cast_mul, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun k _ => round_bound (hr k) (w k)

theorem scale_ratio (w n d l : ℝ) (hd : 0 < d) :
    l * d * (2^26 * (w * (n / d))) = 2^26 * (w * (l * n)) := by
  field_simp

theorem interpolate (p : Interpolation b start count y) (w : ι → ℤ) :
    (∑ j, p.weight j * p.den j * (2^26 * ∑ k, (w k : ℝ) * (p.num j k / p.den j))) =
      (∑ j, p.weight j * p.den j) * (2^26 * ∑ k, (w k : ℝ) * y k) := by
  simp only [mul_sum, scale_ratio _ _ _ _ (p.pos _)]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by
    simp only [← mul_sum, p.repr k, mul_left_comm, mul_assoc, mul_comm]


theorem point_bound (p : Interpolation b start count y)
    (h : Budget m b w) (hr : rowOK m start count hint (combined m b w) = true) :
    ((lower (combined m b w) start hint + loss w : ℤ) : ℝ)
    ≤ 2^26 * ∑ k, (w k : ℝ) * y k := by
  apply le_of_mul_le_mul_left _ p.sum_pos
  rw [← interpolate p w, sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((Int.cast_le.mpr (add_le_add_left ((rowOK_sound h hr).2.2 j j.isLt) (loss w))).trans
      (round_sum (p.rounded j))) (mul_nonneg (p.nonneg j) (p.pos j).le)



end T22.Packed
