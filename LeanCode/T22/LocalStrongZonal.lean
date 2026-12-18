import T22.LocalStrongArith
import T22.RankCounts

/-! C14, angular leaf dual. The 61 rows are grouped in degrees 1 to 7.
The sign of each cross term is accounted for in the unordered-pair sum. -/
namespace T22.Strong
open Finset Real Rank
open scoped RealInnerProductSpace
noncomputable section

def order (k : Fin 61) : ℕ :=
  if k.val < 19 then 1 else if k.val < 33 then 2 else if k.val < 42 then 3 else
  if k.val < 49 then 4 else if k.val < 54 then 5 else if k.val < 58 then 6 else 7

theorem order_le : ∀ k, order k ≤ 8 := by decide +kernel

namespace Leaf
variable (L : Leaf) (Y : Config)

def zonal (i j : Label) (t : ℝ) : ℝ :=
  ∑ k, L.factor k i * L.factor k j * leg (order k) t

def Z (i j : Label) := L.zonal i j ⟪Y i, Y j⟫

theorem symm (i j : Label) : L.Z Y i j = L.Z Y j i := by
  simp only [Z, zonal, real_inner_comm (Y i) (Y j), mul_comm (L.factor _ i) (L.factor _ j)]

theorem trace_bound (hy : admissible Y) :
    0 ≤ (∑ k, ∑ i, L.factor k i ^ 2) + 2 * pairs (L.Z Y) :=
  have hn : 0 ≤ ∑ i, ∑ j, L.Z Y i j := by
    unfold Z zonal
    rw [rotate_sum]
    exact sum_nonneg fun k _ => zonal_nonneg hy (order_le k) (L.factor k)
  have hd : ∑ i, L.Z Y i i = ∑ k, ∑ i, L.factor k i ^ 2 := by
    simp [Z,zonal,hy.2,leg_one,sq]
    exact sum_comm
  by simpa only [split_sum _ (L.symm Y), hd] using hn

def residual (i j : Label) : ℝ :=
  2^56 * ‖Y i - Y j‖⁻¹ - 2^27 * L.Z Y i j - L.credit i j

theorem residual_sum :
    pairs (L.residual Y) = 2^56 * energy Y - 2^27 * pairs (L.Z Y) - pairs L.credit :=
  have e (i j : Label) :
      (if i < j then L.residual Y i j else 0) =
      2^56 * (if i < j then ‖Y i-Y j‖⁻¹ else 0) -
      2^27 * (if i < j then L.Z Y i j else 0) - (if i < j then L.credit i j else 0) :=
    by split_ifs <;> simp [residual]
  by simp only [pairs, energy, e, sum_sub_distrib, ← mul_sum]

theorem exclusion (hy : admissible Y) (h : valid L = true)
    (hr : 0 ≤ 2 * pairs (L.residual Y) + 4 * (π * 2^26) * ∑ i, L.mulAngle i) :
    185.28753615 < energy Y := by
  linarith only [L.budget h, L.trace_bound Y hy, L.residual_sum Y, hr]

end Leaf
end
end T22.Strong
