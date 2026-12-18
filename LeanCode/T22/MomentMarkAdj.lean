import T22.MomentMarkKernel
import T22.MomentHinge

/-! The mixed minors on a weak central edge are products of oriented
volumes. This identifies each packed signed row sum with the sign proved
from the two supporting planes. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six QuadCharge FaceDraw
open scoped RealInnerProductSpace

def minorMat (A : Quad) (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun k l => A (i.succAbove k) l)

theorem det_minorMat (A : Quad) (i : Fin 4) :
    (minorMat A i).det =
      vol (A (i.succAbove 0)) (A (i.succAbove 1)) (A (i.succAbove 2)) := by
  simp only [Matrix.det_fin_three,minorMat,Matrix.of_apply,vol]
  ring

theorem signed_minor (A : Quad) (i : Fin 4) :
    (-1:ℝ)^i.val * (minorMat A i).det = -Rim.minors (A 0) (A 1) (A 2) (A 3) i := by
  rw [det_minorMat]
  fin_cases i
  · change 1 * vol (A 1) (A 2) (A 3) = - -vol (A 3) (A 1) (A 2)
    rw [one_mul,neg_neg,←vol_cycle]
  · change (-1:ℝ)^1 * vol (A 0) (A 2) (A 3) = - -vol (A 3) (A 2) (A 0)
    rw [pow_one,neg_neg,neg_one_mul,←vol_cycle (A 0) (A 3),vol_swap (A 0) (A 3)]
  · change (-1:ℝ)^2 * vol (A 0) (A 1) (A 3) = - -vol (A 3) (A 0) (A 1)
    rw [neg_neg,vol_cycle (A 3)]
    ring
  · change (-1:ℝ)^3 * vol (A 0) (A 1) (A 2) = -vol (A 0) (A 1) (A 2)
    ring

theorem gram_factor (A : Quad) (i j : Fin 4) :
    (gram4 A).submatrix i.succAbove j.succAbove = minorMat A i * (minorMat A j).transpose :=
  Matrix.ext fun k l => by simp [gram4,minorMat,Matrix.mul_apply,PiLp.inner_apply,mul_comm]

variable {x : Vector6} {g : GMat} {A : Quad}

theorem cofactor_eq (h : Represents x g A) (i j : Fin 4) :
    Value x (cofactor g i j) (Rim.adj (A 0) (A 1) (A 2) (A 3) i j) := by
  apply ((Value.one.neg.power (i.val+j.val)).times (minor_value h i.succAbove j.succAbove)).congr
  rw [gram_factor,Matrix.det_mul,Matrix.det_transpose,pow_add,
    mul_mul_mul_comm,signed_minor,signed_minor,neg_mul_neg]
  rfl

theorem signedRow_eq (h : Represents x g A) (i : Fin 4) :
    Value x (signedRow g i) (Rim.signed (A 0) (A 1) (A 2) (A 3) i) := by
  have e := Value.sumF (cofactor_eq h i)
  unfold signedRow Rim.signed
  split
  · exact e.neg.congr (neg_one_mul _).symm
  · exact e.congr (one_mul _).symm

end T22.Moment.MarkCharge
