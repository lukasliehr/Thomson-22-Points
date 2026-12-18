import T22.LocalDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A tight frame identity for all values of the orbit parameter. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset

private theorem sum_labels (f : Fin 22 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 := by
  simp [Fin.sum_univ_succ, ← add_assoc]

private theorem dot_xyz (x y : V) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem norm_xyz (z : V) :
    ‖z‖^2 = z 0^2 + z 1^2 + z 2^2 := by
  rw [← real_inner_self_eq_norm_sq, dot_xyz, sq, sq, sq]

private theorem invsqrt_unit (x : ℝ) (hx : 0 < x) : x * (Real.sqrt x)⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne']

set_option maxHeartbeats 1200000 in
theorem frame_eval (s : ℝ) (z : V) :
    (∑ i, ⟪P s i, z⟫^2) = 22/3 * ‖z‖^2 :=
  let u := (Real.sqrt (2 + s^2))⁻¹
  let v := (Real.sqrt 3)⁻¹
  let w := s * u
  let hu : (2 + s^2) * u^2 = 1 := invsqrt_unit _ (by positivity)
  let hv : 3 * v^2 = 1 := invsqrt_unit _ (by norm_num)
  let expanded : ℝ :=
    (1 * z 0 + 0 * z 1 + 0 * z 2)^2 +
    ((-u) * z 0 + w * z 1 + u * z 2)^2 +
    (u * z 0 + (-u) * z 1 + w * z 2)^2 +
    ((-1) * z 0 + 0 * z 1 + 0 * z 2)^2 +
    ((-u) * z 0 + (-w) * z 1 + (-u) * z 2)^2 +
    (v * z 0 + (-v) * z 1 + (-v) * z 2)^2 +
    (0 * z 0 + 1 * z 1 + 0 * z 2)^2 +
    (0 * z 0 + 0 * z 1 + (-1) * z 2)^2 +
    ((-v) * z 0 + v * z 1 + (-v) * z 2)^2 +
    (w * z 0 + u * z 1 + (-u) * z 2)^2 +
    (w * z 0 + (-u) * z 1 + u * z 2)^2 +
    (0 * z 0 + (-1) * z 1 + 0 * z 2)^2 +
    (u * z 0 + (-w) * z 1 + u * z 2)^2 +
    (v * z 0 + v * z 1 + v * z 2)^2 +
    ((-u) * z 0 + u * z 1 + w * z 2)^2 +
    (u * z 0 + w * z 1 + (-u) * z 2)^2 +
    ((-u) * z 0 + (-u) * z 1 + (-w) * z 2)^2 +
    (0 * z 0 + 0 * z 1 + 1 * z 2)^2 +
    ((-w) * z 0 + (-u) * z 1 + (-u) * z 2)^2 +
    (u * z 0 + u * z 1 + (-w) * z 2)^2 +
    ((-v) * z 0 + (-v) * z 1 + v * z 2)^2 +
    ((-w) * z 0 + u * z 1 + u * z 2)^2
  calc
    _ = expanded := by
      simp only [dot_xyz, sum_labels]
      rfl
    _ = (2 + 4*v^2 + 4*((2+s^2)*u^2)) * (z 0^2 + z 1^2 + z 2^2) := by
      dsimp only [expanded, w]
      ring
    _ = _ := by
      rw [hu, norm_xyz]
      linear_combination (4/3 * (z 0^2 + z 1^2 + z 2^2)) * hv

theorem frame (s : ℝ) : Frame (P s) := fun z => (frame_eval s z).ge

end T22.Local
