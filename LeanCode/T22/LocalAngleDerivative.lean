import T22.LocalAngleIdentities
import T22.LocalAngleMinor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The checked series give ordinary real partial derivatives; every
rule is used also at both closed endpoints. -/
namespace T22.Strong.Model
open Finset CAP.Wsos
noncomputable section

def Tensor.real (t : Tensor) (x y z : ℝ) := t.val 3 (unit x) (unit y) (unit z) / 2^54
def Tensor.part (t : Tensor) (a : ℕ) (x y z : ℝ) :=
  (25/4 * t.val a (unit x) (unit y) (unit z)) / 2^54

theorem dt_has (x : ℝ) : ∀ n : ℕ, HasDerivAt (fun t => tV t n) (dt x n) x
  | 0 => hasDerivAt_const _ _
  | 1 => hasDerivAt_id' _
  | n+2 =>
    have f := ((hasDerivAt_id' x).const_mul 2).mul (dt_has x (n+1))
    (f.sub (dt_has x n)).congr_deriv (by rw [dt]; simp)

theorem unit_deriv (x : ℝ) : HasDerivAt unit (25/4) x :=
  (((hasDerivAt_id' x).sub_const 0.635).div_const 0.16).congr_deriv (by norm_num)

variable (t : Tensor) (u v w : ℝ)

theorem val_x : HasDerivAt (fun a => t.val 3 a v w) (t.val 0 u v w) u :=
  HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun j _ =>
      (HasDerivAt.fun_sum fun i _ =>
        (dt_has u i).const_mul (t.coeff i j k:ℝ)).mul_const (tV v j)).mul_const (tV w k)

theorem val_y : HasDerivAt (fun a => t.val 3 u a w) (t.val 1 u v w) v :=
  HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun j _ =>
      (dt_has v j).const_mul (∑ i ∈ range (t.degree+1-k-j),
        (t.coeff i j k:ℝ) * tV u i)).mul_const (tV w k)

theorem val_z : HasDerivAt (fun a => t.val 3 u v a) (t.val 2 u v w) w :=
  HasDerivAt.fun_sum fun k _ =>
    (dt_has w k).const_mul (∑ j ∈ range (t.degree+1-k),
      (∑ i ∈ range (t.degree+1-k-j), (t.coeff i j k:ℝ) * tV u i) * tV v j)

variable (x y z : ℝ)

theorem deriv_x : HasDerivAt (fun a => t.real a y z) (t.part 0 x y z) x :=
  (((val_x t _ (unit y) (unit z)).comp x (unit_deriv x)).div_const (2^54)).congr_deriv
    (by unfold Tensor.part; rw [mul_comm])

theorem deriv_y : HasDerivAt (fun a => t.real x a z) (t.part 1 x y z) y :=
  (((val_y t (unit x) _ (unit z)).comp y (unit_deriv y)).div_const (2^54)).congr_deriv
    (by unfold Tensor.part; rw [mul_comm])

theorem deriv_z : HasDerivAt (fun a => t.real x y a) (t.part 2 x y z) z :=
  (((val_z t (unit x) (unit y) _).comp z (unit_deriv z)).div_const (2^54)).congr_deriv
    (by unfold Tensor.part; rw [mul_comm])

def I := Set.Icc (0.475:ℝ) 0.795

theorem val_bound (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    |t.val 3 (unit x) (unit y) (unit z)| ≤ t.cost := by
  have helper (a b : ℝ) (h : |b| ≤ 1) : |a*b| ≤ |a| :=
    (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _))
  simp only [Tensor.val,Tensor.cost,basis,show (3 == 0) = false from rfl,
    show (3 == 1) = false from rfl,show (3 == 2) = false from rfl,Bool.false_eq_true,
    if_false,sumN_eq,Nat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ =>
    (helper _ _ (abs_tV_le (unit_le hz) k)).trans ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun j _ => (helper _ _ (abs_tV_le (unit_le hy) j)).trans
        ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)))))
  simpa using helper (t.coeff i j k:ℝ) _ (abs_tV_le (unit_le hx) i)

end
end T22.Strong.Model
