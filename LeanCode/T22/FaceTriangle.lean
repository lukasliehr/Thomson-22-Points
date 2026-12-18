import T22.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Empty spherical triangles. A positive ray hits a nonnegative combination.
The same argument covers points on the sides. -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace T22.Drawing

structure Ray (A : Fin 3 → V) (x : V) where
  weight : Fin 3 → ℝ
  nonneg (i) : 0 ≤ weight i
  total : ∑ i, weight i = 1
  radius : ℝ
  pos : 0 < radius
  repr : radius • x = ∑ i, weight i • A i

structure Corners (A : Fin 3 → V) (l : ℝ) : Prop where
  unit : ∀ i, ‖A i‖ = 1
  side (i j) : i ≠ j → l ≤ ⟪A i,A j⟫

namespace Ray
variable {A : Fin 3 → V} {x y : V} {l : ℝ}

theorem radius_le (w : Ray A x) (hx : ‖x‖ = 1)
    (hc : ∀ i, ⟪A i,x⟫ ≤ 0.795) : w.radius ≤ 0.795 :=
  calc
    _ = ⟪w.radius • x,x⟫ := by simp [real_inner_smul_left,hx]
    _ = ∑ i, w.weight i * ⟪A i,x⟫ := by rw [w.repr, sum_inner]; simp only [real_inner_smul_left]
    _ ≤ ∑ i, w.weight i * 0.795 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (w.nonneg i)
    _ = _ := by rw [← sum_mul,w.total,one_mul]

theorem corner (w : Ray A x) (ha : Corners A l) (i : Fin 3) :
    l + (1-l)*w.weight i ≤ ⟪A i,w.radius • x⟫ :=
  have he (j) : l + (if i=j then 1-l else 0) ≤ ⟪A i,A j⟫ :=
    if h : i = j then by simp [h,ha.unit]
    else by simpa [h] using ha.side i j h
  calc
    _ = ∑ j, w.weight j * (l + (if i=j then 1-l else 0)) := by
      simp [mul_add,mul_ite,sum_add_distrib,← sum_mul,w.total,mul_comm (1-l)]
    _ ≤ ∑ j, w.weight j * ⟪A i,A j⟫ :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (w.nonneg j)
    _ = _ := by rw [w.repr,inner_sum]; simp only [real_inner_smul_right]

theorem weight_le (w : Ray A x) (ha : Corners A l) (hx : ‖x‖ = 1)
    (hc : ∀ i, ⟪A i,x⟫ ≤ 0.795) (i : Fin 3) :
    l + (1-l)*w.weight i ≤ 0.795^2 :=
  (w.corner ha i).trans
    ((real_inner_smul_right _ _ _).trans_le
       ((mul_le_mul_of_nonneg_left (hc i) w.pos.le).trans
        ((mul_le_mul_of_nonneg_right (w.radius_le hx hc) (by norm_num : (0:ℝ) ≤ 0.795)).trans_eq
          (sq _).symm)))

theorem empty_contact (w : Ray A x) (ha : Corners A 0.475) (hx : ‖x‖ = 1)
    (hc : ∀ i, ⟪A i,x⟫ ≤ 0.795) : False :=
  have h := w.weight_le ha hx hc
  have e : w.weight 0 + w.weight 1 + w.weight 2 = 1 :=
    (Fin.sum_univ_three _).symm.trans w.total
  by linarith only [h 0,h 1,h 2,e]

/-- At most one additional separated particle lies in a mesh 3-cycle.
Expanding (0.45−αᵢ)(0.45−βᵢ) bypasses the simplex vertex argument. -/
theorem unique_inside (w : Ray A x) (v : Ray A y) (ha : Corners A 0.334978)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : ∀ i, ⟪A i,x⟫ ≤ 0.795)
    (hd : ∀ i, ⟪A i,y⟫ ≤ 0.795) (hxy : ⟪x,y⟫ ≤ 0.795) : False :=
  have lb (i) : 0.45*w.weight i + 0.45*v.weight i - 0.45^2 ≤ w.weight i*v.weight i :=
    have h₁ : w.weight i ≤ 0.45 := by linarith only [w.weight_le ha hx hc i]
    have h₂ : v.weight i ≤ 0.45 := by linarith only [v.weight_le ha hy hd i]
    by linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hs : 0.45*1 + 0.45*1 - (3:ℝ)*0.45^2 ≤ ∑ i, w.weight i*v.weight i :=
    by simpa only [sum_sub_distrib,sum_add_distrib,← mul_sum,w.total,v.total,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin,Nat.cast_ofNat] using sum_le_sum (s:=univ) (fun i _ => lb i)
  have low : 0.334978 + (1-0.334978)*(∑ i, w.weight i*v.weight i) ≤
      ⟪w.radius • x,v.radius • y⟫ :=
    calc
      _ = ∑ i, w.weight i * (0.334978 + (1-0.334978)*v.weight i) := by
        simp [mul_add,sum_add_distrib,← sum_mul,w.total,mul_left_comm _ (1-0.334978:ℝ),← mul_sum]
      _ ≤ ∑ i, w.weight i * ⟪A i,v.radius • y⟫ :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (v.corner ha i) (w.nonneg i)
      _ = _ := by rw [w.repr,sum_inner]; simp only [real_inner_smul_left]
  have up : ⟪w.radius • x,v.radius • y⟫ ≤ 0.795 * (0.795 * 0.795) :=
    (real_inner_smul_left _ _ _).trans_le
      ((mul_le_mul_of_nonneg_left ((real_inner_smul_right _ _ _).trans_le
        (mul_le_mul_of_nonneg_left hxy v.pos.le)) w.pos.le).trans
        (mul_le_mul (w.radius_le hx hc)
          (mul_le_mul_of_nonneg_right (v.radius_le hy hd) (by norm_num))
          (mul_nonneg v.pos.le (by norm_num)) (by norm_num)))
  by linarith only [hs,low,up]

end Ray
end T22.Drawing
