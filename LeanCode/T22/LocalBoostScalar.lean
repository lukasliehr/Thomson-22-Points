import T22.LocalBoostForm
import Mathlib.Tactic.GCongr

/-! The scalar lower support of the reciprocal chord length (first and second pass).
All divisions here are by strictly positive quantities. -/
noncomputable section
namespace T22.Boost
open scoped RealInnerProductSpace
open Finset

private theorem chord_divided {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : v^2 = u^2 - 2*t) :
    v⁻¹ - u⁻¹ = t / u^3 + c u v * t^2 :=
  let e : t = (u^2-v^2)/2 := by linarith
  calc
    _ = ((u^2-v^2)/2)/u^3 + 2*(2*u+v)/(u^3*v*(u+v)^2) * ((u^2-v^2)/2)^2 := by
      (field_simp; ring)
    _ = _ := by rw [e, c]

private theorem c_factor {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    c u v = 2 * (2*u/v + 1) / (u^3 * (u+v)^2) :=
  show 2*(2*u+v)/(u^3*v*(u+v)^2) = _ from by field_simp

private theorem c_decreases {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hvw : v ≤ w) :
    c u w ≤ c u v :=
  let hw := hv.trans_le hvw
  calc
    _ = 2 * (2*u/w + 1) / (u^3 * (u+w)^2) := c_factor hu hw
    _ ≤ 2 * (2*u/v + 1) / (u^3 * (u+v)^2) := by gcongr
    _ = _ := (c_factor hu hv).symm

private theorem complete_sq {C : ℝ} (hC : 0 < C) (L q : ℝ) :
    180*C/(180+C) * L^2 - 180*q^2 ≤ C*(L+q)^2 :=
  let e : C*(L+q)^2 - (180*C/(180+C) * L^2 - 180*q^2) =
      ((180+C)*q + C*L)^2/(180+C) := by (field_simp; ring)
  sub_nonneg.mp (e.symm ▸ (div_nonneg (sq_nonneg _) (by positivity)))

theorem scalar_support {w u v L q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : v^2 = u^2 - 2*(L+q)) (hV : v ≤ w) :
    (L+q)/u^3 + coeff u w * L^2 - 180*q^2 ≤ v⁻¹ - u⁻¹ :=
  let hw : 0 < w := hv.trans_le hV
  let hc : 0 < c u w := show 0 < 2*(2*u+w)/(u^3*w*(u+w)^2) from by positivity
  calc
    _ = (L+q)/u^3 + (coeff u w * L^2 - 180*q^2) := add_sub_assoc _ _ _
    _ ≤ (L+q)/u^3 + c u w * (L+q)^2 := add_le_add le_rfl (complete_sq hc L q)
    _ ≤ (L+q)/u^3 + c u v * (L+q)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (c_decreases hu hv hV) (sq_nonneg _))
    _ = _ := (chord_divided hu hv ht).symm

private theorem proj_norm {x y : V} {s : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hs : ⟪x, y⟫ = s) :
    ‖x - s • y‖ = Real.sqrt (1-s^2) :=
  let he : ‖x - s • y‖^2 = 1-s^2 := calc
    _ = 1^2 - 2*(s*s) + s^2 := by
      rw [norm_sub_sq_real, hx, real_inner_smul_right, hs, norm_smul, hy, mul_one,
        Real.norm_eq_abs, sq_abs]
    _ = _ := by ring
  (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt he)

private theorem project {x y e : V} {s : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : ⟪x, y⟫ = s) (hye : ‖y+e‖ = 1) :
    -(Real.sqrt (1-s^2) * ‖e‖) - s*‖e‖^2/2 ≤ ⟪x,e⟫ :=
  let h₁ : -(Real.sqrt (1-s^2) * ‖e‖) ≤ ⟪x,e⟫ - s * (-‖e‖^2 / 2) := by
    simpa only [proj_norm hx hy hs, inner_sub_left, real_inner_smul_left, Local.radial hy hye]
      using (abs_le.mp (abs_real_inner_le_norm (x - s • y) e)).1
  by linarith only [h₁]

private theorem linear_estimate {s p q : ℝ}
    (hs : 0 ≤ 1-s^2) (hr : p^2 + q^2 ≤ (21/1000:ℝ)^2) :
    Real.sqrt (1-s^2) * (p+q) ≤ 21/1000 * Real.sqrt (2*(1-s^2)) :=
  let hpq : (p+q)^2 ≤ 2*(21/1000:ℝ)^2 := by nlinarith [sq_nonneg (p-q)]
  let h₂ : 0 ≤ 2*(1-s^2) := mul_nonneg (by norm_num) hs
  let h₃ : Real.sqrt (1-s^2) * (p+q) ≤ Real.sqrt ((21/1000:ℝ)^2 * (2*(1-s^2))) :=
    Real.le_sqrt_of_sq_le <| calc
      _ = (1-s^2) * (p+q)^2 := by rw [mul_pow, Real.sq_sqrt hs]
      _ ≤ (1-s^2) * (2*(21/1000:ℝ)^2) := mul_le_mul_of_nonneg_left hpq hs
      _ = _ := by ring
  h₃.trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)])

theorem support_radius {x y d e : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1)
    (hr : ‖d‖^2 + ‖e‖^2 ≤ (21/1000:ℝ)^2) :
    -h ⟪x,y⟫ ≤ ⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫ :=
  let s := ⟪x,y⟫
  let hs : 0 ≤ 1-s^2 := sub_nonneg.mpr (by simpa [hx, hy] using Local.inner_sq_bound x y)
  let hd := project hy hx (real_inner_comm x y) hxd
  let he := project hx hy (rfl : ⟪x,y⟫ = s) hye
  let hm := linear_estimate hs hr
  let hq := (abs_le.mp (abs_real_inner_le_norm d e)).1
  let ha := mul_le_mul_of_nonneg_right (le_abs_self s)
    (add_nonneg (sq_nonneg ‖d‖) (sq_nonneg ‖e‖))
  let hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+|s| by positivity)
  let hb' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*(1-s^2) ≤ 2*(1-s^2)+((10000:ℝ)⁻¹)^2 from le_add_of_nonneg_right (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 21/1000)
  show -(21/1000 * Real.sqrt (2*(1-s^2)+((10000:ℝ)⁻¹)^2) + (1+|s|) * (21/1000)^2 / 2) ≤ _ from by
    linarith only [hd, he, hm, hq, ha, hb, hb', sq_nonneg (‖d‖ - ‖e‖)]

private theorem shifted_chord {x y d e : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1) :
    ‖x+d-(y+e)‖^2 = ‖x-y‖^2 - 2*(⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫) := by
  simp only [norm_sub_sq_real, hxd, hye, hx, hy, inner_add_left, inner_add_right,
    real_inner_comm y d]
  ring


theorem pair_support {x y d e : V} {h : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1)
    (hxy : x ≠ y) (hde : x+d ≠ y+e)
    (hh : -h ≤ ⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫) :
    (⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫) / ‖x-y‖^3 +
      coeff ‖x-y‖ (Real.sqrt (‖x-y‖^2+2*h)) * (⟪x,e⟫ + ⟪y,d⟫)^2 - 180*⟪d,e⟫^2 ≤
      ‖x+d-(y+e)‖⁻¹ - ‖x-y‖⁻¹ :=
  let ht := shifted_chord hx hy hxd hye
  let hv : ‖x+d-(y+e)‖ ≤ Real.sqrt (‖x-y‖^2+2*h) :=
    Real.le_sqrt_of_sq_le (by linarith only [ht, hh])
  scalar_support (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hde)) ht hv

end T22.Boost
