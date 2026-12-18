import T22.FaceSigned
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cotangent estimate
A tangent bound at π/4 reduces the acute angle estimate to the
nonnegativity of a single quadratic. Angles are measured in radians.
-/
noncomputable section
namespace T22.Drawing.Filter
open Real

theorem tangent {θ : ℝ} (hp : 0 < θ) (hq : θ ≤ π/2) :
    1.1742 ≤ θ + 0.4*(cos θ / sin θ) :=
  have hs := sin_pos_of_pos_of_lt_pi hp (hq.trans_lt (by linarith [pi_pos]))
  have hc := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hq⟩
  let x := cos θ / sin θ
  have eq : x * sin θ = cos θ := div_mul_cancel₀ _ hs.ne'
  have hx : 0 ≤ x := div_nonneg hc hs.le
  have ht : 0 < x+1 := by linarith
  if h : θ ≤ π/4 then
    have dif : tan (π/4-θ) = (x-1)/(x+1) :=
      have hcos : 0 < cos (π/4-θ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      by
        rw [tan_eq_sin_div_cos,div_eq_div_iff hcos.ne' ht.ne',sin_sub,cos_sub,sin_pi_div_four,cos_pi_div_four]
        rw [← eq]
        ring
    have htan : π/4 - θ ≤ tan (π/4 - θ) :=
      le_tan (sub_nonneg.mpr h) (by linarith [pi_pos])
    have lb := (le_div_iff₀ ht).mp (htan.trans_eq dif)
    have hi := mul_le_mul_of_nonneg_right pi_gt_d6.le ht.le
    have hit : (1.1742 - θ - 0.4*x)*(x+1) ≤ 0 :=
      by linarith only [lb,hi,sq_nonneg (x-1.2360025)]
    by linarith only [nonpos_of_mul_nonpos_left hit ht]
  else
    have hs' : sin (π/4) ≤ sin θ := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) hq (le_of_not_ge h)
    have hx' : x ≤ 1 := by
      apply (div_le_one hs).mpr
      exact le_trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        (le_of_not_ge h)) ((show cos (π/4) = sin (π/4) by rw [cos_pi_div_four,sin_pi_div_four]).le.trans hs')
    have h₁ := sin_le (sub_nonneg.mpr (le_of_not_ge h))
    have he : sin (θ-π/4) = (1-x)*sin θ*sin (π/4) :=
      by rw [sin_sub,show cos (π/4) = sin (π/4) by rw [cos_pi_div_four,sin_pi_div_four],← eq];ring
    have h₂ : (0.5:ℝ) ≤ sin θ*sin (π/4) :=
      le_trans (by rw [sin_pi_div_four]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
        (mul_le_mul_of_nonneg_right hs' (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])))
    by linarith only [pi_gt_d6,he,h₁,hx',mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx')]

end T22.Drawing.Filter
