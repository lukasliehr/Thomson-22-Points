import T22.FaceInterpolate

/-! Short-arc lower bounds with exact rational endpoint tests. -/
noncomputable section
open Real
open T22.Drawing.Angle (rad)
namespace T22.Drawing.Filter

theorem quarter {w c : ℝ} (h : w ≤ 0.785398)
    (hc : c ≤ 0.7071*(1-(0.7854-w)^2/2 + (0.785398-w) - (0.7854-w)^3/6))
    (hi : 0 ≤ c) : c ≤ cos w :=
  let a := π/4-w
  have hl : 0.785398-w ≤ a := by unfold a;linarith only [pi_gt_d6]
  have hu : a ≤ 0.7854-w := by unfold a;linarith only [pi_lt_d4]
  have ha := (sub_nonneg.mpr h).trans hl
  have cosb := one_sub_sq_div_two_le_cos (x := a)
  have sinb := sin_ge_sub_cube ha
  have hb : c ≤ 0.7071*(cos a+sin a) :=
    by linarith only [hl,cosb,sinb,hc,pow_le_pow_left₀ ha hu 2,pow_le_pow_left₀ ha hu 3]
  have root : 0.7071 ≤ √2 / 2 :=
    by nlinarith [le_sqrt_of_sq_le (by norm_num : (1.4142:ℝ)^2 ≤ 2)]
  have eq : cos w = √2 / 2 * (cos a+sin a) :=
    calc
      _ = cos (π/4-a) := by rw [show π/4-a=w from sub_sub_cancel _ _]
      _ = _ := by rw [cos_sub,cos_pi_div_four,sin_pi_div_four,mul_add]
  hb.trans ((mul_le_mul_of_nonneg_right root
    (nonneg_of_mul_nonneg_right (hi.trans hb) (by norm_num))).trans_eq eq.symm)

theorem half {w c : ℝ} (h : w ≤ 1.570796)
    (hc : c ≤ (1.570796-w) - (1.5708-w)^3/6) : c ≤ cos w :=
  have hl : 1.570796-w ≤ π/2-w := by linarith only [pi_gt_d6]
  have hu : π/2-w ≤ 1.5708-w := by linarith only [pi_lt_d4]
  have ha := (sub_nonneg.mpr h).trans hl
  have hb := sin_ge_sub_cube ha
  by rw [sin_pi_div_two_sub] at hb; linarith only [hc,hb,hl,pow_le_pow_left₀ ha hu 3]

theorem bound {u v z c w θ : ℝ} (a : u ∈ Set.Icc (0.475 : ℝ) 0.795)
    (b : v ∈ Set.Icc (0.475 : ℝ) 0.795) (h : fits z c u v)
    (hz : cos θ * (rad u*rad v) ≤ z-u*v) (hn : 0 ≤ θ)
    (hπ : w ≤ π) (hc : c ≤ cos w) : w ≤ θ :=
  have p := mul_pos (Angle.Range.pos a) (Angle.Range.pos b)
  have hp : cos θ ≤ c := le_of_mul_le_mul_right (hz.trans h) p
  le_of_not_gt fun e => (cos_lt_cos_of_nonneg_of_le_pi hn hπ e).not_ge (hp.trans hc)

def fee (u : ℝ) := if u < 0.719 then 0 else if u < 0.760 then 0.027
  else if u < 0.785 then 0.052 else (0.063 : ℝ)

theorem fee_bounds (u : ℝ) : 0 ≤ fee u ∧ fee u ≤ 0.063 := by
  unfold fee
  split_ifs <;> norm_num

end T22.Drawing.Filter
