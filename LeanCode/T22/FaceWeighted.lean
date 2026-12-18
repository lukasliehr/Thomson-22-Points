import T22.FaceBalance
import T22.LocalStrongFaces

noncomputable section
open scoped RealInnerProductSpace
open T22.FaceDraw Real
namespace T22.Drawing.Filter

theorem weighted {t u v r : ℝ} (ht : t ∈ Set.Icc (0.334978 : ℝ) 0.475)
    (hu : u ∈ Set.Icc (0.515 : ℝ) 0.795) (hv : v ∈ Set.Icc (0.515 : ℝ) 0.795)
    (hm : 0 ≤ margin t u v) (hr : 0 < r) (eg : r^2 = gram t u v) :
    0.6803 + 0.19 * (S t u v / r) ≤ Strong.angle v t u :=
  let p := √(1-t^2)*√(1-u^2)
  let Q := v-t*u
  have a : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have b : 0 < 1-u^2 := by nlinarith [hu.1,hu.2]
  have hp : 0 < p := mul_pos (sqrt_pos.mpr a) (sqrt_pos.mpr b)
  have hq : 0 < Q := by unfold Q; nlinarith [ht.2,hu.1,hu.2,hv.1]
  have he : p^2 = Q^2+r^2 :=
    by rw [show p = √(1-t^2)*√(1-u^2) from rfl,mul_pow,sq_sqrt a.le,sq_sqrt b.le,eg,gram]; unfold Q;ring
  let θ := arccos (Q/p)
  have qpos := div_pos hq hp
  have hl : Q/p < 1 := (div_lt_one hp).mpr
    (lt_of_not_ge fun le => by linarith only [pow_le_pow_left₀ hp.le le 2,he,sq_pos_of_pos hr])
  have ht₁ : 0 < θ := arccos_pos.mpr hl
  have ht₂ : θ < π/2 := arccos_lt_pi_div_two.mpr qpos
  have hcos : cos θ = Q/p := cos_arccos (by linarith) hl.le
  have hsin : sin θ = r/p :=
    have hsq : (sin θ)^2 = (r/p)^2 :=
      by rw [sin_sq,hcos,div_pow,div_pow];field_simp;linarith only [he]
    (sq_eq_sq₀ (sin_pos_of_pos_of_lt_pi ht₁ (by linarith [pi_pos])).le (div_pos hr hp).le).mp hsq
  have hf := tangent ht₁ ht₂.le
  have eq : cos θ / sin θ = Q/r := by rw [hcos,hsin,div_div_div_cancel_right₀ hp.ne']
  have hc : charge t u v ≤ 0.4939*r :=
    le_of_sq_le_sq (by rw [mul_pow,eg]; exact lower_sq ht hu hv hm)
      (mul_nonneg (by norm_num) hr.le)
  have hv : 0.4*(Q/r) + 0.19*(S t u v/r) ≤ 0.4939 :=
    by rw [← mul_div_assoc,← mul_div_assoc,← add_div]; exact (div_le_iff₀ hr).mpr hc
  show 0.6803 + 0.19 * (S t u v / r) ≤ θ from
    by linarith only [hf,eq,hv]

end T22.Drawing.Filter
