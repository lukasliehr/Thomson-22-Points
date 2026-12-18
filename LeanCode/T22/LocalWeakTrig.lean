import T22.LocalWeakDerivative

/-! Partial derivatives of the spherical corner on the closed box of triangles with one inserted edge. -/
namespace T22.Weak.Model
open T22.Strong.Model Real
noncomputable section

def side (x : ℝ) := Real.sqrt (1-x^2)
def ratio (x y z : ℝ) := (x-y*z) / (side y * side z)

variable {x y z : ℝ}

theorem side_pos (hx : x ∈ K) : 0 < side x :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (gap_bound hx))

theorem side_sq (hx : x ∈ K) : side x ^ 2 = 1-x^2 :=
  Real.sq_sqrt (lt_of_lt_of_le (by norm_num) (gap_bound hx) : 0 < 1-x^2).le

theorem ratio_sq (hy : y ∈ K) (hz : z ∈ K) (x : ℝ) :
    1 - ratio x y z ^ 2 = D x y z / (side y * side z)^2 :=
  have hp := mul_pos (side_pos hy) (side_pos hz)
  by
    rw [ratio,div_pow,← div_self (pow_ne_zero 2 hp.ne'),← sub_div,mul_pow,
      side_sq hy,side_sq hz]
    congr 1
    unfold D
    ring

theorem ratio_deriv {f : ℝ → ℝ} {u v : ℝ} (_hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hD : 0 < D x y z)
    (hf : HasDerivAt f v u) (he : f u = ratio x y z) :
    HasDerivAt (fun t => arccos (f t)) (-(side y * side z)/√(D x y z) * v) u :=
  have hp := mul_pos (side_pos hy) (side_pos hz)
  have hk := hD
  have ha : 0 < 1 - ratio x y z ^ 2 :=
    (ratio_sq hy hz x).symm ▸ div_pos hk (sq_pos_of_pos hp)
  have hb := Real.hasDerivAt_arccos (x := ratio x y z)
    (fun e => by rw [e] at ha; norm_num at ha)
    (fun e => by rw [e] at ha; norm_num at ha)
  have hd := hb.comp_of_eq u hf he.symm
  hd.congr_deriv (by
    rw [ratio_sq hy hz,Real.sqrt_div hk.le,Real.sqrt_sq hp.le]
    field_simp)

theorem angle_x (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hD : 0 < D x y z) :
    HasDerivAt (fun t => Strong.angle t y z) (-(√(D x y z))⁻¹) x :=
  have hf := ((hasDerivAt_id' x).sub_const (y*z)).div_const (side y * side z)
  have hp := mul_pos (side_pos hy) (side_pos hz)
  have hk := Real.sqrt_pos.mpr (hD)
  (ratio_deriv hx hy hz hD hf rfl).congr_deriv (by field_simp; rw [div_self hp.ne'])

theorem deriv_side (hx : x ∈ K) : HasDerivAt side (-x / side x) x :=
  have hp : 0 < 1-x^2 := lt_of_lt_of_le (by norm_num) (gap_bound hx)
  ((((hasDerivAt_id' x).pow 2).const_sub 1).sqrt hp.ne').congr_deriv
    (by norm_num [side]; ring)

theorem angle_y (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hD : 0 < D x y z) :
    HasDerivAt (fun t => Strong.angle x t z)
      ((z - x*y) * (√(D x y z))⁻¹ / (1-y^2)) y :=
  have hu := side_pos hy
  have hv := side_pos hz
  have hw := Real.sqrt_pos.mpr (hD)
  have h₁ := ((hasDerivAt_id' y).mul_const z).const_sub x
  have h₂ := (deriv_side hy).mul_const (side z)
  have hf := h₁.div h₂ (mul_pos hu hv).ne'
  (ratio_deriv hx hy hz hD hf rfl).congr_deriv (by
    simp only [one_mul]
    rw [← side_sq hy]
    field_simp
    linarith only [congrArg (z * ·) (side_sq hy)])

theorem angle_z (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hD : 0 < D x y z) :
    HasDerivAt (fun t => Strong.angle x y t)
      ((y - x*z) * (√(D x y z))⁻¹ / (1-z^2)) z :=
  have he : (fun t => Strong.angle x y t) = (fun t => Strong.angle x t y) :=
    funext fun t => by simp only [Strong.angle,mul_comm]
  have hd : D x y z = D x z y := by unfold D; ring
  by rw [he,hd]; exact angle_y hx hz hy (hd ▸ hD)

end
end T22.Weak.Model

