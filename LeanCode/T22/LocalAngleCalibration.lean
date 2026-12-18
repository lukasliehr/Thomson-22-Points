import T22.LocalAngleControl

/-! The differential residual for the approximate reciprocal square root
is bounded coefficientwise. Multiplication by the true square root turns
it into an ordinary derivative estimate. -/
namespace T22.Strong.Model
open Real
noncomputable section

def calibrated (x y z : ℝ) := √(D x y z) * h.real x y z - 1

private theorem d_ineq {U V e : ℝ} {x y z : ℝ} {t : Tensor}
    (hd : dEq (aff (unit x)) (aff (unit y)) (aff (unit z)) U V = e)
    (hb : |e| ≤ t.cost) (hc : 40000000*t.cost ≤ 2^54*4*200^3) :
    |D x y z * (25/4 * V / 2^54) + (y*z-x)*(U / 2^54)| ≤ 1/40000000 :=
  have hn := Nat.cast_le (α := ℝ) |>.mpr hc
  by
    rw [unit_eq,unit_eq,unit_eq] at hd
    unfold dEq disc gap at hd
    unfold D
    push_cast at hn
    exact abs_le.mpr ⟨by linarith only [hd,hn,(abs_le.mp hb).1],
      by linarith only [hd,hn,(abs_le.mp hb).2]⟩

theorem calibrate {x y z u v : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (h0 : f x = u)
    (hd : HasDerivAt f v x)
    (hb : |D x y z * v + (y*z-x)*u| ≤ 1/40000000) :
    control (fun t => √(D t y z) * f t - 1) x (1/10000000) :=
  have hp := D_pos hx hy hz
  have hr := Real.sqrt_pos.mpr hp
  let r := √(D x y z)
  have hder := (((dx_D x y z).sqrt hp.ne').mul hd).sub_const 1
  have e : (2*(y*z-x)/(2*r)*f x + r*v)*r = D x y z*v + (y*z-x)*u :=
    calc
      _ = 2*(y*z-x)/(2*r)*r*u + r^2*v := by rw [h0]; ring
      _ = _ := by
        rw [show r^2 = D x y z from Real.sq_sqrt hp.le]
        have eq : 2*(y*z-x)/(2*r)*r = y*z-x := by
          have hn : r ≠ 0 := hr.ne'
          field_simp
        rw [eq,add_comm]
  have hl : 1/40000000 ≤ (1/10000000:ℝ)*r := by
    unfold r
    linarith only [root_bound hx hy hz]
  ⟨_,hder,(mul_le_mul_iff_left₀ hr).mp (by rw [show ∀ t, |t| * r = |t*r| from fun t => by rw [abs_mul,abs_of_pos (show 0 < r from hr)],e]; exact hb.trans hl)⟩

variable {x y z : ℝ}

theorem calibrated_x (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    control (fun a => calibrated a y z) x (1/10000000) :=
  have hd := d0_point (unit x) (unit y) (unit z)
  have he := hd
  have hb := val_bound r0 x y z hx hy hz
  calibrate (f := fun a => h.real a y z) hx hy hz rfl (deriv_x h x y z) (d_ineq (t := r0) he hb r0_size)

theorem calibrated_y (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    control (fun a => calibrated x a z) y (1/10000000) :=
  have hd := d1_point (unit x) (unit y) (unit z)
  have he := hd
  have hb := val_bound r1 x y z hx hy hz
  have hc := calibrate (f := fun a => h.real x a z) hy hx hz rfl (deriv_y h x y z) (d_ineq (t := r1) he hb r1_size)
  have ee : (fun a => calibrated x a z) = (fun a => √(D a x z) * h.real x a z - 1) :=
    funext fun a => by rw [calibrated,D_swap]
  ee.symm ▸ hc

theorem calibrated_z (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    control (fun a => calibrated x y a) z (1/10000000) :=
  have hd := d2_point (unit x) (unit y) (unit z)
  have he := hd
  have hb := val_bound r2 x y z hx hy hz
  have hc := calibrate (f := fun a => h.real x y a) hz hy hx rfl (deriv_z h x y z) (d_ineq (t := r2) he hb r2_size)
  have ee : (fun a => calibrated x y a) = (fun a => √(D a y x) * h.real x y a - 1) :=
    funext fun a => by rw [calibrated,D_rev]
  ee.symm ▸ hc

theorem h_error (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    |h.real x y z - (√(D x y z))⁻¹| ≤ 1/5000000 :=
  have hb : |calibrated x y z| ≤ 1/1000000000 + 0.48 * (1/10000000) :=
    box (f := calibrated) hx hy hz (by norm_num) h_center
      (fun _ ht => calibrated_x ht hy hz) (fun _ ht => calibrated_y mid ht hz)
      (fun _ ht => calibrated_z mid mid ht)
  have hr := Real.sqrt_pos.mpr (D_pos hx hy hz)
  have he : √(D x y z) * (h.real x y z - (√(D x y z))⁻¹) = calibrated x y z := by
    rw [mul_sub,mul_inv_cancel₀ hr.ne',calibrated]
  (mul_le_mul_iff_right₀ hr).mp (by
    rw [show ∀ t, √(D x y z) * |t| = |√(D x y z)*t| from fun t => by rw [abs_mul, abs_of_pos hr],he]
    linarith only [hb,root_bound hx hy hz])

end
end T22.Strong.Model
