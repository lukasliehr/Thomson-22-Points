import T22.ForcePlainRadius

/-! The two inverse-cube inequalities and three endpoint pair estimates
cover the closed product intervals, including both shared boundaries. -/
noncomputable section
namespace T22.ForcePlain
open Two

set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

def bits (w : Witness) :=
  if w.endpoint = 435 then bits435 else if w.endpoint = 475 then bits475 else bits515

theorem pos {i : Index} {t : ℝ} (ht : Allowed i t) : 0 < 2 - 2*t :=
  by linarith only [(subset ht).2]

theorem norm_eq {i : Index} {t : ℝ} (ht : Allowed i t) :
    1 - (Real.sqrt (2-2*t))^2/2 = t := by rw [Real.sq_sqrt (pos ht).le]; ring

theorem inv_bound' (inv_pass : ∀ i, 
    (fits (loBits i) i ∧ passed (loBits i) (invCode i false) = true) ∧
    (fits (hiBits i) i ∧ passed (hiBits i) (invCode i true) = true)) (i : Index) (t : ℝ) (ht : (span i).contains t) :
    |poly (inv i) (coord i t) - Two.f t ^ 3| ≤ (err i : ℝ)/2^56 :=
  let ⟨⟨a,b⟩,⟨c,d⟩⟩ := inv_pass i
  have hl := (checked a b ht).trans_eq (inv_eq i false _)
  have hu := (checked c d ht).trans_eq (inv_eq i true _)
  have hp := pow_pos (Real.sqrt_pos.mpr (pos (i := i) ht)) 3
  by
    simp only [invReal, Bool.false_eq_true, if_false, if_true,norm_eq (i := i) ht] at hl hu
    have h₁ := (div_le_iff₀ hp).mpr (by linarith only [hu] :
      (1:ℝ) ≤ (poly (inv i) (coord i t)+(err i:ℝ)/2^56) * (Real.sqrt (2-2*t))^3)
    have h₂ := (le_div_iff₀ hp).mpr (by linarith only [hl] :
      (poly (inv i) (coord i t)-(err i:ℝ)/2^56) * (Real.sqrt (2-2*t))^3 ≤ (1:ℝ))
    rw [Two.f,inv_pow,←one_div]
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem clear {r t : ℝ} (hr : 0 < r) (h : r^2 = 2-2*t) (m p q : ℝ) :
    r * (r⁻¹ - ((p + m * (r⁻¹ ^ 3 * (1-t*t))) + (p + m * (r⁻¹ ^ 3 * (1-t*t)))) - 2*q) =
    1 - (1+t)*m - r*(2*p+2*q) := by
  field_simp
  linear_combination ((1+t)*m)*h

theorem diagonal (w : Witness) {i : Index} {t : ℝ} (ht : Allowed i t) :
    Real.sqrt (2-2*t) * pair w t =
      1 - (1+t)*multiplier w t - (Real.sqrt (2-2*t))*(2*root w t t 1+2*zonal w t) :=
  clear (Real.sqrt_pos.mpr (pos ht)) (Real.sq_sqrt (pos ht).le)
    (multiplier w t) (root w t t 1) (zonal w t)

theorem lower (w : Witness) (rad_pass : ∀ i, fits (bits w i) i ∧ passed (bits w i) (radialCode w i) = true) (i : Index) (t : ℝ) (ht : (span i).contains t) :
    poly (rad w i) (coord i t) ≤ pair w t / 20 :=
  have ha := rad_pass i
  have h := (checked ha.1 ha.2 ht).trans_eq (radial_eq w i _)
  have hp := Real.sqrt_pos.mpr (pos (i := i) ht)
  le_of_mul_le_mul_left (by
    simp only [radialReal,norm_eq (i := i) ht] at h
    linarith only [h,diagonal w (i := i) ht]) hp

end T22.ForcePlain
