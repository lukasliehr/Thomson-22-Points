import T22.LocalRotation

/-! The cubic lower support in Section 2. All inverse powers here are real. -/
noncomputable section
namespace T22.Local

private theorem newton_minorant (x H : ℝ) (hx : 0 < x) (hH : 0 ≤ H) :
    (3*H-x^2*H^3)/2 ≤ x⁻¹ :=
  let h : 0 ≤ (x*H-1)^2*(x*H+2) := by positivity
  (mul_le_mul_iff_left₀ hx).mp (by
    linarith only [h, mul_inv_cancel₀ hx.ne'])

private theorem remainder (z w : ℝ) (hz : |z| ≤ 1/2) :
    -(49/16) * w^2 ≤ z^4 + (3+z)*z^2*w :=
  let hp : (3+z)^2 ≤ 49/4 := by nlinarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
  by linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg w),
    sq_nonneg (2*z^2+(3+z)*w)]

private theorem minorant (b x z w : ℝ) (hb : 0 ≤ b) (hx : 0 < x)
    (hc : b^2*x^2 = 1-2*(z+w)) (hz : |z| ≤ 1/2) :
    b * (z+w+3/2*z^2+3*z*w+5/2*z^3-49/16*w^2) ≤ x⁻¹-b :=
  let H := b*(1+z)
  let hH : 0 ≤ H := mul_nonneg hb (by linarith [(abs_le.mp hz).1])
  let e : (3*H-x^2*H^3)/2 =
      b * (1+z+w+3/2*z^2+3*z*w+5/2*z^3+z^4+(3+z)*z^2*w) :=
    calc
      _ = b * (3*(1+z)-(b^2*x^2)*(1+z)^3)/2 := by unfold H; ring
      _ = _ := by rw [hc]; ring
  by linarith only [e, newton_minorant x H hx hH, mul_le_mul_of_nonneg_left (remainder z w hz) hb]

theorem lower_support {u v L q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hU : 54/100 ≤ u^2) (hL : |L| ≤ 1/10) (ht : v^2 = u^2 - 2*(L+q)) :
    (u⁻¹)^3 * (L+q) + 3/2 * (u⁻¹)^5 * L^2 +
      (3 * (u⁻¹)^5 * L*q + 5/2 * (u⁻¹)^7 * L^3) - 16*q^2 ≤ v⁻¹ - u⁻¹ :=
  let b := u⁻¹
  let hb : 0 < b := inv_pos.mpr hu
  let hb' : b ≤ 137/100 := (inv_le_iff_one_le_mul₀ hu).mpr (by nlinarith)
  let hb2 : b^2 ≤ 2 := by nlinarith
  let hb5 : b^5 ≤ 5 := (pow_le_pow_left₀ hb.le hb' 5).trans (by norm_num)
  let hz : |b^2 * L| ≤ 1/2 := calc
    _ = b^2 * |L| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ 2 * (1/10) := mul_le_mul hb2 hL (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num
  let hc : b^2*v^2 = 1 - 2*(b^2*L+b^2*q) :=
    let he : b^2*u^2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hu.ne', one_pow]
    by rw [ht]; linarith only [he]
  have h16 : 49/16*b^5*q^2 ≤ 16*q^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hb5]) (sq_nonneg q)
  calc
    _ ≤ b^3*(L+q) + 3/2*b^5*L^2 + (3*b^5*L*q + 5/2*b^7*L^3) - 49/16*b^5*q^2 :=
      sub_le_sub_left h16 _
    _ = b * (b^2*L+b^2*q+3/2*(b^2*L)^2+3*(b^2*L)*(b^2*q)+
          5/2*(b^2*L)^3-49/16*(b^2*q)^2) := by ring
    _ ≤ _ := minorant b v _ _ hb.le hv hc hz

end T22.Local
