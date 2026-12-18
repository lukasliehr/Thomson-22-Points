import T22.LocalAngleCalibration
import T22.LocalAngleTrig

/-! The angular approximation is proved uniformly, using explicit
bounds for the differential identities and the center value. -/
namespace T22.Strong.Model
open Real
noncomputable section

def deviation (x y z : ℝ) := g.real x y z - Strong.angle x y z

private theorem err_x {U V e r : ℝ} (he : xEq U V = e)
    (hb : |e| ≤ e0.cost) (hh : |U/2^54 - r| ≤ 1/5000000) :
    |25/4 * V / 2^54 - -r| ≤ 1/1000000 :=
  have hc := Nat.cast_le (α := ℝ) |>.mpr e0_size
  by
    unfold xEq at he
    push_cast at hc
    exact abs_le.mpr ⟨by linarith only [he,hc,(abs_le.mp hb).1,(abs_le.mp hh).2],
      by linarith only [he,hc,(abs_le.mp hb).2,(abs_le.mp hh).1]⟩

private theorem err_y {x y z U V e r : ℝ} {t : Tensor}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (he : yEq (aff (unit x)) (aff (unit y)) (aff (unit z)) U V = e)
    (hb : |e| ≤ t.cost) (hcost : 10000000*t.cost ≤ 2^54*4*200^2)
    (hh : |U/2^54 - r| ≤ 1/5000000) :
    |25/4 * V / 2^54 - (z - x*y)*r / (1-y^2)| ≤ 1/1000000 :=
  have hc := Nat.cast_le (α := ℝ) |>.mpr hcost
  have ha : |(z-x*y)*(U/2^54 - r)| ≤ 1/5000000 :=
    (abs_mul _ _).trans_le ((mul_le_mul (product_diff hz hx hy) hh (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hp : 0 < 1-y^2 := lt_of_lt_of_le (by norm_num) (gap_bound hy)
  by
    rw [unit_eq,unit_eq,unit_eq] at he
    unfold yEq at he
    push_cast at hc
    rw [show 25/4 * V / 2^54 - (z - x*y)*r / (1-y^2) =
      (25/4 * V / 2^54 * (1-y^2) - (z-x*y)*r) / (1-y^2) by
        rw [sub_div, mul_div_cancel_right₀ _ hp.ne'], abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact abs_le.mpr ⟨by linarith only [he,hc,(abs_le.mp hb).1,(abs_le.mp ha).1,gap_bound hy],
      by linarith only [he,hc,(abs_le.mp hb).2,(abs_le.mp ha).2,gap_bound hy]⟩

variable {x y z : ℝ}

theorem ctrl_x (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    control (fun a => deviation a y z) x (1/1000000) :=
  ⟨_,(deriv_x g x y z).sub (angle_x hx hy hz),
    err_x (x_point _ _ _) (val_bound e0 x y z hx hy hz) (h_error hx hy hz)⟩

theorem ctrl_y (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    control (fun a => deviation x a z) y (1/1000000) :=
  ⟨_,(deriv_y g x y z).sub (angle_y hx hy hz),
    err_y (t := e1) hx hy hz (y_point _ _ _) (val_bound e1 x y z hx hy hz)
      e1_size (h_error hx hy hz)⟩

theorem ctrl_z (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    control (fun a => deviation x y a) z (1/1000000) :=
  ⟨_,(deriv_z g x y z).sub (angle_z hx hy hz),
    err_y (t := e2) hx hz hy (z_point _ _ _) (val_bound e2 x y z hx hy hz)
      e2_size (h_error hx hy hz)⟩

theorem approximation (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    |g.real x y z - fit x y z| ≤ 1/2000000 :=
  have e : g.val 3 (unit x) (unit y) (unit z) - 4*poly (unit x) (unit y) (unit z) =
      change.val 3 (unit x) (unit y) (unit z) := off_point _ _ _
  have hc := Nat.cast_le (α := ℝ) |>.mpr change_size
  have hb := abs_le.mp (val_bound change x y z hx hy hz)
  by unfold Tensor.real fit; push_cast at hc
     exact abs_le.mpr ⟨by linarith only [e,hc,hb.1],by linarith only [e,hc,hb.2]⟩

theorem accurate : Accurate :=
  fun x hx y hy z hz =>
    have hb : |g.real x y z - Strong.angle x y z| ≤ 1/5000000 + 0.48*(1/1000000) :=
      box (f := deviation) hx hy hz (by norm_num) g_center
        (fun _ hu => ctrl_x hu hy hz) (fun _ hu => ctrl_y mid hu hz)
        (fun _ hu => ctrl_z mid mid hu)
    have ha := approximation hx hy hz
    abs_le.mpr ⟨by linarith only [(abs_le.mp hb).2,(abs_le.mp ha).1],
      by linarith only [(abs_le.mp hb).1,(abs_le.mp ha).2]⟩

end
end T22.Strong.Model
