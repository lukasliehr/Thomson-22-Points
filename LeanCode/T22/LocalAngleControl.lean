import T22.LocalAngleAnchor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Quantitative control of a real function on the closed contact cube
using the three straight segments from its center. -/
namespace T22.Strong.Model
open Real Finset
noncomputable section

def D (x y z : ℝ) := 1 + 2*x*y*z - x^2 - y^2 - z^2

def control (f : ℝ → ℝ) (x ε : ℝ) :=
  ∃ v : ℝ, HasDerivAt f v x ∧ |v| ≤ ε

theorem mid : (0.635:ℝ) ∈ I := by norm_num [I]

theorem along {f : ℝ → ℝ} {x ε : ℝ} (hx : x ∈ I) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ I, control f x ε) :
    |f x - f 0.635| ≤ ε*0.16 :=
  have hd (z) (hz : z ∈ I) := (hf z hz).choose_spec.1
  have ho : ∀ z ∈ I, DifferentiableAt ℝ f z := fun z hz => (hd z hz).differentiableAt
  have hb (z) (hz : z ∈ I) : ‖deriv f z‖ ≤ ε := by
    rw [(hd z hz).deriv,Real.norm_eq_abs]
    exact (hf _ hz).choose_spec.2
  have ht : |f x - f 0.635| ≤ ε * |x - 0.635| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le ho hb (convex_Icc _ _) mid hx
  ht.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) hε)

theorem box {f : ℝ → ℝ → ℝ → ℝ} {x y z ε b : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hε : 0 ≤ ε)
    (hf : |f 0.635 0.635 0.635| ≤ b)
    (dx : ∀ a ∈ I, control (fun t => f t y z) a ε)
    (dy : ∀ a ∈ I, control (fun t => f 0.635 t z) a ε)
    (dz : ∀ a ∈ I, control (fun t => f 0.635 0.635 t) a ε) :
    |f x y z| ≤ b + 0.48 * ε :=
  have ha := abs_le.mp (along hx hε dx)
  have hb := abs_le.mp (along hy hε dy)
  have hc := abs_le.mp (along hz hε dz)
  abs_le.mpr ⟨by linarith only [ha.1,hb.1,hc.1,(abs_le.mp hf).1],
    by linarith only [ha.2,hb.2,hc.2,(abs_le.mp hf).2]⟩

variable {x y z : ℝ}

theorem D_bound (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) : 0.09 ≤ D x y z :=
  have nn (u : ℝ) (a : 0.475 ≤ u) : 0 ≤ u := le_trans (by norm_num) a
  have sec (u : ℝ) (a : 0.475 ≤ u) (b : u ≤ 0.795) := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  have h := mul_le_mul hy.2 hz.2 (nn _ hz.1) (by norm_num)
  have x₀ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.2)
  have y₀ := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hy.2)
  by unfold D; linarith only [sec _ hx.1 hx.2,sec _ hy.1 hy.2,sec _ hz.1 hz.2,x₀,y₀,hx.2,hy.2,hz.2]

theorem D_pos (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) : 0 < D x y z :=
  lt_of_lt_of_le (by norm_num) (D_bound hx hy hz)

theorem root_bound (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) : 0.3 ≤ √(D x y z) :=
  le_sqrt_of_sq_le ((by norm_num : (0.3:ℝ)^2 ≤ 0.09).trans (D_bound hx hy hz))

theorem gap_bound (hx : x ∈ I) : 0.36 ≤ 1-x^2 := by nlinarith only [hx.1,hx.2]

theorem product_diff (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) : |x-y*z| ≤ 1 :=
  have nn {t : ℝ} (ht : t ∈ I) : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 0.475).trans ht.1
  have h := mul_le_mul hy.2 hz.2 (nn hz) (by norm_num)
  abs_le.mpr ⟨by linarith only [h,hx.1],by linarith only [hx.2,mul_nonneg (nn hy) (nn hz)]⟩

theorem unit_eq (x : ℝ) : aff (unit x) = 200*x := by unfold aff unit; ring

theorem dx_D (x y z : ℝ) : HasDerivAt (fun t => D t y z) (2*(y*z-x)) x :=
  have f := (hasDerivAt_id' x)
  ((((f.const_mul 2).mul_const y).mul_const z).const_add 1 |>.sub (f.pow 2)
    |>.sub_const (y^2) |>.sub_const (z^2)).congr_deriv (by norm_num; ring)

theorem D_swap (x y z : ℝ) : D x y z = D y x z := by unfold D; ring
theorem D_rev (x y z : ℝ) : D x y z = D z y x := by unfold D; ring

end
end T22.Strong.Model
