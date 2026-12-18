import T22.LocalAngleControl
import T22.LocalWeakModel

namespace T22.Weak.Model
open T22.Strong.Model CAP.Wsos Moment.Theta Finset Real
noncomputable section

abbrev I := Set.Icc (0.334978:ℝ) 0.475
abbrev J := Set.Icc (0.515:ℝ) 0.795
abbrev K := Set.Icc (0.334978:ℝ) 0.795

theorem mid₁ : (0.404989:ℝ) ∈ I := by norm_num [I]
theorem mid₂ : (0.655:ℝ) ∈ J := by norm_num [J]

variable {x y z : ℝ}
theorem weak_le (hx : x ∈ I) : |weak x| ≤ 1 :=
  by norm_num [weak]; exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
theorem rim_le (hx : x ∈ J) : |rim x| ≤ 1 :=
  by norm_num [rim]; exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem wi (hx : x ∈ I) : x ∈ K := ⟨hx.1,hx.2.trans (by norm_num)⟩
theorem wj (hx : x ∈ J) : x ∈ K := ⟨(by norm_num : (0.334978:ℝ) ≤ 0.515).trans hx.1,hx.2⟩

theorem D_bound (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) : 0.04 ≤ D x y z :=
  have h₁ := mul_nonneg (show 0 ≤ x by linarith only [hx.1])
    (mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hz.2))
  have h₂ := mul_nonneg (show 0 ≤ 1.31 - 1.59*x by linarith only [hx.2])
    (show 0 ≤ 1.59 - y - z by linarith only [hy.2,hz.2])
  have sec {l u t : ℝ} (a : l ≤ t) (b : t ≤ u) := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  by unfold D; linarith only [h₁,h₂,hx.1,sec hx.1 hx.2,sec hy.1 hy.2,sec hz.1 hz.2]

theorem D_pos (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) : 0 < D x y z :=
  lt_of_lt_of_le (by norm_num) (D_bound hx hy hz)
theorem root_bound (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) : 0.2 ≤ √(D x y z) :=
  le_sqrt_of_sq_le ((by norm_num : (0.2:ℝ)^2 ≤ 0.04).trans (D_bound hx hy hz))
theorem gap_bound (hx : x ∈ K) : 0.36 ≤ 1-x^2 := by nlinarith only [hx.1,hx.2]
theorem product_bound (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : |x-y*z| ≤ 1 :=
  have nn {t : ℝ} (ht : t ∈ K) : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 0.334978).trans ht.1
  have h := mul_le_mul hy.2 hz.2 (nn hz) (by norm_num)
  abs_le.mpr ⟨by linarith only [h,hx.1],by linarith only [hx.2,mul_nonneg (nn hy) (nn hz)]⟩

theorem along {f : ℝ → ℝ} {x ε l u c d : ℝ} (hx : x ∈ Set.Icc l u) (hε : 0 ≤ ε)
    (hc : c ∈ Set.Icc l u) (hw : |x-c| ≤ d)
    (hf : ∀ x ∈ Set.Icc l u, control f x ε) : |f x - f c| ≤ ε*d :=
  have hd (z) (hz : z ∈ Set.Icc l u) := (hf z hz).choose_spec.1
  have ho : ∀ z ∈ Set.Icc l u, DifferentiableAt ℝ f z := fun z hz => (hd z hz).differentiableAt
  have hb (z) (hz : z ∈ Set.Icc l u) : ‖deriv f z‖ ≤ ε := by
    rw [(hd z hz).deriv,Real.norm_eq_abs]
    exact (hf _ hz).choose_spec.2
  have ht : |f x - f c| ≤ ε * |x - c| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le ho hb (convex_Icc _ _) hc hx
  ht.trans (mul_le_mul_of_nonneg_left hw hε)

theorem box {f : ℝ → ℝ → ℝ → ℝ} {ε b : ℝ}
    (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) (hε : 0 ≤ ε)
    (hf : |f 0.404989 0.655 0.655| ≤ b)
    (dx : ∀ a ∈ I, control (fun t => f t y z) a ε)
    (dy : ∀ a ∈ J, control (fun t => f 0.404989 t z) a ε)
    (dz : ∀ a ∈ J, control (fun t => f 0.404989 0.655 t) a ε) :
    |f x y z| ≤ b + 0.350011 * ε :=
  have ha := abs_le.mp (along hx hε mid₁ (d:=0.070011)
    (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) dx)
  have hb := abs_le.mp (along hy hε mid₂ (d:=0.14)
    (abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩) dy)
  have hc := abs_le.mp (along hz hε mid₂ (d:=0.14)
    (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩) dz)
  abs_le.mpr ⟨by linarith only [ha.1,hb.1,hc.1,(abs_le.mp hf).1],
    by linarith only [ha.2,hb.2,hc.2,(abs_le.mp hf).2]⟩

def series (t : Tensor) (x y z : ℝ) := t.val 3 (weak x) (rim y) (rim z)/2^56

theorem weak_deriv (x : ℝ) : HasDerivAt weak (2000000/140022) x :=
  (((hasDerivAt_id' x).sub_const 0.404989).div_const 0.070011).congr_deriv (by norm_num)
theorem rim_deriv (x : ℝ) : HasDerivAt rim (2000000/280000) x :=
  (((hasDerivAt_id' x).sub_const 0.655).div_const 0.140).congr_deriv (by norm_num)

variable (t : Tensor) (x y z : ℝ)
theorem dx : HasDerivAt (fun a => series t a y z)
    (2000000/140022 * t.val 0 (weak x) (rim y) (rim z) / 2^56) x :=
  (((val_x t _ (rim y) (rim z)).comp x (weak_deriv x)).div_const (2^56)).congr_deriv
    (by rw [mul_comm])
theorem dy : HasDerivAt (fun a => series t x a z)
    (2000000/280000 * t.val 1 (weak x) (rim y) (rim z) / 2^56) y :=
  (((val_y t (weak x) _ (rim z)).comp y (rim_deriv y)).div_const (2^56)).congr_deriv
    (by rw [mul_comm])
theorem dz : HasDerivAt (fun a => series t x y a)
    (2000000/280000 * t.val 2 (weak x) (rim y) (rim z) / 2^56) z :=
  (((val_z t (weak x) (rim y) _).comp z (rim_deriv z)).div_const (2^56)).congr_deriv
    (by rw [mul_comm])

theorem upper (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    |t.val 3 (weak x) (rim y) (rim z)| ≤ t.cost := by
  have helper (a b : ℝ) (h : |b| ≤ 1) : |a*b| ≤ |a| :=
    (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _))
  simp only [Tensor.val,Tensor.cost,basis,show (3 == 0) = false from rfl,
    show (3 == 1) = false from rfl,show (3 == 2) = false from rfl,Bool.false_eq_true,
    if_false,sumN_eq,Nat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ =>
    (helper _ _ (abs_tV_le (rim_le hz) k)).trans ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun j _ => (helper _ _ (abs_tV_le (rim_le hy) j)).trans
        ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)))))
  simpa using helper (t.coeff i j k:ℝ) _ (abs_tV_le (weak_le hx) i)

end
end T22.Weak.Model
