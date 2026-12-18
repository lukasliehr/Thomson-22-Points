import T22.LocalWeakCalibration
import T22.LocalWeakTrig

/-! Two residual inequalities for the opposite-side and incident-side
partial derivatives. They use the same reciprocal-square-root witness. -/
namespace T22.Weak.Model
open T22.Strong.Model Moment.Theta Real
noncomputable section

theorem err_first {a : ℕ} {U V e r : ℝ} {t : Tensor}
    (ha : a = 140022 ∨ a = 280000)
    (he : xs (a:ℝ) U V = e) (hb : |e| ≤ t.cost)
    (hc : 25000000 * cost t ≤ 2^56*a)
    (hh : |U/2^56 - r| ≤ 1/12500000) :
    |2000000/a * V / 2^56 - -r| ≤ 1/2500000 := by
  rw [cost_eq] at hc
  have hn := Nat.cast_le (α := ℝ) |>.mpr hc
  unfold xs at he
  rcases ha with rfl|rfl <;> push_cast at he hn ⊢
  all_goals exact abs_le.mpr ⟨by linarith only [he,hn,(abs_le.mp hb).1,(abs_le.mp hh).2],
      by linarith only [he,hn,(abs_le.mp hb).2,(abs_le.mp hh).1]⟩

theorem err_incident {a : ℕ} {x y z U V e r : ℝ} {t : Tensor}
    (ha : a = 140022 ∨ a = 280000)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (he : ys (a:ℝ) (2000000*x) (2000000*y) (2000000*z) U V = e)
    (hb : |e| ≤ t.cost) (hc : 25000000 * cost t ≤ 2^56*a*2000000^2)
    (hh : |U/2^56 - r| ≤ 1/12500000) :
    |2000000/a * V / 2^56 - (z - x*y)*r / (1-y^2)| ≤ 1/2500000 := by
  rw [cost_eq] at hc
  have hn := Nat.cast_le (α := ℝ) |>.mpr hc
  have ht : |(z-x*y)*(U/2^56 - r)| ≤ 1/12500000 :=
    (abs_mul _ _).trans_le ((mul_le_mul (product_bound hz hx hy) hh (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hp : 0 < 1-y^2 := lt_of_lt_of_le (by norm_num) (gap_bound hy)
  rw [show 2000000/a * V / 2^56 - (z-x*y)*r / (1-y^2) =
      (2000000/a * V / 2^56 * (1-y^2) - (z-x*y)*r) / (1-y^2) by
        rw [sub_div, mul_div_cancel_right₀ _ hp.ne'], abs_div,abs_of_pos hp,div_le_iff₀ hp]
  unfold ys at he
  rcases ha with rfl|rfl <;> push_cast at he hn ⊢
  all_goals exact abs_le.mpr ⟨by linarith only [he,hn,(abs_le.mp hb).1,(abs_le.mp ht).1,gap_bound hy],
      by linarith only [he,hn,(abs_le.mp hb).2,(abs_le.mp ht).2,gap_bound hy]⟩

end
end T22.Weak.Model
