import T22.LocalStrongPackedBern
import Mathlib.Tactic.FinCases

namespace T22.Packed.Bern
open Finset CAP.Wsos

noncomputable section

theorem value_add (u v : ℝ) (f g : Fin 16 → ℤ) :
    value u v (fun i => f i + g i) = value u v f + value u v g := by
  simp only [value, Int.cast_add, mul_add, sum_add_distrib]

theorem value_scale (u v : ℝ) (a : ℤ) (f : Fin 16 → ℤ) :
    value u v (fun i => a * f i) = (a : ℝ) * value u v f := by
  simp only [value, Int.cast_mul, mul_sum, mul_left_comm _ (a : ℝ)]

variable (a b : ℤ) (u v r : ℝ)

theorem denom_eval (e : (a:ℝ)*v + (b:ℝ)*u = (D:ℝ) * (u+v) * r) :
    value u v (denom a b) = 16384 * (D : ℝ)^15 * (u+v)^15 * r := by
  unfold denom
  simp only [value_scale, value1, e, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

theorem num0_eval (e : (a:ℝ)*v + (b:ℝ)*u = (D:ℝ) * (u+v) * r) (hr : 0 < r) :
    value u v (num0 a b) = value u v (denom a b) * r⁻¹ := by
  unfold num0
  simp only [value_scale, value0, denom_eval a b u v r e, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, pow_zero, one_mul, mul_inv_cancel_right₀ hr.ne']

set_option maxHeartbeats 8000000 in
theorem num_eval (e : (a:ℝ)*v + (b:ℝ)*u = (D:ℝ) * (u+v) * r) (hr : 0 < r)
    (k : Option (Fin 7)) :
    value u v (num a b k) = value u v (denom a b) * ratios 7 r k := by
  cases k with
  | none => exact num0_eval a b u v r e hr
  | some k =>
    fin_cases k <;>
      norm_num [num, ratios, Rank.leg, qV, qPair, Nat.factorial, denom_eval a b u v r e]
    all_goals first | unfold num1 | unfold num2 | unfold num3 | unfold num4 | unfold num5 | unfold num6 | unfold num7
    all_goals
      simp only [value_add, value_scale, value1, value3, value5, value7, value9,
        value11, value13, value15, e, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow]
      ring

end
end T22.Packed.Bern
