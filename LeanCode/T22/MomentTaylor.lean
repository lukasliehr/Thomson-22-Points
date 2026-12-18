import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Degree 99 Coulomb minorant from §7.1. A telescoping derivative
avoids formal differentiation to order 100. This works for every odd
truncation and includes both interval endpoints. -/
noncomputable section
namespace T22.Moment

def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff n * (2*n+1) / (2*n+2)

def partialSum : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => partialSum n x + coeff (n+1) * x^(n+1)

def diff : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => diff n x + coeff (n+1) * ((↑(n+1):ℝ) * x^n)

theorem coeff_pos : ∀ n, 0 < coeff n
  | 0 => zero_lt_one
  | n+1 => div_pos (mul_pos (coeff_pos n) (by positivity)) (by positivity)

theorem diff_correct (x : ℝ) : ∀ n, HasDerivAt (partialSum n) (diff n x) x
  | 0 => hasDerivAt_const x 1
  | n+1 =>
    have h := (diff_correct x n).fun_add
      (((hasDerivAt_id' x).fun_pow (n+1)).const_mul (coeff (n+1)))
    by simpa only [diff,Nat.add_sub_cancel,mul_one] using! h

theorem coeff_step (n : ℕ) : (2*(n:ℝ)+2) * coeff (n+1) = (2*n+1)*coeff n :=
  calc
    _ = coeff n * (2*n+1) := mul_div_cancel₀ _ (by positivity)
    _ = _ := mul_comm _ _

theorem telescope (x : ℝ) : ∀ n, 2*(1-x)*diff n x - partialSum n x =
    -(2*(n:ℝ)+1)*coeff n*x^n
  | 0 => by norm_num [partialSum,coeff,diff]
  | n+1 =>
    have h : 2*(1-x)*diff n x - partialSum n x =
        -(2*(n:ℝ)+1)*coeff n*x^n := telescope x n
    by
      simp only [diff,partialSum,pow_succ,Nat.cast_add,Nat.cast_one]
      linear_combination h + x^n * coeff_step n

def weighted (n : ℕ) (x : ℝ) := Real.sqrt (1-x) * partialSum n x

def slope (n : ℕ) (x : ℝ) :=
  -(2*(n:ℝ)+1)*coeff n*x^n / (2*Real.sqrt (1-x))

theorem weighted_deriv (n : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (weighted n) (slope n x) x :=
  have hp := sub_pos.mpr hx
  have h := (((hasDerivAt_id' x).const_sub 1).sqrt hp.ne').fun_mul (diff_correct x n)
  h.congr_deriv ((eq_div_iff (by positivity : 2 * Real.sqrt (1-x) ≠ 0)).mpr
    (calc
      _ = 2 * (1-x) * diff n x - partialSum n x := by
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
        linear_combination 2 * diff n x * Real.sq_sqrt hp.le
      _ = _ := telescope x n))

theorem partial_zero : ∀ m, partialSum m 0 = 1
    | 0 => rfl
    | m+1 => by simp [partialSum,partial_zero m]

theorem weighted_zero (n : ℕ) : weighted n 0 = 1 := by simp [weighted,partial_zero]

theorem weighted_le {n : ℕ} (hn : Odd n) {x : ℝ} (hx : x < 1) : weighted n x ≤ 1 :=
  have hc := coeff_pos n
  have nonneg (y : ℝ) (h : y ∈ interior (Set.Iic (0:ℝ))) : 0 ≤ slope n y :=
    have hy := Set.mem_Iic.mp (interior_subset h)
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hc.le)
      (hn.pow_nonpos hy)) (by positivity)
  have nonpos (y : ℝ) (h : y ∈ interior (Set.Ico (0:ℝ) 1)) : slope n y ≤ 0 :=
    have hy := (Set.mem_Ico.mp (interior_subset h)).1
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hc.le)
      (pow_nonneg hy _)) (by positivity)
  have d (y : ℝ) (h : y ∈ Set.Iic (0:ℝ)) :=
    weighted_deriv n (lt_of_le_of_lt h zero_lt_one)
  have e (y : ℝ) (h : y ∈ Set.Ico (0:ℝ) 1) := weighted_deriv n h.2
  (le_total x 0).elim
    (fun h => ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
      (fun y p => (d y p).continuousAt.continuousWithinAt)
      (fun y p => (d y (interior_subset p)).hasDerivWithinAt) nonneg)
        h (Set.mem_Iic.mpr le_rfl) h).trans_eq (weighted_zero n))
    (fun h => ((antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
      (fun y p => (e y p).continuousAt.continuousWithinAt)
      (fun y p => (e y (interior_subset p)).hasDerivWithinAt) nonpos)
        ⟨le_rfl,zero_lt_one⟩ ⟨h,hx⟩ h).trans_eq (weighted_zero n))

theorem series_lower {n : ℕ} (hn : Odd n) {x : ℝ} (hx : x < 1) :
    partialSum n x ≤ (Real.sqrt (1-x))⁻¹ :=
  have h := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  le_of_mul_le_mul_left ((weighted_le hn hx).trans_eq (mul_inv_cancel₀ h.ne').symm) h

structure Box where
  lo : ℝ
  hi : ℝ
  c : ℝ
  nonempty : lo < hi
  above : hi < 1
  positive : 0 ≤ c
  rounded : (2 - lo - hi) * c^2 ≤ 1

namespace Box
variable (b : Box)

def norm (t : ℝ) := (2*t-b.hi-b.lo)/(b.hi-b.lo)
def ratio := (b.hi-b.lo)/(2-b.lo-b.hi)
def axis (t : ℝ) := b.ratio * b.norm t

theorem base_pos : 0 < 2-b.lo-b.hi :=
  by linarith only [b.nonempty,b.above]

theorem norm_le {t : ℝ} (h : t ∈ Set.Icc b.lo b.hi) : |b.norm t| ≤ 1 :=
  have hp := sub_pos.mpr b.nonempty
  abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith [h.1]),
    (div_le_iff₀ hp).mpr (by linarith [h.2])⟩

theorem ratio_pos : 0 < b.ratio :=
  div_pos (sub_pos.mpr b.nonempty) b.base_pos

theorem axis_lt {t : ℝ} (h : t ∈ Set.Icc b.lo b.hi) : b.axis t < 1 :=
  have a := (abs_le.mp (b.norm_le h)).2
  (mul_le_of_le_one_right b.ratio_pos.le a).trans_lt
    ((div_lt_iff₀ b.base_pos).mpr (by linarith only [b.above]))

theorem factor (t : ℝ) : 2 - 2*t = (2-b.lo-b.hi) * (1 - b.axis t) :=
  have hp := b.base_pos
  have hq := sub_pos.mpr b.nonempty
  by
    simp only [axis,ratio,norm]
    field_simp
    ring

theorem constant_le : b.c ≤ (Real.sqrt (2-b.lo-b.hi))⁻¹ :=
  have h := Real.sqrt_pos.mpr b.base_pos
  le_of_mul_le_mul_left (le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt b.base_pos.le, mul_inv_cancel₀ h.ne', one_pow]
    exact b.rounded) (by positivity)) h

theorem minorant {t : ℝ} (h : t ∈ Set.Icc b.lo b.hi) :
    b.c * partialSum 99 (b.axis t) ≤ (Real.sqrt (2-2*t))⁻¹ :=
  calc
    _ ≤ b.c * (Real.sqrt (1-b.axis t))⁻¹ := mul_le_mul_of_nonneg_left
      (series_lower (by decide : Odd 99) (b.axis_lt h)) b.positive
    _ ≤ (Real.sqrt (2-b.lo-b.hi))⁻¹ * (Real.sqrt (1-b.axis t))⁻¹ :=
      mul_le_mul_of_nonneg_right b.constant_le (by positivity)
    _ = _ := by rw [b.factor t, Real.sqrt_mul b.base_pos.le, mul_inv]

end Box
end T22.Moment
