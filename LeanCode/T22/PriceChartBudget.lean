import T22.PriceChartJoin
import T22.ParamOuterRoute
import Mathlib.Analysis.Real.Pi.Bounds

/-! A direct chart reduces to one packed nonedge pass, the original
star convolution, a constant comparison and the triangle tensors. -/
noncomputable section
namespace T22.Price.Chart.Detail
open Real Finset Rank.Labels Strong CAP Replay
open Rank (Label)
open Nonedge (Input)
set_option maxHeartbeats 1300000

def rounded (x : ℤ) := 210828714*x + 2*|x|

def amount (d : Detail) :=
  Replay.amount d.input.base (matrix d.input.base) - Rank.total (fun i => rounded (d.α i))

def valid (q : ℕ) (d : Detail) (addr : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && Input.valid q d.input &&
  Speed.stars q d.input.base addr && decide (18528753615*2^56 < 100000000*d.amount)

theorem pi_cost (x : ℤ) : π * 2^26 * x ≤ (rounded x:ℝ) :=
  have h₁ : 210828714 ≤ π * 2^26 := by linarith only [Real.pi_gt_d20]
  have h₂ : π * 2^26 ≤ 210828715 := by linarith only [Real.pi_lt_d20]
  by
    simp only [rounded,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_abs]
    exact (le_total (x:ℝ) 0).elim
      (fun h => by linarith only [mul_le_mul_of_nonpos_right h₁ h,abs_nonneg (x:ℝ)])
      (fun h => by linarith only [mul_le_mul_of_nonneg_right h₂ h,le_abs_self (x:ℝ),abs_nonneg (x:ℝ)])

theorem amount_le (d : Detail) : (d.amount:ℝ) ≤ 2^56*d.plan.budget :=
  have hx := sum_le_sum (s := univ) fun i _ => pi_cost (d.α i)
  have ea : d.plan.α = (fun i => (d.α i:ℝ)/2^30) := rfl
  have es : d.plan.sheet = (record d.input.base).sheet := rfl
  by
    rw [amount,amount_eq,Rank.total_eq,Int.cast_sub,Int.cast_sum,Plan.budget,es,total_scaled,ea,← sum_div]
    rw [← mul_sum] at hx
    linarith only [hx]

variable {q : ℕ} {d : Detail} {addr : ℕ}

theorem stars (hq : q < 2^234) (h : Speed.stars q d.input.base addr = true) :
    StarCheck q d.plan.sheet :=
  let p := record d.input.base
  have hp : Positive p.sheet.prices :=
    by simp only [p,Record.sheet,record]; constructor <;> positivity
  have hh := Speed.ok hq h
  ⟨hp,fun i s hs =>
    (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr (hh i s hs))
      (show (0:ℝ) ≤ 2^30 by norm_num)).trans_eq (star_scaled p q i s).symm⟩

theorem accepted (h : valid q d addr = true) (v : AllShapes q d.plan) :
    Cell.Closed q Cell.start :=
  let ⟨s,f⟩ := Bool.and_eq_true_iff.mp h
  let ⟨p,t⟩ := Bool.and_eq_true_iff.mp s
  let ⟨m,r⟩ := Bool.and_eq_true_iff.mp p
  have ht : 18528753615*(2:ℝ)^56 < 100000000*d.amount := by
    exact_mod_cast (show 18528753615*2^56 < 100000000*d.amount from of_decide_eq_true f)
  close v
    (Input.outer r (fun i => d.α i / 2^30) (fun i j => d.β i j / 2^30) d.transfer)
    ⟨Input.points r,d.beta_pos⟩
    (stars ((Nat.blt_eq.mp m).trans_eq (Nat.one_shiftLeft _)) t)
    (by rw [ceiling]; linarith only [ht,amount_le d])

theorem finish (hc : Fit.Accurate) (h : valid q d addr = true) (v : d.Certified q) :
    Cell.Closed q Cell.start :=
  accepted h (shape_checks hc v)

end T22.Price.Chart.Detail
#print axioms T22.Price.Chart.Detail.finish
