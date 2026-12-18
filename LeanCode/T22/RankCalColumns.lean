import T22.RankCalMonomials
import Mathlib.Tactic.FinCases

/-! Homogeneous power basis coefficients. Clearing by 1024·Q¹⁹ gives an
integer denominator and eight integer numerator columns. -/
noncomputable section
namespace T22.Price.Cal.Core
open Finset T22.Rank CAP.Wsos
set_option maxHeartbeats 4500000

abbrev Column := ℕ → ℤ

abbrev grid := T22.Price.Basis.grid
def common : ℤ := 1024 * grid^19

def mix (c : ℤ) (f : Column) : Column := fun j => c * f j
def plus (f g : Column) : Column := fun j => f j + g j

def den (a b : ℤ) := mix (1024 * grid^18) (mon1 a b)

def num (a b : ℤ) : ℕ → Column
  | 0 => mix common (mon0 a b)
  | 1 => (plus (mix (-2048*grid^18) (mon1 a b)) (mix (1024*grid^16) (mon3 a b)))
  | 2 => (plus (mix (-2048*grid^18) (mon1 a b)) (plus (mix (3072*grid^16) (mon3 a b)) (mix (-768*grid^14) (mon5 a b))))
  | 3 => (plus (mix (-2048*grid^18) (mon1 a b)) (plus (mix (6144*grid^16) (mon3 a b)) (plus (mix (-3840*grid^14) (mon5 a b)) (mix (640*grid^12) (mon7 a b)))))
  | 4 => (plus (mix (-2048*grid^18) (mon1 a b)) (plus (mix (10240*grid^16) (mon3 a b)) (plus (mix (-11520*grid^14) (mon5 a b)) (plus (mix (4480*grid^12) (mon7 a b)) (mix (-560*grid^10) (mon9 a b))))))
  | 5 => (plus (mix (-2048*grid^18) (mon1 a b)) (plus (mix (15360*grid^16) (mon3 a b)) (plus (mix (-26880*grid^14) (mon5 a b)) (plus (mix (17920*grid^12) (mon7 a b)) (plus (mix (-5040*grid^10) (mon9 a b)) (mix (504*grid^8) (mon11 a b)))))))
  | 6 => (plus (mix (-2048*grid^18) (mon1 a b)) (plus (mix (21504*grid^16) (mon3 a b)) (plus (mix (-53760*grid^14) (mon5 a b)) (plus (mix (53760*grid^12) (mon7 a b)) (plus (mix (-25200*grid^10) (mon9 a b)) (plus (mix (5544*grid^8) (mon11 a b)) (mix (-462*grid^6) (mon13 a b))))))))
  | 7 => (plus (mix (-2048*grid^18) (mon1 a b)) (plus (mix (28672*grid^16) (mon3 a b)) (plus (mix (-96768*grid^14) (mon5 a b)) (plus (mix (134400*grid^12) (mon7 a b)) (plus (mix (-92400*grid^10) (mon9 a b)) (plus (mix (33264*grid^8) (mon11 a b)) (plus (mix (-6006*grid^6) (mon13 a b)) (mix (429*grid^4) (mon15 a b)))))))))
  | _ => fun _ => 0

def ev (x y : ℝ) (f : Column) : ℝ := ∑ j : J, wt x y j * (f j : ℝ)

theorem ev_plus (x y : ℝ) (f g : Column) : ev x y (plus f g) = ev x y f + ev x y g := by
  simp only [ev, plus, Int.cast_add, mul_add, sum_add_distrib]

theorem ev_mix (x y : ℝ) (c : ℤ) (f : Column) :
    ev x y (mix c f) = c * ∑ j : J, wt x y j * (f j : ℝ) := by
  simp only [ev, mix, Int.cast_mul, mul_sum, mul_left_comm]

section
variable {a b : ℤ} {x y r : ℝ} (hs : x+y = 1) (hr : a*x+b*y = grid*r)
include hs

theorem ev_base (a b : ℤ) : ev x y (num a b 0) = common := by
  rw [num, ev_mix, mon0_eval, hs, pow_zero, one_pow, one_mul, mul_one]

include hr

theorem ev_den : ev x y (den a b) = common*r := by
  simp only [den, ev_mix, mon1_eval, hs, hr, common, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  ring

theorem ev_num (k : Fin 7) :
    ev x y (num a b (k.val+1)) = common * (-2*r*leg (k.val+1) (1-r^2/2)) := by
  fin_cases k <;> norm_num [num, ev_plus, ev_mix, mon1_eval, mon3_eval, mon5_eval,
    mon7_eval, mon9_eval, mon11_eval, mon13_eval, mon15_eval, hs, hr, leg, qV, qPair, Nat.factorial, common] <;> ring

end

