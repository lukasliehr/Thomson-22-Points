import T22.RankRadialTest
import Mathlib.Tactic.FieldSimp

/-! Soundness for the exact radial pair and signed derivative estimates. -/
noncomputable section
namespace T22.Rank.Radial

namespace Row
variable (a : Row)

def weight (t : ℝ) := eval (2-2*t) a.s / a.d
def potential (t : ℝ) := eval (2-2*t) a.h / a.d
def derivative (t : ℝ) := eval (2-2*t) a.q / a.d
def tolerance := (a.err : ℝ) / a.d
def bound := (a.cap : ℝ) / a.d

theorem cost_eq (r : ℝ) :
    eval r a.cost = 2*a.d + (4-r^2) * eval (r^2) a.s - 2*r * eval (r^2) a.h := by
  simp [cost, plus_eq, eval, scale_eq, stretch_eq]
  ring

theorem lower_eq (r : ℝ) :
    eval r a.lower = a.d - r^3 * (eval (r^2) a.q - a.err) := by
  simp [lower, plus_eq, eval, scale_eq, stretch_eq]
  ring

theorem upper_eq (r : ℝ) :
    eval r a.upper = -(a.d : ℝ) + r^3 * (eval (r^2) a.q + a.err) := by
  simp [upper, plus_eq, eval, stretch_eq]
  ring

end Row

structure Valid (a : Row) (r t : ℝ) : Prop where
  cost : a.potential t ≤ r⁻¹ + a.weight t * (1 + t) * r⁻¹
  error : |a.derivative t - (r⁻¹)^3| ≤ a.tolerance
  amplitude : |a.weight t| ≤ a.bound

theorem sound {a : Row} {e : Bool} {r t : ℝ} (h : certified e a)
    (hr : goodChord e r) (he : r^2 = 2-2*t) : Valid a r t := by
  obtain ⟨p, hp⟩ := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hd, hh, hl, hu, hn, hp⟩ := hp
  have hd' : (0 : ℝ) < a.d := by exact_mod_cast hd
  have hr' := hr.1
  have c := (over_sound hh hr).trans_eq (a.cost_eq r)
  have l := (over_sound hl hr).trans_eq (a.lower_eq r)
  have u := (over_sound hu hr).trans_eq (a.upper_eq r)
  have n := overSq_sound hn hr
  have q := overSq_sound hp hr
  simp only [plus_eq, scale_eq, eval, Int.cast_neg, Int.cast_one, mul_zero, add_zero] at n q
  refine ⟨?_, ?_, ?_⟩
  · rw [Row.potential, Row.weight, ← he]
    field_simp
    linarith only [c, congrArg (fun x => x * eval (r^2) a.s) he]
  · rw [Row.derivative, Row.tolerance, ← he, abs_le]
    constructor <;> field_simp
    all_goals linarith only [l,u]
  · rw [Row.weight, Row.bound, ← he, abs_div, abs_of_pos hd']
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [n],by linarith only [q]⟩) hd'.le

end T22.Rank.Radial

