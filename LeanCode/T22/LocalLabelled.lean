import T22.LocalLabelledWitness
import T22.RefCenter
import T22.RefDomain
import T22.LocalBoost

/-! C05. Transfer the polynomial comparison to the candidate penalty and
the kernel-checked 22-point local ball. The pair and triple polynomials,
their nonnegative squares and remainder terms are explicit data. -/
noncomputable section
namespace T22.Labelled
open scoped RealInnerProductSpace
open Finset

def penaltyExtra (τ : Pair) (i j : Label) : Uni :=
  -((Polynomial.X - Polynomial.C (τ i j))^2) * Polynomial.C (1/4000 : ℝ)

theorem penalty_eval (Y : Config) (τ : Pair) (i j : Label) :
    extras (penaltyExtra τ) Y i j = -(⟪Y i,Y j⟫ - τ i j)^2 / 4000 := by
  simp [extras,penaltyExtra,div_eq_mul_inv]

theorem penalty_sum (Y : Config) (τ : Pair) (h : ∀ i j, τ i j = τ j i) :
    off (extras (penaltyExtra τ) Y) / 2 = -(Local.penalty Y τ / 4000) :=
  let f := fun i j => if i ≠ j then extras (penaltyExtra τ) Y i j else 0
  have hd : ∑ i, f i i = 0 := by simp [f]
  have hpair (i j : Label) : (if i < j then f i j + f j i else 0) =
      -2 * (if i < j then (⟪Y i,Y j⟫ - τ i j)^2 else 0) / 4000 :=
    if hi : i < j then by
      simp only [if_pos hi, f, if_pos hi.ne, if_pos hi.ne', penalty_eval, h j i,
        real_inner_comm (Y i) (Y j)]
      ring
    else by simp [hi]
  have he : off (extras (penaltyExtra τ) Y) = -2 * Local.penalty Y τ / 4000 :=
    calc
      _ = ∑ i, ∑ j, f i j := rfl
      _ = _ := by simp only [sum_diag_cross univ f, hd, zero_add, hpair, ← sum_div, ← mul_sum,
        Local.penalty]
  by rw [he]; ring

def Certified : Prop :=
  ∃ S : Sheet, S.Checks (penaltyExtra Reference.center) 185.287535345521810745 ∧
    ∀ Y, admissible Y → Reference.Domain Y → InBox S.I Y

theorem comparison_of_certified {s : ℝ} {Y : Config} (h : Certified)
    (hs : s ∈ Set.Icc s₀ (s₀+1/10^104)) (hy : admissible Y) (hd : Reference.Domain Y) :
    Local.Comparison (P s) Y :=
  let ⟨S, hc, hi⟩ := h
  ⟨Reference.center, Reference.center_bound hs, by
    simpa only [penalty_sum Y Reference.center Reference.center_comm, sub_eq_add_neg]
      using Sheet.bound_sound hc hy (hi _ hy hd)⟩

theorem rigidity_of_certified {s : ℝ} {Y : Config} (h : Certified) (hcrit : critical s)
    (hlo : s₀ < s) (hhi : s < s₀ + 1/10^104)
    (hx : admissible (P s)) (hy : admissible Y) (he : energy Y ≤ F s)
    (hU : energy Y ≤ 185.28753615) (hd : Reference.Domain Y) : congruent Y (P s) :=
  Boost.comparison_rigidity hcrit hlo hhi hx hy he hU
    (comparison_of_certified h ⟨hlo.le,hhi.le⟩ hy hd)

end T22.Labelled
