import T22.LocalBoostSchur
import T22.Local

/-!
# Local rigidity from the reference-graph penalty

The Gram radius proved from the penalty is 0.056727. The force equations
and two certified quadratic lower supports imply local rigidity at this
radius. This argument avoids a separate tensor certificate on the larger
0.0749 ball.
-/
noncomputable section
namespace T22.Boost
open scoped RealInnerProductSpace

theorem local_rigidity {s : ℝ} {Y : Config} (hcrit : critical s)
    (hlo : s₀ < s) (hhi : s < s₀ + 1/10^104)
    (hx : admissible (P s)) (hy : admissible Y) (he : energy Y ≤ F s)
    (hg : (∑ i, ∑ j, (⟪Y i,Y j⟫ - ⟪P s i,P s j⟫)^2) ≤ 2*(56727/1000000:ℝ)^2) :
    congruent Y (P s) :=
  let ⟨Q,hg',hr⟩ := Local.alignment_close (Local.frame s) hg
  let d := Q ∘ Y - P s
  have heq : P s + d = Q ∘ Y := add_sub_cancel _ _
  have hcon : congruent (P s + d) Y := ⟨Q,Equiv.refl _,fun i => congrFun heq i⟩
  have hz := admissible_congruent hcon hy
  have hen : energy (P s + d) ≤ energy (P s) := (energy_congruent hcon).trans_le he
  have hd : d = 0 := aligned_zero (inside hlo hhi hx) hx hz
    (Local.stationary_P hcrit hx) hg' hr hen
  have hy' : Q ∘ Y = P s := sub_eq_zero.mp hd
  ⟨Q.symm,Equiv.refl _, fun i =>
    (Q.symm_apply_apply (Y i)).symm.trans (congrArg Q.symm (congrFun hy' i))⟩

/-- The only remaining reference-branch input is the labelled polynomial comparison. -/
theorem comparison_rigidity {s : ℝ} {Y : Config} (hcrit : critical s)
    (hlo : s₀ < s) (hhi : s < s₀ + 1/10^104)
    (hx : admissible (P s)) (hy : admissible Y) (he : energy Y ≤ F s)
    (hU : energy Y ≤ 185.28753615) (hcomp : Local.Comparison (P s) Y) :
    congruent Y (P s) :=
  local_rigidity hcrit hlo hhi hx hy he (Local.comparison_bound hx hy hcomp hU)

end T22.Boost
