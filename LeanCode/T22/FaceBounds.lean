import T22.FaceCells

/-!
# Candidate Gram matrix on the full interval
The bound 0.73 ensures all squared chord lengths exceed 0.54.
The threshold 0.475 characterizes exactly the graph used for the exposed faces.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace T22.Face

set_option maxHeartbeats 3000000 in
theorem check_upper : ∀ i j : Label, i ≠ j → approx i j < 72940000 :=
  by decide +kernel

variable {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000))

include hs in
theorem inner_lt (i j : Fin 22) (hne : i ≠ j) : ⟪P s i,P s j⟫ < 0.73 :=
  have h₁ : (approx i j : ℝ) < 72940000 := by exact_mod_cast check_upper i j hne
  have h₂ := (abs_le.mp (dot_bound (cells hs) i j)).2
  by linarith only [h₁,h₂]

include hs in
theorem edge_iff (i j : Fin 22) (hne : i ≠ j) :
    edge i j = true ↔ 0.475 < ⟪P s i,P s j⟫ :=
  have hb := pair_bounds (cells hs) i j hne
  ⟨fun e => lt_trans (by norm_num) (hb.1 e).1,
   fun h => Bool.eq_true_of_not_eq_false fun e => by linarith only [h,hb.2 e]⟩

include hs in
theorem admissible_of_unit (hu : ∀ i, ‖P s i‖ = 1) : admissible (P s) :=
  ⟨fun i j he => Classical.byContradiction fun hne =>
    have h := inner_lt hs i j hne
    have eq : ⟪P s i,P s j⟫ = 1 := by simp [he,hu]
    by linarith only [h,eq],hu⟩

end T22.Face
