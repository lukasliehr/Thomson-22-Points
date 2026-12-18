import T22.SplitThreePlan
import T22.SplitIntervals

/-! Reuse every prior successful old-plan closure while passing the
sharper degree-four budget to the remaining 17- and 18-vertex rows. -/
noncomputable section
namespace T22.Split.Three
open Layers Drawing Rank.Labels

structure Residual (stop lim size : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Layers.Budget (edge (flat17.row j)) 18 → Plan 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j →
    Layers.Budget (edge (flat18.row j)) 19 → Plan 18 (flat18.row j)

variable {stop lim size j : ℕ}

theorem Residual.at18 (h : Residual stop lim size)
    (ht : Stars.Slice degreeSkip noResults 18 0 size)
    (hi : j < lim) (cap : Layers.Budget (edge (flat18.row j)) 19) :
    Plan 18 (flat18.row j) := by
  have weak := cap.forget_one
  by_cases k : j < 2048
  · exact .old (closed_two _ (List.mem_map.mpr ⟨j,List.mem_range.mpr k,rfl⟩) weak)
  by_cases l : j < 2176
  · exact .old (nearby j (by omega) l weak)
  by_cases t : 3104 ≤ j ∧ j < 3136
  · exact .old (contest_win j t.1 t.2 weak)
  by_cases e : Discharged j
  · exact .old (.old ((discharged e weak).prune))
  by_cases d : Finished size j
  · exact .old (d.plan ht)
  exact h.output j (by omega) hi t e d cap

theorem Residual.targets (h : Residual stop lim size)
    (ht : Stars.Slice degreeSkip noResults 18 0 size) :
    Visits 18 (takeRows flat18 lim).list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ h.at18 ht (List.mem_range.mp hj)

theorem Residual.plan (h : Residual stop lim size)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (ht : Stars.Slice degreeSkip noResults 18 0 size) :
    Visits 17 flat17.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ if u : j < stop then
      fun b => Plan.go (by decide) _
        (Or.inl (PruneOpens.ofOpens (pg j (Nat.zero_le _) u b.1))) (h.targets ht)
    else h.input j (le_of_not_gt u) (List.mem_range.mp hj)

theorem Residual.cover (h : Residual stop lim size)
    (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (ht : Stars.Slice degreeSkip noResults 18 0 size)
    (T : Atlas) (q : ℕ) (elig : Eligible T q) (stack : Stack 22 (relation T))
    (cap : ∀ i, T.degree i ≤ 8) (three : T.fours ≤ 3) (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  from_visits priority17 (by decide) (by decide) (h.plan pg ht) T q elig stack cap three bound

end T22.Split.Three
#print axioms T22.Split.Three.Residual.cover
