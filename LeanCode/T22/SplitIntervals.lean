import T22.SplitContest
import T22.SplitNearby

/-! In addition to the dense initial range, the 32-row interval
[3,104, 3,136) is fully closed through both terminal modes. -/
noncomputable section
namespace T22.Split
open Layers Rank.Labels

structure Intervals (stop lim size : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Layers.Budget (edge (flat17.row j)) 17 → Stars.Plan 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j →
    Layers.Budget (edge (flat18.row j)) 18 → Stars.Plan 18 (flat18.row j)

variable {stop lim size : ℕ}

theorem Intervals.join (h : Intervals stop lim size)
    (ht : Stars.Slice degreeSkip noResults 18 0 size) : Window stop lim :=
  have rest : Unseen stop lim size :=
    ⟨h.input,fun j lo hi prev other =>
      if u : j < 2176 then nearby j lo u
      else if v : 3104 ≤ j ∧ j < 3136 then contest_win j v.1 v.2
      else h.output j (le_of_not_gt u) hi v prev other⟩
  rest.join ht

end T22.Split
#print axioms T22.Split.Intervals.join
