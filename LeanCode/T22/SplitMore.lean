import T22.SplitMore21

/-! The next 512 order-18 rows of the 399,540-row proposal.
Merge the two closed intervals by the semantically indexed theorem. -/
noncomputable section
namespace T22.Split
open Layers

theorem closed_thousand : Advanceable 18 (takeRows flat18 1024).list :=
  have h : Advanceable 22 late22.list :=
    fun _ hm => False.elim (by simp [Flat.list,late22] at hm)
  have d : Advanceable 21 late21.list := Quick.Slice.next allLate21 (by decide) h
  have c : Advanceable 20 late20.list := Quick.Slice.next allLate20 (by decide) d
  have b : Advanceable 19 late19.list := Quick.Slice.next allLate19 (by decide) c
  have s : Quick.Slice flat18 late19 18 512 1024 :=
    by simpa only [dense18_eq] using allLate18
  complete_prefix closed_first (fun j jl ju lim =>
    PlanStep.descend (by decide) _ (s j jl ju lim) b)

end T22.Split
#print axioms T22.Split.closed_thousand
