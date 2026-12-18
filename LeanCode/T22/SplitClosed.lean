import T22.SplitClosed21

/-! A full priority continuation of the first 512 order-18 rows.
In this range the order-21 parents have no eligible next split.
The search ends at an empty bank. -/
noncomputable section
namespace T22.Split
open Layers Rank.Labels

theorem closed_first :
    Advanceable 18 (takeRows flat18 512).list :=
  have h : Advanceable 22 early22.list :=
    fun _ hm => False.elim (by simp [Flat.list,early22] at hm)
  have d : Advanceable 21 early21.list := Quick.Slice.next allEarly21 (by decide) h
  have c : Advanceable 20 early20.list := Quick.Slice.next allEarly20 (by decide) d
  have b : Advanceable 19 early19.list := Quick.Slice.next allEarly19 (by decide) c
  have a : Advanceable 18 early18.list := Quick.Slice.next allEarly18 (by decide) b
  by simpa only [early18,dense18_eq] using a

end T22.Split
#print axioms T22.Split.closed_first

