import T22.SplitJointWindow
import T22.FaceCrownStage18
import T22.FaceCrownStage19
import T22.FaceCrownStage20
import T22.FaceCrownStage21
import T22.FaceCrownStage22

/-! The 5,516 rows at order eighteen with three vertices of degree
four that remain after the previously checked omissions. Every
surviving terminal is assigned to the scalar pool or checked directly. -/
noncomputable section
namespace T22.Split.Joint
open Layers Rank.Labels

theorem crown_complete : Visits 3 18 crown18.list :=
  have a : Visits 3 21 crown21.list := Mixed.next crownAll21 (build_leaf crownAll22)
  have b : Visits 3 20 crown20.list := Mixed.next crownAll20 a
  have c : Visits 3 19 crown19.list := Mixed.next crownAll19 b
  Mixed.next crownAll18 c

def Crown (j : ℕ) : Prop := ∃ k < 5516, crownPick k = j

theorem Crown.plan {j} (h : Crown j)
    (cap : Restrict.Bounds 3 0 18 (edge (flat18.row j)))
    (lim : JointLimit 3 18 (edge (flat18.row j))) : Tree 3 18 (flat18.row j) :=
  let ⟨k,hk,e⟩ := h
  have eq : crown18.row k = flat18.row j :=
    (show crown18.row k = dense18.row (crownPick k) from rfl).trans (by rw [dense18_eq,e])
  crown_complete _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,eq⟩) cap lim

end T22.Split.Joint
#print axioms T22.Split.Joint.Crown.plan
