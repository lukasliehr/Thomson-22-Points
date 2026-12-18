import T22.RankCensusOne18
import T22.RankCensusOne19
import T22.RankCensusOne20
import T22.RankCensusOne21
import T22.RankCensusOne22
import T22.SplitBlend
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels CAP CAP.Enum
set_option maxRecDepth 54000
set_option maxHeartbeats 60000000
theorem oneVisits : Strict.Visits 18 one18.list :=
  oneChecked18.next (oneChecked19.next (oneChecked20.next (oneChecked21.next
    (Strict.Visits.ofPrior (Joint.build_leaf oneChecked22)))))

theorem oneStrict (j : ℕ) (h : Filter18.Single j) :
    Restrict.Bounds 3 0 18 (edge (flat18.row j)) →
    JointLimit 3 18 (edge (flat18.row j)) → Strict.Tree 18 (flat18.row j) := by
  obtain ⟨k,hk,rfl⟩ := h
  rw [←oneAddr_eq]
  exact oneVisits _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)

end T22.Split.LowRank
#print axioms T22.Split.LowRank.oneStrict
