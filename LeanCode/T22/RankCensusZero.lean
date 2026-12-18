import T22.RankCensusZeroEnds
import T22.RankCensusZero20
import T22.RankCensusZero21

/-! Terminal lookup, charged links and the sparse last step now give
complete strict continuations for these original order-18 addresses. -/
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels

theorem zeroVisits : Strict.Visits 18 zero18.list :=
  Drill.step (by decide) zeroChecked18
    (Drill.step (by decide) zeroChecked19
      (Drill.step (by decide) zeroChecked20
        (Drill.next zeroChecked21 zeroTerminal)))

theorem zeroStrict (j : ℕ) (h : ZeroRoot j) :
    Restrict.Bounds 3 0 18 (edge (flat18.row j)) →
      JointLimit 3 18 (edge (flat18.row j)) → Strict.Tree 18 (flat18.row j) := by
  obtain ⟨k,hk,rfl⟩ := h
  rw [←zeroAddr_eq]
  exact zeroVisits _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)

end T22.Split.LowRank
#print axioms T22.Split.LowRank.zeroStrict
