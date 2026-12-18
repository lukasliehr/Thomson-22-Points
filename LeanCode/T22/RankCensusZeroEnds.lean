import T22.RankCensusZero18
import T22.RankCensusZero19
import T22.RankCensusZero22

/-! Prefix and terminal coverage for the twelve zero-four roots
in the remaining order-18 index set. -/
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels

theorem zeroTerminal : Joint.Visits 3 22 zero22.list :=
  fun g hg cap _ => .old (.old (Three.Visits.prior (Stars.Visits.prior zeroChecked22.finish)
    g hg cap.budget))

theorem zeroPrefix (h : Joint.Visits 3 20 zero20.list) :
    ∀ j, ZeroRoot j → Restrict.Bounds 3 0 18 (edge (flat18.row j)) →
      JointLimit 3 18 (edge (flat18.row j)) → Joint.Tree 3 18 (flat18.row j) := by
  intro j root
  obtain ⟨k,hk,rfl⟩ := root
  rw [← zeroAddr_eq]
  exact zeroChecked18.go (by decide) (zeroChecked19.next (by decide) h)
    k (Nat.zero_le _) hk

end T22.Split.LowRank
#print axioms T22.Split.LowRank.zeroPrefix
#print axioms T22.Split.LowRank.zeroTerminal
