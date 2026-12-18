import T22.Split17Coverage
import T22.SplitLimit

/-! Optional stronger suffix when at most four vertices of the original
triangulation have valence four. The bound propagated to order k is 26-k.
This incorporates exactly one potential new vertex per contraction. -/
noncomputable section
namespace T22.Split
open Drawing Layers

def LaterFour := Suitable 17 flat17.list

theorem later_four (hc : LaterFour) (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (hdeg : ∀ i, T.degree i ≤ 8) (hf : T.fours ≤ 4)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  tighter priority17 (by decide) (by decide) hc T q elig stack hdeg hf bound

end T22.Split

#print axioms T22.Split.later_four
