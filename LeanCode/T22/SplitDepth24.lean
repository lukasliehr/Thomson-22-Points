import T22.SplitAdvance24
import T22.SplitMore

/-! The first 1,024 order-18 continuations have been discharged. -/
noncomputable section
namespace T22.Split
open Drawing Layers

def Work24Deep := Cursor 17 flat17 flat18 28556 1024 26542

theorem deep24 (hc : Work24Deep) (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 4)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  from_steps priority17 (by decide) (by decide)
    (gate_cursor through24 (by decide) closed_thousand hc) T q elig stack cap four bound

end T22.Split
#print axioms T22.Split.deep24
