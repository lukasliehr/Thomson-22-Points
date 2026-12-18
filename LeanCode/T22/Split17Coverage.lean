import T22.SplitFocus
import T22.SplitReady17

/-! Only degree-bounded continuations of the verified order-17 layer
remain. The same cap is available after every inverse contraction. -/
noncomputable section
namespace T22.Split
open Drawing Layers

def Later := Sufficient 17 flat17.list

theorem later_coverage (hc : Later) (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (hdeg : ∀ i, T.degree i ≤ 8)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  focused priority17 (by decide) (by decide) hc T q elig stack hdeg bound

end T22.Split

#print axioms T22.Split.later_coverage
