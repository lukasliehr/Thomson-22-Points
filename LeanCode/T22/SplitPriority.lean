import T22.SplitTail
import T22.SplitReady15

/-! The outstanding filtered closure begins at order 15. 
A preferred contraction always exists. The proof verifies the active
prefix, both endpoint orders, the graph6 labels and the exact degree cap. -/
noncomputable section
namespace T22.Split
open Drawing Layers

def Pending (D : ℕ) := ∀ q ∈ table15.list, Tail D 15 q

theorem priority_coverage {D : ℕ} (hc : Pending D) (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (hdeg : ∀ i, T.degree i ≤ D)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  finish priority15 (by decide) (by decide) hc T q elig stack hdeg bound

end T22.Split

#print axioms T22.Split.priority_coverage

