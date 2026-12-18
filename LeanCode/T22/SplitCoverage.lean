import T22.SplitClosure
import T22.SplitLevel13

/-! The checked prefix reaches 14 vertices. The remaining input is
finite, with one starting point per checked representative. A leaf applies
the final filters including all 231 scalar entries, or supplies an exact
match in the stored survivor streams. -/
noncomputable section
namespace T22.Split
open Drawing Layers Rank.Labels

def Remaining := ∀ q ∈ table14.list, Verified 14 q

theorem done_at_22 {q : ℕ} (h : Verified 22 q) : Endpoints q := by
  cases h with
  | endRow e => exact e
  | grow hn => omega

theorem final_match {T : Atlas} {q g : ℕ} (elig : Eligible T q)
    (bound : Rank.Scalar.net q ≤ 0) (same : Same (edge g) (relation T))
    (ok : Verified 22 g) : Matches q :=
  let ⟨σ,p⟩ := same
  have h : Census.Iso q g σ :=
    fun i j => (p i j).trans (Bool.eq_iff_iff.mpr
      (relation_edge.trans (elig.encode (σ i) (σ j)).symm))
  let ⟨t,ht,τ,e⟩ := done_at_22 ok (survives elig bound h)
  ⟨t,ht,τ.trans σ,fun i j => (e i j).trans (h _ _)⟩

theorem coverage (hc : Remaining) (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,equiv,checked⟩ := traverse coverage14 hc (by decide) stack (by decide) le_rfl
  final_match elig bound equiv checked

theorem prefix_count : table14.list.length = 1357 := table14.length.trans (by decide +kernel)

end T22.Split

#print axioms T22.Split.coverage

