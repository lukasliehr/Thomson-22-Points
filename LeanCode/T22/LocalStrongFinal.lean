import T22.LocalCubeAll
import T22.FaceSolid

/-! All 48 zonal rows and the two exceptional comparisons are
discharged. Only the twelve signed routes remain as a numerical input. -/
namespace T22.Strong
open Census
noncomputable section

theorem Signed.toInputs (h : Signed) (tests : ∀ Y : Config, Drawing.Tests Y) : Inputs := by
  refine ⟨Surface.surfaces,?_⟩
  intro i hi Y hs hp hf hn ha
  by_cases i₂ : i = 2
  · subst i
    have hv := tests Y hs.minimal.1 (stationary_of_minimizes hs.minimal) hs.bound
    exact Census.strong2 hs hp hf hn ha hv
  by_cases i₂₈ : i = 28
  · subst i
    exact Census.strong28 Y hs hp hf hn
  have hmem : i ∈ [0,3,10,11,14,26,32,33,41,45,53,54] := by
    simpa [pending,i₂,i₂₈] using hi
  exact h i hmem Y hs hp hf hn ha

end
end T22.Strong
#print axioms T22.Strong.Signed.toInputs
