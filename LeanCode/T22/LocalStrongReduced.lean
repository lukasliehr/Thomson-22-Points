import T22.LocalStrongClose
import T22.MomentExceptional
import T22.MomentAngleFit
import T22.RefStrongClose28
import T22.LocalAngleAccurate

/-! Split off the ordinary comparison and the unique four-point row.
The remaining signed tests use twelve fixed graphs. -/
namespace T22.Strong
noncomputable section
open Census Packed

def Signed : Prop :=
  ∀ i ∈ [0,3,10,11,14,26,32,33,41,45,53,54], ∀ Y,
    State Y (strong.row i) → Price.Compatible Y (strong.row i) →
    Full Y (strong.row i) → Bern.Nonedges Y (strong.row i) → Angles (strong.row i) Y →
    185.28753615 < energy Y

structure Remaining : Prop where
  signed : Signed
  solid : Moment.Solid.PolynomialIdentity

def Surfaces : Prop :=
  ∀ i, i < 62 → ∀ t, forest i = some t → t.Cubes (strong.row i)

theorem Remaining.inputs (h : Remaining) (tests : ∀ Y : Config, Drawing.Tests Y)
    (hc : Surfaces) : Inputs := by
  refine ⟨hc,?_⟩
  intro i hi Y hs hp hf hn ha
  by_cases i₂ : i = 2
  · subst i
    have hv := tests Y hs.minimal.1 (stationary_of_minimizes hs.minimal) hs.bound
    exact Moment.Solid.exceptional ⟨Moment.Theta.Symbolic.signed Model.accurate,h.solid⟩
      Y hs hp hf hn ha hv
  by_cases i₂₈ : i = 28
  · subst i
    exact Census.strong28 Y hs hp hf hn
  have hmem : i ∈ [0,3,10,11,14,26,32,33,41,45,53,54] := by
    simpa [pending,i₂,i₂₈] using hi
  exact h.signed i hmem Y hs hp hf hn ha

end
end T22.Strong
