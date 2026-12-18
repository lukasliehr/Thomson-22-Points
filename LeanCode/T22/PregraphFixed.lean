import T22.PregraphReady

/-! The angular constant is charged only to the forty mesh triangles.
All univariate and matrix data are shared with the frozen table. -/
noncomputable section
namespace T22.Pregraph
open DrawingCounts

def fixedRow : Row := {mesh12 with b := -529812278428456, constant := 67415253082161}
def fixed : Data := {rowPregraph with row := fixedRow}
theorem fixed_ready : fixed.Prepared :=
  ⟨preparedPregraph.mass, preparedPregraph.approx, preparedPregraph.deriv⟩

end T22.Pregraph
#print axioms T22.Pregraph.fixed_ready
