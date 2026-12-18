import T22.FaceSolidData
import T22.RankSolidData

namespace T22.Labelled.Seal.Solid
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
set_option Elab.async false

theorem solid_costs : ∀ i : Label, solid.costs i = true := by decide +kernel

end T22.Labelled.Seal.Solid
#print axioms T22.Labelled.Seal.Solid.solid_costs
