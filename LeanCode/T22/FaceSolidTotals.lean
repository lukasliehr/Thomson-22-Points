import T22.FaceSolidCosts
import T22.FaceSolidLedger
import T22.FaceSolidOrder

namespace T22.Labelled.Seal.Solid
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option Elab.async false

theorem solid_balanced : ledger.balanced solid = true := by decide +kernel

theorem solid_symmetric : solid.Symmetric := by decide +kernel

end T22.Labelled.Seal.Solid
#print axioms T22.Labelled.Seal.Solid.solid_balanced
#print axioms T22.Labelled.Seal.Solid.solid_symmetric
