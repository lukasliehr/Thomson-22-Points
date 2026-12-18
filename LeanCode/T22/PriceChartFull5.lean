import T22.PriceChartGates
import T22.PriceChartSample5


noncomputable section
namespace T22.Price.Chart.Sample5
open Batch
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem span0 : Done rig (Census.weak.row 5) ticket 0 1 := prove (by decide +kernel)
private theorem span1 : Done rig (Census.weak.row 5) ticket 1 2 := prove (by decide +kernel)
private theorem span2 : Done rig (Census.weak.row 5) ticket 2 3 := prove (by decide +kernel)
private theorem span3 : Done rig (Census.weak.row 5) ticket 3 4 := prove (by decide +kernel)
private theorem span4 : Done rig (Census.weak.row 5) ticket 4 5 := prove (by decide +kernel)
private theorem span5 : Done rig (Census.weak.row 5) ticket 5 7 := prove (by decide +kernel)
private theorem span7 : Done rig (Census.weak.row 5) ticket 7 9 := prove (by decide +kernel)
private theorem span9 : Done rig (Census.weak.row 5) ticket 9 11 := prove (by decide +kernel)
private theorem span11 : Done rig (Census.weak.row 5) ticket 11 13 := prove (by decide +kernel)
private theorem span13 : Done rig (Census.weak.row 5) ticket 13 15 := prove (by decide +kernel)
private theorem span15 : Done rig (Census.weak.row 5) ticket 15 18 := prove (by decide +kernel)
private theorem span18 : Done rig (Census.weak.row 5) ticket 18 22 := prove (by decide +kernel)

theorem checked : Done rig (Census.weak.row 5) ticket 0 22 :=
  (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append span0 span1) span2) span3) span4) span5) span7) span9) span11) span13) span15) span18)
theorem final : Cell.Closed (Census.weak.row 5) Cell.start :=
  Batch.done paid checked
end T22.Price.Chart.Sample5
#print axioms T22.Price.Chart.Sample5.final
