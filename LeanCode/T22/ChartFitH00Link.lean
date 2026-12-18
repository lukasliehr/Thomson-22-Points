import T22.ChartFitH00Table
import T22.ChartFitTail
namespace T22.Price.Chart.Fit.Lift.H00
open Rank.Symbolic.Poly
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def expr := series (up 0) 10 0 1 2
theorem matched : check job.origin payload 1 expr = true := by decide +kernel
theorem tail : (up 0).tail 10 = 3866958824 := by decide +kernel
end T22.Price.Chart.Fit.Lift.H00
