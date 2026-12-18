import T22.ChartFitH10Table
import T22.ChartFitTail
namespace T22.Price.Chart.Fit.Lift.H10
open Rank.Symbolic.Poly
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def expr := series (up 1) 12 0 1 2
theorem matched : check job.origin payload 1 expr = true := by decide +kernel
theorem tail : (up 1).tail 12 = 0 := by decide +kernel
end T22.Price.Chart.Fit.Lift.H10
