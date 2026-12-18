import T22.ChartFitA10Table
import T22.ChartFitTail
namespace T22.Price.Chart.Fit.Lift.A10
open Rank.Symbolic.Poly
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def expr := series (inserted false) 12 0 1 2
theorem matched : check job.origin payload 1 expr = true := by decide +kernel
theorem tail : (inserted false).tail 12 = 25700397182 := by decide +kernel
end T22.Price.Chart.Fit.Lift.A10
