import T22.ChartFitA01Table
import T22.ChartFitTail
namespace T22.Price.Chart.Fit.Lift.A01
open Rank.Symbolic.Poly
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def expr := series (mainAngle) 9 1 2 0
theorem matched : check job.origin payload 1 expr = true := by decide +kernel
end T22.Price.Chart.Fit.Lift.A01
