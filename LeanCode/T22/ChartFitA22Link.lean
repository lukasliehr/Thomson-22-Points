import T22.ChartFitA22Table
import T22.ChartFitTail
namespace T22.Price.Chart.Fit.Lift.A22
open Rank.Symbolic.Poly
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def expr := series (inserted true) 12 0 2 1
theorem matched : check job.origin payload 1 expr = true := by decide +kernel
end T22.Price.Chart.Fit.Lift.A22
