import T22.ChartFitH02Table
import T22.ChartFitTail
namespace T22.Price.Chart.Fit.Lift.H02
open Rank.Symbolic.Poly
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def expr := series (up 0) 10 2 0 1
theorem matched : check job.origin payload 1 expr = true := by decide +kernel
end T22.Price.Chart.Fit.Lift.H02
