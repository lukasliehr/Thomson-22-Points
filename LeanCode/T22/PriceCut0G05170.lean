import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0368
import T22.PriceCut0B0372

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph5170 : Cap.Closed (Census.weak.row 5170) :=
  Cap.done (Cap.flag 15 16 Cut0L0370.proved (Cap.flag 12 19 (Cap.prior Cut0L0372.proved) (Cap.prior Cut0L0373.proved)))

theorem cutsG5170 : Cap.Window after_charts after_cuts 5170 5184 :=
  Cap.leaf cutsGraph5170 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG5170
