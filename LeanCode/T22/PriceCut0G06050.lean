import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0436
import T22.PriceCut0B0440

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6050 : Cap.Closed (Census.weak.row 6050) :=
  Cap.done (Cap.flag 12 18 Cut0L0436.proved (Cap.flag 9 18 Cut0L0437.proved (Cap.flag 4 12 Cut0L0438.proved Cut0L0440.proved)))

theorem cutsG6050 : Cap.Window after_charts after_cuts 6050 6051 :=
  Cap.leaf cutsGraph6050 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6050
