import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0440
import T22.PriceCut0B0444
import T22.PriceCut0B0448

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6051 : Cap.Closed (Census.weak.row 6051) :=
  Cap.done (Cap.flag 5 14 Cut0L0442.proved (Cap.flag 16 17 Cut0L0444.proved (Cap.flag 0 4 (Cap.flag 9 17 Cut0L0445.proved Cut0L0446.proved) (Cap.flag 2 8 Cut0L0447.proved (Cap.flag 18 20 Cut0L0449.proved Cut0L0450.proved)))))

theorem cutsG6051 : Cap.Window after_charts after_cuts 6051 6053 :=
  Cap.leaf cutsGraph6051 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6051
