import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0420

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6040 : Cap.Closed (Census.weak.row 6040) :=
  Cap.done Cut0L0422.proved

theorem cutsG6040 : Cap.Window after_charts after_cuts 6040 6048 :=
  Cap.leaf cutsGraph6040 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6040
