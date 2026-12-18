import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0408

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph5972 : Cap.Closed (Census.weak.row 5972) :=
  Cap.done Cut0L0408.proved

theorem cutsG5972 : Cap.Window after_charts after_cuts 5972 6026 :=
  Cap.leaf cutsGraph5972 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG5972
