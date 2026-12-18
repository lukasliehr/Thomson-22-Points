import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0432

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6049 : Cap.Closed (Census.weak.row 6049) :=
  Cap.done Cut0L0434.proved

theorem cutsG6049 : Cap.Window after_charts after_cuts 6049 6050 :=
  Cap.leaf cutsGraph6049 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6049
