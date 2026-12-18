import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0404

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph5890 : Cap.Closed (Census.weak.row 5890) :=
  Cap.done Cut0L0406.proved

theorem cutsG5890 : Cap.Window after_charts after_cuts 5890 5972 :=
  Cap.leaf cutsGraph5890 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG5890
