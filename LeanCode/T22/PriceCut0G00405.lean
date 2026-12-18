import T22.ParamForestLedger
import T22.PriceCut0B0088

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph405 : Cell.Closed (Census.weak.row 405) Cell.start :=
  Good.done Cut0L0088.proved

theorem cutsG405 : Window after_charts after_cuts 405 411 :=
  leaf cutsGraph405 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG405
