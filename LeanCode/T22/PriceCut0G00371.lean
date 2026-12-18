import T22.ParamForestLedger
import T22.PriceCut0B0084

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph371 : Cell.Closed (Census.weak.row 371) Cell.start :=
  Good.done Cut0L0087.proved

theorem cutsG371 : Window after_charts after_cuts 371 405 :=
  leaf cutsGraph371 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG371
