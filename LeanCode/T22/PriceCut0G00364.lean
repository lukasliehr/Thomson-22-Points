import T22.ParamForestLedger
import T22.PriceCut0L0083
import T22.PriceCut0B0084

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph364 : Cell.Closed (Census.weak.row 364) Cell.start :=
  Good.done (flag 4 11 (flag 6 13 Cut0L0083.proved Cut0L0084.proved) (flag 11 18 Cut0L0085.proved Cut0L0086.proved))

theorem cutsG364 : Window after_charts after_cuts 364 371 :=
  leaf cutsGraph364 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG364
