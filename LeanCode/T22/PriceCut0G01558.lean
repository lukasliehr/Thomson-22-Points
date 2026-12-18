import T22.ParamForestLedger
import T22.PriceCut0B0212

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph1558 : Cell.Closed (Census.weak.row 1558) Cell.start :=
  Good.done (flag 13 14 Cut0L0213.proved (flag 0 6 Cut0L0214.proved Cut0L0215.proved))

theorem cutsG1558 : Window after_charts after_cuts 1558 1607 :=
  leaf cutsGraph1558 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1558
