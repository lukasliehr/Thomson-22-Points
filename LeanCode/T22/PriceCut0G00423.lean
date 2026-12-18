import T22.ParamForestLedger
import T22.PriceCut0B0112
import T22.PriceCut0B0116

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph423 : Cell.Closed (Census.weak.row 423) Cell.start :=
  Good.done (flag 12 14 (flag 8 15 Cut0L0112.proved (flag 14 20 Cut0L0113.proved Cut0L0114.proved)) (flag 8 15 Cut0L0115.proved Cut0L0116.proved))

theorem cutsG423 : Window after_charts after_cuts 423 451 :=
  leaf cutsGraph423 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG423
