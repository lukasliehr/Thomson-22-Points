import T22.ParamForestLedger
import T22.PriceCut0B0116
import T22.PriceCut0B0120

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph888 : Cell.Closed (Census.weak.row 888) Cell.start :=
  Good.done (flag 7 14 Cut0L0119.proved (flag 6 7 Cut0L0120.proved (flag 5 14 Cut0L0121.proved Cut0L0122.proved)))

theorem cutsG888 : Window after_charts after_cuts 888 922 :=
  leaf cutsGraph888 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG888
