import T22.ParamForestLedger
import T22.PriceCut0B0228
import T22.PriceCut0B0232
import T22.PriceCut0B0236
import T22.PriceCut0B0240

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph1962 : Cell.Closed (Census.weak.row 1962) Cell.start :=
  Good.done (flag 3 11 (flag 4 14 Cut0L0230.proved Cut0L0231.proved) (flag 4 14 (flag 6 7 Cut0L0232.proved (flag 3 13 Cut0L0233.proved (flag 3 12 Cut0L0234.proved Cut0L0235.proved))) (flag 0 3 Cut0L0236.proved (flag 3 12 Cut0L0237.proved (flag 3 13 Cut0L0238.proved (flag 2 9 Cut0L0239.proved (flag 10 18 Cut0L0240.proved (flag 3 4 Cut0L0241.proved Cut0L0242.proved))))))))

theorem cutsG1962 : Window after_charts after_cuts 1962 2013 :=
  leaf cutsGraph1962 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1962
