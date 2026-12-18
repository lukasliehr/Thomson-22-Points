import T22.ParamForestLedger
import T22.PriceCut0B0148
import T22.PriceCut0B0152
import T22.PriceCut0B0156
import T22.PriceCut0B0160
import T22.PriceCut0B0164

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph942 : Cell.Closed (Census.weak.row 942) Cell.start :=
  Good.done (flag 11 19 (flag 5 13 (flag 7 17 Cut0L0151.proved Cut0L0152.proved) (flag 4 13 Cut0L0153.proved (flag 2 8 Cut0L0154.proved Cut0L0155.proved))) (flag 5 13 (flag 2 8 Cut0L0156.proved (flag 7 17 Cut0L0157.proved (flag 17 19 Cut0L0158.proved Cut0L0159.proved))) (flag 7 17 (flag 2 8 Cut0L0160.proved Cut0L0161.proved) (flag 4 13 Cut0L0162.proved (flag 12 13 Cut0L0163.proved Cut0L0164.proved)))))

theorem cutsG942 : Window after_charts after_cuts 942 1440 :=
  leaf cutsGraph942 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG942
