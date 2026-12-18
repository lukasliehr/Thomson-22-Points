import T22.ParamForestLedger
import T22.PriceCut0B0164
import T22.PriceCut0B0168

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph1440 : Cell.Closed (Census.weak.row 1440) Cell.start :=
  Good.done (flag 1 6 (flag 10 11 Cut0L0165.proved Cut0L0166.proved) (flag 14 15 Cut0L0167.proved (flag 16 19 Cut0L0168.proved Cut0L0169.proved)))

theorem cutsG1440 : Window after_charts after_cuts 1440 1461 :=
  leaf cutsGraph1440 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1440
