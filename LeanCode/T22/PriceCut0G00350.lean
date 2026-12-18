import T22.ParamForestLedger
import T22.PriceCut0L0074
import T22.PriceCut0L0075
import T22.PriceCut0L0076
import T22.PriceCut0L0077
import T22.PriceCut0L0078
import T22.PriceCut0L0079
import T22.PriceCut0L0080
import T22.PriceCut0L0081
import T22.PriceCut0L0082

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph350 : Cell.Closed (Census.weak.row 350) Cell.start :=
  Good.done (flag 5 14 (flag 2 3 (flag 16 20 Cut0L0074.proved Cut0L0075.proved) Cut0L0076.proved) (flag 4 12 (flag 2 3 (flag 6 7 Cut0L0077.proved Cut0L0078.proved) Cut0L0079.proved) (flag 4 5 Cut0L0080.proved (flag 12 14 Cut0L0081.proved Cut0L0082.proved))))

theorem cutsG350 : Window after_charts after_cuts 350 364 :=
  leaf cutsGraph350 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG350
