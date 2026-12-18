import T22.ParamForestLedger
import T22.PriceCut0L0065
import T22.PriceCut0L0066
import T22.PriceCut0L0067
import T22.PriceCut0L0068
import T22.PriceCut0L0069
import T22.ParamFCase0_0070
import T22.PriceCut0L0071
import T22.PriceCut0L0072

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph337 : Cell.Closed (Census.weak.row 337) Cell.start :=
  Good.done (flag 2 8 Cut0L0065.proved (flag 11 18 (flag 1 5 Cut0L0066.proved (flag 15 19 Cut0L0067.proved (flag 11 20 Cut0L0068.proved Cut0L0069.proved))) (flag 15 19 FCase0_0070.proved (flag 11 19 Cut0L0071.proved Cut0L0072.proved))))

theorem cutsG337 : Window after_charts after_cuts 337 348 :=
  leaf cutsGraph337 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG337
