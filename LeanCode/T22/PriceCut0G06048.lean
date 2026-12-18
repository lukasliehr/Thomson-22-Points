import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0424
import T22.PriceCut0B0428
import T22.PriceCut0B0432

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6048 : Cap.Closed (Census.weak.row 6048) :=
  Cap.done (Cap.flag 7 15 Cut0L0424.proved (Cap.flag 3 8 (Cap.flag 5 6 Cut0L0425.proved Cut0L0426.proved) (Cap.flag 15 21 (Cap.flag 5 6 Cut0L0428.proved Cut0L0429.proved) (Cap.flag 5 6 Cut0L0431.proved Cut0L0432.proved))))

theorem cutsG6048 : Cap.Window after_charts after_cuts 6048 6049 :=
  Cap.leaf cutsGraph6048 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6048
