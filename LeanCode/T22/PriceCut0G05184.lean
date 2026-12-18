import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0372
import T22.PriceCut0B0376

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph5184 : Cap.Closed (Census.weak.row 5184) :=
  Cap.done (Cap.flag 5 6 Cut0L0374.proved (Cap.flag 13 19 (Cap.prior Cut0L0376.proved) (Cap.flag 15 20 (Cap.prior Cut0L0377.proved) (Cap.flag 18 21 (Cap.prior Cut0L0378.proved) Cut0L0379.proved))))

theorem cutsG5184 : Cap.Window after_charts after_cuts 5184 5844 :=
  Cap.leaf cutsGraph5184 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG5184
