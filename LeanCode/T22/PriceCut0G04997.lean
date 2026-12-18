import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0312

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph4997 : Cap.Closed (Census.weak.row 4997) :=
  Cap.done (Cap.flag 6 12 (Cap.prior Cut0L0314.proved) Cut0L0315.proved)

theorem cutsG4997 : Cap.Window after_charts after_cuts 4997 5025 :=
  Cap.leaf cutsGraph4997 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG4997
