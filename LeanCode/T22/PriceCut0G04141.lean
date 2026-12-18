import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0304
import T22.PriceCut0B0308
import T22.PriceCut0B0312

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph4141 : Cap.Closed (Census.weak.row 4141) :=
  Cap.done (Cap.flag 1 5 (Cap.flag 13 20 (Cap.prior Cut0L0306.proved) (Cap.flag 14 20 (Cap.prior Cut0L0307.proved) Cut0L0308.proved)) (Cap.flag 19 20 (Cap.prior Cut0L0310.proved) (Cap.flag 13 20 (Cap.prior Cut0L0311.proved) Cut0L0312.proved)))

theorem cutsG4141 : Cap.Window after_charts after_cuts 4141 4997 :=
  Cap.leaf cutsGraph4141 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG4141
