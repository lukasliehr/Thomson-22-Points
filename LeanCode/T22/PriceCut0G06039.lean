import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0412
import T22.PriceCut0B0416
import T22.PriceCut0B0420

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6039 : Cap.Closed (Census.weak.row 6039) :=
  Cap.done (Cap.flag 4 9 (Cap.flag 13 21 Cut0L0414.proved Cut0L0416.proved) (Cap.flag 13 21 Cut0L0418.proved Cut0L0420.proved))

theorem cutsG6039 : Cap.Window after_charts after_cuts 6039 6040 :=
  Cap.leaf cutsGraph6039 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6039
