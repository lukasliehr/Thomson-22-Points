import T22.ParamForestLedger
import T22.PriceCut0L0073

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph348 : Cell.Closed (Census.weak.row 348) Cell.start :=
  Good.done Cut0L0073.proved

theorem cutsG348 : Window after_charts after_cuts 348 350 :=
  leaf cutsGraph348 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG348
