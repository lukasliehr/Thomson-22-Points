import T22.ParamForestLedger
import T22.PriceCut0B0116

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph451 : Cell.Closed (Census.weak.row 451) Cell.start :=
  Good.done (flag 14 15 Cut0L0117.proved Cut0L0118.proved)

theorem cutsG451 : Window after_charts after_cuts 451 888 :=
  leaf cutsGraph451 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG451
