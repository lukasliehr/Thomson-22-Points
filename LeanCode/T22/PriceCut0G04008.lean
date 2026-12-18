import T22.ParamForestLedger
import T22.PriceCut0B0276
import T22.PriceCut0B0280

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph4008 : Cell.Closed (Census.weak.row 4008) Cell.start :=
  Good.done (flag 5 7 Cut0L0279.proved Cut0L0280.proved)

theorem cutsG4008 : Window after_charts after_cuts 4008 4013 :=
  leaf cutsGraph4008 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG4008
