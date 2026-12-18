import T22.ParamForestLedger
import T22.PriceCut0B0240
import T22.PriceCut0B0244

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph2013 : Cell.Closed (Census.weak.row 2013) Cell.start :=
  Good.done (flag 18 21 Cut0L0243.proved Cut0L0244.proved)

theorem cutsG2013 : Window after_charts after_cuts 2013 2195 :=
  leaf cutsGraph2013 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG2013
