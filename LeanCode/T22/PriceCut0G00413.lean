import T22.ParamForestLedger
import T22.PriceCut0B0108

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph413 : Cell.Closed (Census.weak.row 413) Cell.start :=
  Good.done Cut0L0111.proved

theorem cutsG413 : Window after_charts after_cuts 413 423 :=
  leaf cutsGraph413 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG413
