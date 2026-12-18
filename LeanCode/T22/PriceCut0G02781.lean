import T22.ParamForestLedger
import T22.PriceCut0B0252

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph2781 : Cell.Closed (Census.weak.row 2781) Cell.start :=
  Good.done Cut0L0252.proved

theorem cutsG2781 : Window after_charts after_cuts 2781 2852 :=
  leaf cutsGraph2781 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG2781
