import T22.ParamForestLedger
import T22.PriceCut0B0256
import T22.PriceCut0B0260

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph2990 : Cell.Closed (Census.weak.row 2990) Cell.start :=
  Good.done (flag 14 15 Cut0L0258.proved (flag 9 16 Cut0L0259.proved (flag 4 5 Cut0L0260.proved Cut0L0261.proved)))

theorem cutsG2990 : Window after_charts after_cuts 2990 4004 :=
  leaf cutsGraph2990 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG2990
