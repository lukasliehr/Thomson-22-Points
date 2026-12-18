import T22.ParamForestLedger
import T22.PriceCut0B0216

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph1607 : Cell.Closed (Census.weak.row 1607) Cell.start :=
  Good.done (flag 6 14 Cut0L0216.proved (flag 1 2 Cut0L0217.proved Cut0L0218.proved))

theorem cutsG1607 : Window after_charts after_cuts 1607 1959 :=
  leaf cutsGraph1607 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1607
