import T22.ParamForestLedger
import T22.PriceCut0B0216
import T22.PriceCut0B0220
import T22.PriceCut0B0224
import T22.PriceCut0B0228

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph1959 : Cell.Closed (Census.weak.row 1959) Cell.start :=
  Good.done (flag 1 8 (flag 4 12 (flag 2 11 Cut0L0219.proved (flag 12 18 Cut0L0220.proved Cut0L0221.proved)) (flag 2 11 (flag 1 2 Cut0L0222.proved Cut0L0223.proved) (flag 12 18 Cut0L0224.proved Cut0L0225.proved))) (flag 4 12 (flag 2 11 Cut0L0226.proved Cut0L0227.proved) (flag 12 18 Cut0L0228.proved Cut0L0229.proved)))

theorem cutsG1959 : Window after_charts after_cuts 1959 1962 :=
  leaf cutsGraph1959 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1959
