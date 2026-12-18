import T22.ParamForestLedger
import T22.PriceCut0B0088
import T22.PriceCut0B0092
import T22.PriceCut0B0096
import T22.PriceCut0B0100
import T22.PriceCut0B0104
import T22.PriceCut0B0108

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph411 : Cell.Closed (Census.weak.row 411) Cell.start :=
  Good.done (flag 13 18 (flag 4 10 (flag 10 16 Cut0L0089.proved Cut0L0090.proved) (flag 11 18 Cut0L0091.proved (flag 6 12 (flag 15 20 Cut0L0092.proved Cut0L0093.proved) (flag 11 12 (flag 4 5 Cut0L0094.proved (flag 15 20 Cut0L0095.proved Cut0L0096.proved)) (flag 15 20 Cut0L0097.proved (flag 6 7 Cut0L0098.proved Cut0L0099.proved)))))) (flag 11 12 (flag 15 20 Cut0L0100.proved (flag 11 18 Cut0L0101.proved (flag 4 5 Cut0L0102.proved (flag 6 12 Cut0L0103.proved Cut0L0104.proved)))) (flag 6 12 (flag 15 20 Cut0L0105.proved Cut0L0106.proved) (flag 15 20 Cut0L0107.proved (flag 6 7 Cut0L0108.proved (flag 11 18 Cut0L0109.proved Cut0L0110.proved))))))

theorem cutsG411 : Window after_charts after_cuts 411 413 :=
  leaf cutsGraph411 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG411
