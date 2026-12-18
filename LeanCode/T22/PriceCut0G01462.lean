import T22.ParamForestLedger
import T22.PriceCut0B0172
import T22.PriceCut0B0176
import T22.PriceCut0B0180
import T22.PriceCut0B0184
import T22.PriceCut0B0188

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph1462 : Cell.Closed (Census.weak.row 1462) Cell.start :=
  Good.done (flag 7 13 (flag 11 12 (flag 19 21 Cut0L0172.proved (flag 10 11 Cut0L0173.proved (flag 7 15 Cut0L0174.proved Cut0L0175.proved))) (flag 19 21 (flag 1 5 (flag 15 21 Cut0L0176.proved Cut0L0177.proved) (flag 14 15 Cut0L0178.proved Cut0L0179.proved)) (flag 15 16 Cut0L0180.proved (flag 14 15 Cut0L0181.proved (flag 7 15 Cut0L0182.proved (flag 10 11 Cut0L0183.proved Cut0L0184.proved)))))) (flag 11 12 (flag 7 15 Cut0L0185.proved Cut0L0186.proved) (flag 19 21 Cut0L0187.proved (flag 14 15 Cut0L0188.proved Cut0L0189.proved))))

theorem cutsG1462 : Window after_charts after_cuts 1462 1535 :=
  leaf cutsGraph1462 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1462
