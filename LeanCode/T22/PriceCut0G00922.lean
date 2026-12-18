import T22.ParamForestLedger
import T22.PriceCut0B0120
import T22.PriceCut0B0124
import T22.PriceCut0B0128
import T22.PriceCut0B0132
import T22.PriceCut0B0136
import T22.PriceCut0B0140
import T22.PriceCut0B0144
import T22.PriceCut0B0148

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph922 : Cell.Closed (Census.weak.row 922) Cell.start :=
  Good.done (flag 9 18 (flag 7 14 Cut0L0123.proved (flag 12 20 (flag 0 2 (flag 4 10 Cut0L0124.proved (flag 2 7 Cut0L0125.proved Cut0L0126.proved)) (flag 6 7 Cut0L0127.proved (flag 4 10 Cut0L0128.proved Cut0L0129.proved))) (flag 4 10 Cut0L0130.proved (flag 6 7 Cut0L0131.proved (flag 14 20 Cut0L0132.proved (flag 15 21 Cut0L0133.proved Cut0L0134.proved)))))) (flag 7 14 Cut0L0135.proved (flag 6 7 (flag 12 20 Cut0L0136.proved (flag 4 10 Cut0L0137.proved Cut0L0138.proved)) (flag 14 20 (flag 12 20 (flag 4 10 Cut0L0139.proved Cut0L0140.proved) (flag 4 10 Cut0L0141.proved (flag 18 21 Cut0L0142.proved Cut0L0143.proved))) (flag 4 10 Cut0L0144.proved (flag 18 21 Cut0L0145.proved (flag 15 21 Cut0L0146.proved (flag 7 15 Cut0L0147.proved Cut0L0148.proved))))))))

theorem cutsG922 : Window after_charts after_cuts 922 925 :=
  leaf cutsGraph922 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG922
