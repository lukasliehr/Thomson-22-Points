import T22.ParamForestLedger
import T22.PriceCut2B0100
import T22.PriceCut2B0104
import T22.PriceCut2B0108
import T22.PriceCut2B0112
import T22.PriceCut2B0116
import T22.PriceCut2B0120
import T22.PriceCut2B0124
import T22.PriceCut2B0128
import T22.PriceCut2B0132
import T22.PriceCut2B0136
import T22.PriceCut2B0140
import T22.PriceCut2B0144

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph5995 : Cell.Closed (Census.weak.row 5995) Cell.start :=
  Good.done (cut 12 19 3 (cut 5 12 2 (cut 17 19 2 (cut 10 11 2 (cut 2 8 3 Cut2L0101.proved Cut2L0102.proved) (cut 1 2 3 (cut 2 10 2 Cut2L0103.proved Cut2L0104.proved) (cut 1 5 3 Cut2L0105.proved (cut 2 10 2 Cut2L0106.proved Cut2L0107.proved)))) (cut 8 17 2 (cut 14 16 2 Cut2L0108.proved Cut2L0109.proved) (cut 2 3 2 Cut2L0110.proved (cut 2 10 2 Cut2L0111.proved Cut2L0112.proved)))) (cut 17 19 2 (cut 2 8 2 (cut 6 14 2 Cut2L0113.proved Cut2L0114.proved) (cut 3 11 2 Cut2L0115.proved (cut 11 12 4 Cut2L0116.proved Cut2L0117.proved))) (cut 8 17 2 Cut2L0118.proved (cut 1 5 2 Cut2L0119.proved Cut2L0120.proved)))) (cut 2 8 3 (cut 0 2 3 (cut 2 3 3 (cut 2 9 3 Cut2L0121.proved Cut2L0122.proved) (cut 2 9 3 Cut2L0123.proved Cut2L0124.proved)) (cut 2 9 3 (cut 2 10 2 Cut2L0125.proved Cut2L0126.proved) (cut 2 3 2 Cut2L0127.proved Cut2L0128.proved))) (cut 17 19 2 (cut 8 17 3 (cut 2 10 2 (cut 1 2 3 Cut2L0129.proved (cut 2 3 2 Cut2L0130.proved Cut2L0131.proved)) (cut 2 3 2 Cut2L0132.proved Cut2L0133.proved)) (cut 2 10 2 (cut 1 2 3 (cut 2 3 3 Cut2L0134.proved Cut2L0135.proved) (cut 2 3 2 Cut2L0136.proved Cut2L0137.proved)) (cut 2 3 2 Cut2L0138.proved Cut2L0139.proved))) (cut 8 17 2 (cut 1 2 2 Cut2L0140.proved (cut 2 10 2 Cut2L0141.proved Cut2L0142.proved)) (cut 1 2 3 (cut 2 9 3 Cut2L0143.proved Cut2L0144.proved) (cut 1 5 2 Cut2L0145.proved Cut2L0146.proved))))))

theorem slicesG5995 : Window after_deep after_slices 5995 6601 :=
  leaf slicesGraph5995 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG5995
