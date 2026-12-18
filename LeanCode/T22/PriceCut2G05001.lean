import T22.ParamForestLedger
import T22.PriceCut2B0064
import T22.PriceCut2B0068
import T22.PriceCut2B0072
import T22.PriceCut2B0076
import T22.PriceCut2B0080
import T22.PriceCut2B0084
import T22.PriceCut2B0088
import T22.PriceCut2B0092
import T22.PriceCut2B0096
import T22.PriceCut2B0100

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph5001 : Cell.Closed (Census.weak.row 5001) Cell.start :=
  Good.done (cut 1 7 3 (cut 1 2 2 (cut 7 16 3 (cut 7 8 2 Cut2L0065.proved (cut 2 10 2 Cut2L0066.proved Cut2L0067.proved)) (cut 7 8 2 (cut 12 19 2 Cut2L0068.proved Cut2L0069.proved) (cut 7 17 3 Cut2L0070.proved Cut2L0071.proved))) (cut 7 14 2 (cut 7 8 3 (cut 12 19 3 Cut2L0072.proved Cut2L0073.proved) (cut 12 19 3 Cut2L0074.proved (cut 10 19 3 Cut2L0075.proved Cut2L0076.proved))) Cut2L0077.proved)) (cut 12 19 3 (cut 18 19 2 (cut 7 8 3 Cut2L0078.proved Cut2L0079.proved) (cut 10 19 3 (cut 17 18 2 (cut 16 18 2 Cut2L0080.proved Cut2L0081.proved) (cut 2 10 2 Cut2L0082.proved Cut2L0083.proved)) (cut 19 20 2 (cut 7 8 3 Cut2L0084.proved Cut2L0085.proved) (cut 7 8 3 (cut 7 17 2 Cut2L0086.proved Cut2L0087.proved) (cut 7 17 2 Cut2L0088.proved Cut2L0089.proved))))) (cut 7 16 3 (cut 19 20 3 (cut 7 8 3 Cut2L0090.proved Cut2L0091.proved) (cut 17 18 2 (cut 18 19 2 Cut2L0092.proved (cut 10 19 2 Cut2L0093.proved Cut2L0094.proved)) (cut 7 17 2 Cut2L0095.proved Cut2L0096.proved))) (cut 7 8 2 (cut 17 18 3 Cut2L0097.proved Cut2L0098.proved) (cut 7 17 2 Cut2L0099.proved Cut2L0100.proved)))))

theorem slicesG5001 : Window after_deep after_slices 5001 5995 :=
  leaf slicesGraph5001 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG5001
