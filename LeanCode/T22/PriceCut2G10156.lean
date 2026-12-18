import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut2B0204
import T22.PriceCut2B0208
import T22.PriceCut2B0212
import T22.PriceCut2B0216
import T22.PriceCut2B0220
import T22.PriceCut2B0224
import T22.PriceCut2B0228
import T22.PriceCut2B0232
import T22.PriceCut2B0236

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph10156 : Cap.Closed (Census.weak.row 10156) :=
  Cap.done (Cap.cut 2 3 2 (Cap.cut 1 2 2 (Cap.cut 10 18 3 (Cap.cut 3 10 3 (Cap.prior Cut2L0206.proved) Cut2L0207.proved) (Cap.cut 3 10 2 Cut2L0209.proved Cut2L0211.proved)) (Cap.cut 7 9 2 (Cap.cut 3 10 2 Cut2L0213.proved (Cap.cut 10 18 2 (Cap.prior Cut2L0215.proved) Cut2L0216.proved)) (Cap.cut 3 10 2 (Cap.prior Cut2L0218.proved) (Cap.prior Cut2L0219.proved)))) (Cap.cut 3 10 2 (Cap.cut 13 15 2 (Cap.cut 18 21 2 (Cap.cut 3 11 4 Cut2L0220.proved Cut2L0222.proved) Cut2L0224.proved) Cut2L0229.proved) (Cap.cut 10 18 2 (Cap.cut 18 21 2 (Cap.prior Cut2L0232.proved) (Cap.prior Cut2L0233.proved)) (Cap.cut 18 21 2 Cut2L0234.proved Cut2L0236.proved))))

theorem slicesG10156 : Cap.Window after_deep after_slices 10156 12261 :=
  Cap.leaf slicesGraph10156 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG10156
