import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut2B0236
import T22.PriceCut2B0240
import T22.PriceCut2B0244
import T22.PriceCut2B0248
import T22.PriceCut2B0252
import T22.PriceCut2B0256
import T22.PriceCut2B0260
import T22.PriceCut2B0264
import T22.PriceCut2B0268
import T22.PriceCut2B0272

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph12261 : Cap.Closed (Census.weak.row 12261) :=
  Cap.done (Cap.cut 6 7 2 (Cap.cut 9 16 2 (Cap.cut 6 13 2 (Cap.cut 11 19 2 Cut2L0238.proved (Cap.cut 5 13 4 Cut2L0241.proved Cut2L0243.proved)) (Cap.cut 0 6 2 (Cap.cut 13 20 2 (Cap.prior Cut2L0245.proved) Cut2L0246.proved) (Cap.cut 13 19 3 (Cap.prior Cut2L0248.proved) Cut2L0249.proved))) (Cap.cut 9 10 3 Cut2L0251.proved Cut2L0253.proved)) (Cap.cut 9 16 2 (Cap.cut 6 13 2 (Cap.cut 0 6 3 (Cap.cut 11 19 2 Cut2L0255.proved Cut2L0257.proved) (Cap.cut 11 19 2 Cut2L0260.proved Cut2L0263.proved)) (Cap.cut 0 6 2 (Cap.cut 13 20 2 (Cap.prior Cut2L0266.proved) Cut2L0267.proved) Cut2L0269.proved)) (Cap.cut 9 10 2 Cut2L0272.proved (Cap.cut 3 9 2 (Cap.prior Cut2L0274.proved) (Cap.prior Cut2L0275.proved)))))

theorem slicesG12261 : Cap.Window after_deep after_slices 12261 14088 :=
  Cap.leaf slicesGraph12261 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG12261
