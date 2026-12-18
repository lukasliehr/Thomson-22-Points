import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut2B0276
import T22.PriceCut2B0280
import T22.PriceCut2B0284
import T22.PriceCut2B0288
import T22.PriceCut2B0292
import T22.PriceCut2B0296
import T22.PriceCut2B0300
import T22.PriceCut2B0304
import T22.PriceCut2B0308
import T22.PriceCut2B0312
import T22.PriceCut2B0320
import T22.PriceCut2B0324
import T22.PriceCut2B0328
import T22.PriceCut2B0332
import T22.PriceCut2B0336
import T22.PriceCut2B0340
import T22.ParamFCase2_0344
import T22.PriceCut2B0344
import T22.PriceCut2B0348
import T22.PriceCut2B0352
import T22.PriceCut2B0356
import T22.PriceCut2B0360
import T22.PriceCut2B0364

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph14088 : Cap.Closed (Census.weak.row 14088) :=
  Cap.done (Cap.cut 11 12 3 (Cap.cut 13 19 3 (Cap.cut 11 19 2 (Cap.cut 19 21 3 (Cap.cut 6 13 2 Cut2L0276.proved Cut2L0278.proved) (Cap.cut 17 21 2 Cut2L0279.proved Cut2L0280.proved)) (Cap.cut 4 11 2 Cut2L0282.proved Cut2L0283.proved)) (Cap.cut 11 19 2 (Cap.cut 4 11 4 (Cap.cut 19 21 2 Cut2L0285.proved Cut2L0291.proved) (Cap.cut 0 4 3 (Cap.cut 19 21 2 Cut2L0294.proved Cut2L0296.proved) (Cap.cut 19 21 2 Cut2L0298.proved Cut2L0300.proved))) (Cap.cut 4 11 2 Cut2L0302.proved Cut2L0303.proved))) (Cap.cut 6 13 2 (Cap.cut 4 11 2 (Cap.cut 11 19 2 (Cap.cut 5 12 4 (Cap.cut 19 21 2 Cut2L0304.proved Cut2L0308.proved) (Cap.cut 1 6 4 Cut2L0310.proved Cut2L0312.proved)) Cut2L0314.proved) (Cap.cut 0 4 3 (Cap.cut 3 11 3 Cut2L0320.proved (Cap.cut 0 3 2 Cut2L0324.proved (Cap.cut 11 19 2 Cut2L0327.proved Cut2L0330.proved))) (Cap.cut 11 19 2 (Cap.cut 0 2 4 (Cap.cut 3 11 4 Cut2L0331.proved (Cap.cut 0 3 2 Cut2L0335.proved Cut2L0337.proved)) (Cap.cut 19 21 2 (Cap.cut 0 3 3 Cut2L0340.proved (Cap.cut 0 6 4 (Cap.cut 0 1 2 (Cap.prior FCase2_0344.proved) Cut2L0345.proved) Cut2L0347.proved)) (Cap.cut 17 21 4 Cut2L0349.proved Cut2L0353.proved))) Cut2L0357.proved))) (Cap.cut 4 11 3 Cut2L0360.proved (Cap.cut 13 19 3 Cut2L0362.proved Cut2L0364.proved))))

theorem slicesG14088 : Cap.Window after_deep after_slices 14088 15426 :=
  Cap.leaf slicesGraph14088 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG14088
