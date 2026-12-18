import T22.ParamForestLedger
import T22.PriceCut1B0308
import T22.PriceCut1B0312
import T22.PriceCut1B0316
import T22.PriceCut1B0320
import T22.PriceCut1B0324
import T22.PriceCut1B0328
import T22.PriceCut1B0332
import T22.PriceCut1B0336
import T22.PriceCut1B0340
import T22.PriceCut1B0344
import T22.PriceCut1B0348
import T22.PriceCut1B0352
import T22.PriceCut1B0356
import T22.PriceCut1B0360
import T22.PriceCut1B0364
import T22.PriceCut1B0368

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph6609 : Cell.Closed (Census.weak.row 6609) Cell.start :=
  Good.done (flag 10 20 (flag 8 17 (flag 4 12 Cut1L0309.proved Cut1L0310.proved) (flag 0 3 Cut1L0311.proved Cut1L0312.proved)) (flag 4 12 (flag 10 19 (flag 0 6 Cut1L0313.proved (flag 0 3 Cut1L0314.proved Cut1L0315.proved)) (flag 0 3 (flag 3 10 (flag 8 17 (flag 5 14 Cut1L0316.proved Cut1L0317.proved) (flag 17 21 Cut1L0318.proved (flag 0 6 Cut1L0319.proved Cut1L0320.proved))) (flag 8 17 (flag 10 18 Cut1L0321.proved Cut1L0322.proved) (flag 17 21 Cut1L0323.proved Cut1L0324.proved))) (flag 8 17 (flag 0 6 (flag 10 18 Cut1L0325.proved Cut1L0326.proved) (flag 10 18 Cut1L0327.proved (flag 6 7 Cut1L0328.proved (flag 10 12 Cut1L0329.proved (flag 4 5 Cut1L0330.proved Cut1L0331.proved))))) (flag 17 21 (flag 0 6 (flag 3 10 Cut1L0332.proved Cut1L0333.proved) (flag 10 18 Cut1L0334.proved (flag 10 12 Cut1L0335.proved (flag 4 5 Cut1L0336.proved Cut1L0337.proved)))) (flag 10 12 (flag 0 6 Cut1L0338.proved Cut1L0339.proved) (flag 0 6 (flag 4 5 Cut1L0340.proved Cut1L0341.proved) (flag 10 18 Cut1L0342.proved (flag 4 5 Cut1L0343.proved (flag 0 2 Cut1L0344.proved Cut1L0345.proved))))))))) (flag 10 19 (flag 0 6 Cut1L0346.proved (flag 0 3 Cut1L0347.proved Cut1L0348.proved)) (flag 0 3 (flag 10 12 (flag 8 17 Cut1L0349.proved Cut1L0350.proved) (flag 8 17 (flag 10 18 Cut1L0351.proved Cut1L0352.proved) (flag 17 21 Cut1L0353.proved Cut1L0354.proved))) (flag 10 12 (flag 17 21 (flag 0 6 Cut1L0355.proved Cut1L0356.proved) (flag 8 17 Cut1L0357.proved (flag 0 6 Cut1L0358.proved Cut1L0359.proved))) (flag 17 21 (flag 0 6 (flag 1 8 Cut1L0360.proved Cut1L0361.proved) (flag 4 5 Cut1L0362.proved (flag 6 16 Cut1L0363.proved Cut1L0364.proved))) (flag 8 17 (flag 0 6 Cut1L0365.proved (flag 10 18 Cut1L0366.proved Cut1L0367.proved)) (flag 0 6 Cut1L0368.proved (flag 4 5 Cut1L0369.proved Cut1L0370.proved)))))))))

theorem deepG6609 : Window after_cuts after_deep 6609 6752 :=
  leaf deepGraph6609 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG6609
