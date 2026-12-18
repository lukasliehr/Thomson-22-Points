import T22.ParamForestLedger
import T22.PriceCut1B0476
import T22.PriceCut1B0480
import T22.PriceCut1B0484
import T22.PriceCut1B0488
import T22.PriceCut1B0492
import T22.PriceCut1B0496
import T22.PriceCut1B0500
import T22.PriceCut1B0504
import T22.PriceCut1B0508
import T22.PriceCut1B0512
import T22.PriceCut1B0516
import T22.PriceCut1B0520
import T22.PriceCut1B0524
import T22.PriceCut1B0528
import T22.PriceCut1B0532
import T22.PriceCut1B0536
import T22.PriceCut1B0540
import T22.PriceCut1B0544
import T22.PriceCut1B0548

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph6930 : Cell.Closed (Census.weak.row 6930) Cell.start :=
  Good.done (flag 13 14 (flag 8 15 (flag 4 12 (flag 12 20 Cut1L0479.proved (flag 12 19 (flag 3 9 Cut1L0480.proved Cut1L0481.proved) (flag 8 17 Cut1L0482.proved (flag 8 9 Cut1L0483.proved (flag 10 17 Cut1L0484.proved (flag 10 11 Cut1L0485.proved (flag 17 18 Cut1L0486.proved (flag 12 21 Cut1L0487.proved (flag 12 18 Cut1L0488.proved (flag 1 9 Cut1L0489.proved (flag 0 4 Cut1L0490.proved (flag 0 3 Cut1L0491.proved (flag 15 21 Cut1L0492.proved Cut1L0493.proved))))))))))))) (flag 12 20 Cut1L0494.proved (flag 12 19 (flag 3 9 Cut1L0495.proved Cut1L0496.proved) (flag 17 18 Cut1L0497.proved (flag 12 21 Cut1L0498.proved (flag 12 18 Cut1L0499.proved (flag 11 12 Cut1L0500.proved (flag 0 4 Cut1L0501.proved Cut1L0502.proved)))))))) (flag 12 20 Cut1L0503.proved (flag 12 19 (flag 3 9 (flag 4 12 Cut1L0504.proved Cut1L0505.proved) Cut1L0506.proved) (flag 17 18 (flag 8 17 Cut1L0507.proved (flag 12 21 Cut1L0508.proved Cut1L0509.proved)) (flag 12 18 Cut1L0510.proved (flag 12 21 (flag 4 12 Cut1L0511.proved Cut1L0512.proved) (flag 8 17 Cut1L0513.proved (flag 8 9 Cut1L0514.proved (flag 17 19 Cut1L0515.proved (flag 14 15 Cut1L0516.proved Cut1L0517.proved)))))))))) (flag 12 20 (flag 8 15 Cut1L0518.proved Cut1L0519.proved) (flag 12 19 (flag 8 15 (flag 12 21 Cut1L0520.proved (flag 8 17 Cut1L0521.proved Cut1L0522.proved)) (flag 12 21 Cut1L0523.proved (flag 17 18 Cut1L0524.proved Cut1L0525.proved))) (flag 17 18 (flag 8 15 (flag 12 21 Cut1L0526.proved (flag 8 17 Cut1L0527.proved (flag 3 4 Cut1L0528.proved Cut1L0529.proved))) (flag 12 21 Cut1L0530.proved (flag 14 15 Cut1L0531.proved (flag 3 4 Cut1L0532.proved Cut1L0533.proved)))) (flag 12 21 (flag 8 15 (flag 4 12 Cut1L0534.proved Cut1L0535.proved) (flag 14 15 Cut1L0536.proved Cut1L0537.proved)) (flag 12 18 Cut1L0538.proved (flag 8 15 (flag 8 17 Cut1L0539.proved (flag 1 9 Cut1L0540.proved (flag 17 19 Cut1L0541.proved (flag 0 4 Cut1L0542.proved (flag 3 4 Cut1L0543.proved (flag 10 11 Cut1L0544.proved Cut1L0545.proved)))))) (flag 8 17 Cut1L0546.proved (flag 8 9 Cut1L0547.proved (flag 17 19 Cut1L0548.proved Cut1L0549.proved))))))))))

theorem deepG6930 : Window after_cuts after_deep 6930 7038 :=
  leaf deepGraph6930 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG6930
