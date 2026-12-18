import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut2B0364
import T22.PriceCut2R0371
import T22.PriceCut2R0383
import T22.PriceCut2R0395
import T22.PriceCut2R0414
import T22.PriceCut2R0433
import T22.PriceCut2R0453
import T22.PriceCut2R0470
import T22.PriceCut2R0483
import T22.PriceCut2R0500
import T22.PriceCut2R0520
import T22.PriceCut2R0534
import T22.PriceCut2R0546
import T22.PriceCut2R0565
import T22.PriceCut2R0582
import T22.PriceCut2R0596
import T22.PriceCut2R0616
import T22.PriceCut2R0630
import T22.PriceCut2R0640
import T22.PriceCut2R0653
import T22.PriceCut2R0664


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph15426 : Cap.Closed (Census.weak.row 15426) :=
  Cap.done (Cap.cut 0 2 2 (Cap.cut 10 19 2 (Cap.cut 5 13 2 (Cap.cut 11 12 3 Cut2L0366.proved (Cap.cut 19 21 3 Cut2L0371.proved (Cap.cut 11 19 3 Cut2L0373.proved Cut2L0374.proved))) Cut2L0376.proved) (Cap.cut 11 12 2 (Cap.cut 19 21 2 Cut2L0379.proved Cut2L0381.proved) (Cap.cut 19 21 2 (Cap.cut 17 19 3 Cut2L0383.proved (Cap.cut 10 11 3 Cut2L0386.proved Cut2L0387.proved)) (Cap.cut 17 19 2 Cut2L0389.proved (Cap.cut 11 19 3 Cut2L0391.proved Cut2L0392.proved))))) (Cap.cut 5 13 2 (Cap.cut 0 5 2 (Cap.cut 10 19 3 (Cap.cut 19 21 3 Cut2L0395.proved Cut2L0397.proved) (Cap.cut 19 21 2 Cut2L0400.proved Cut2L0402.proved)) (Cap.cut 10 19 2 (Cap.cut 11 12 3 Cut2L0404.proved Cut2L0408.proved) (Cap.cut 19 21 2 (Cap.cut 17 19 3 Cut2L0414.proved Cut2L0416.proved) (Cap.cut 17 19 2 Cut2L0420.proved Cut2L0422.proved)))) (Cap.cut 0 5 2 Cut2L0426.proved Cut2L0429.proved)))

theorem slicesG15426 : Cap.Window after_deep after_slices 15426 15588 :=
  Cap.leaf slicesGraph15426 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG15426

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph15588 : Cap.Closed (Census.weak.row 15588) :=
  Cap.done (Cap.cut 11 12 3 (Cap.cut 10 18 2 (Cap.cut 8 9 4 Cut2L0433.proved Cut2L0436.proved) Cut2L0438.proved) (Cap.cut 10 18 2 (Cap.cut 12 20 4 Cut2L0441.proved (Cap.cut 20 21 3 Cut2L0446.proved (Cap.cut 8 9 4 Cut2L0450.proved Cut2L0453.proved))) (Cap.cut 12 20 4 Cut2L0455.proved Cut2L0459.proved)))

theorem slicesG15588 : Cap.Window after_deep after_slices 15588 15593 :=
  Cap.leaf slicesGraph15588 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG15588

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph15593 : Cap.Closed (Census.weak.row 15593) :=
  Cap.done (Cap.cut 4 13 2 (Cap.cut 5 13 2 (Cap.cut 0 6 3 Cut2L0463.proved (Cap.cut 19 20 3 Cut2L0466.proved Cut2L0468.proved)) (Cap.cut 19 20 2 Cut2L0470.proved (Cap.cut 13 15 2 (Cap.cut 16 20 2 Cut2L0474.proved Cut2L0475.proved) (Cap.cut 16 20 2 Cut2L0477.proved Cut2L0479.proved)))) (Cap.cut 19 20 3 (Cap.cut 5 13 3 (Cap.cut 16 20 4 (Cap.cut 1 7 2 (Cap.cut 5 6 3 Cut2L0481.proved Cut2L0483.proved) (Cap.cut 0 6 4 Cut2L0485.proved Cut2L0489.proved)) (Cap.cut 1 7 2 (Cap.cut 5 6 3 Cut2L0493.proved Cut2L0495.proved) Cut2L0497.proved)) (Cap.cut 13 20 3 (Cap.cut 16 20 4 (Cap.cut 0 6 3 Cut2L0500.proved Cut2L0502.proved) Cut2L0505.proved) (Cap.cut 0 6 4 (Cap.cut 5 6 2 Cut2L0509.proved Cut2L0515.proved) (Cap.cut 16 20 3 Cut2L0518.proved Cut2L0520.proved)))) (Cap.cut 13 15 2 (Cap.cut 16 20 3 (Cap.cut 11 18 2 (Cap.cut 13 20 4 (Cap.cut 0 6 4 Cut2L0522.proved Cut2L0524.proved) Cut2L0526.proved) Cut2L0529.proved) (Cap.cut 13 20 2 Cut2L0532.proved (Cap.cut 0 6 3 Cut2L0534.proved Cut2L0536.proved))) (Cap.cut 5 13 2 (Cap.cut 11 18 2 Cut2L0538.proved Cut2L0540.proved) (Cap.cut 13 20 3 Cut2L0541.proved Cut2L0543.proved)))))

theorem slicesG15593 : Cap.Window after_deep after_slices 15593 15613 :=
  Cap.leaf slicesGraph15593 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG15593

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph15613 : Cap.Closed (Census.weak.row 15613) :=
  Cap.done (Cap.cut 0 6 2 (Cap.cut 6 15 3 (Cap.cut 2 8 3 (Cap.cut 2 3 3 (Cap.cut 2 9 3 Cut2L0546.proved (Cap.cut 11 17 4 Cut2L0551.proved Cut2L0554.proved)) (Cap.cut 2 9 2 Cut2L0557.proved (Cap.cut 9 11 2 Cut2L0561.proved Cut2L0563.proved))) (Cap.cut 12 18 2 (Cap.cut 11 17 3 (Cap.cut 9 11 3 (Cap.cut 3 11 2 Cut2L0565.proved Cut2L0568.proved) (Cap.cut 12 13 2 Cut2L0569.proved Cut2L0571.proved)) (Cap.cut 12 13 2 (Cap.cut 9 11 2 Cut2L0572.proved (Cap.cut 18 20 2 Cut2L0577.proved Cut2L0582.proved)) Cut2L0583.proved)) (Cap.cut 2 3 2 (Cap.cut 3 11 2 (Cap.cut 11 17 4 (Cap.cut 9 11 2 Cut2L0585.proved Cut2L0586.proved) (Cap.cut 9 11 2 Cut2L0590.proved Cut2L0592.proved)) Cut2L0596.proved) (Cap.cut 2 9 3 Cut2L0599.proved (Cap.cut 11 17 4 Cut2L0605.proved Cut2L0607.proved))))) (Cap.cut 11 17 3 (Cap.cut 9 11 2 Cut2L0609.proved (Cap.cut 15 16 3 Cut2L0612.proved Cut2L0616.proved)) (Cap.cut 15 16 3 (Cap.cut 12 18 2 (Cap.cut 12 13 2 Cut2L0621.proved Cut2L0623.proved) Cut2L0624.proved) (Cap.cut 12 18 2 (Cap.cut 12 13 2 Cut2L0626.proved Cut2L0629.proved) (Cap.cut 2 3 2 Cut2L0630.proved Cut2L0632.proved))))) (Cap.cut 0 4 3 (Cap.cut 2 3 2 (Cap.cut 6 15 2 (Cap.cut 0 2 3 Cut2L0634.proved (Cap.cut 2 8 2 Cut2L0635.proved Cut2L0636.proved)) Cut2L0638.proved) (Cap.cut 2 8 2 Cut2L0640.proved (Cap.cut 0 2 4 (Cap.cut 12 18 2 Cut2L0642.proved Cut2L0644.proved) (Cap.cut 2 9 2 Cut2L0645.proved Cut2L0647.proved)))) (Cap.cut 0 2 3 (Cap.cut 6 15 2 Cut2L0649.proved Cut2L0653.proved) (Cap.cut 2 8 3 (Cap.cut 0 3 3 Cut2L0655.proved (Cap.cut 6 15 2 Cut2L0657.proved Cut2L0659.proved)) (Cap.cut 0 3 3 Cut2L0660.proved (Cap.cut 6 15 2 Cut2L0662.proved Cut2L0664.proved))))))

theorem slicesG15613 : Cap.Window after_deep after_slices 15613 16060 :=
  Cap.leaf slicesGraph15613 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG15613
