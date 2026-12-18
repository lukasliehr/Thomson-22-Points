import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut1B0604
import T22.PriceCut1B0608
import T22.PriceCut1B0612
import T22.PriceCut1B0616
import T22.PriceCut1B0620
import T22.PriceCut1B0624
import T22.PriceCut1B0628
import T22.PriceCut1B0632
import T22.PriceCut1B0636
import T22.PriceCut1B0640
import T22.PriceCut1B0644
import T22.PriceCut1B0648
import T22.PriceCut1B0652
import T22.PriceCut1B0656
import T22.PriceCut1B0660
import T22.PriceCut1B0664
import T22.PriceCut1B0668
import T22.PriceCut1B0672
import T22.PriceCut1B0676

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph7972 : Cap.Closed (Census.weak.row 7972) :=
  Cap.done (Cap.flag 18 20 (Cap.flag 3 8 (Cap.flag 6 7 (Cap.flag 3 4 (Cap.prior Cut1L0607.proved) (Cap.flag 11 17 (Cap.flag 8 15 (Cap.prior Cut1L0608.proved) (Cap.flag 1 5 (Cap.prior Cut1L0609.proved) (Cap.flag 7 15 (Cap.prior Cut1L0610.proved) Cut1L0611.proved))) (Cap.flag 10 11 (Cap.prior Cut1L0613.proved) Cut1L0614.proved))) (Cap.flag 15 21 Cut1L0616.proved (Cap.flag 3 4 (Cap.prior Cut1L0618.proved) (Cap.flag 16 17 (Cap.prior Cut1L0619.proved) (Cap.flag 11 19 (Cap.prior Cut1L0620.proved) (Cap.flag 5 6 (Cap.prior Cut1L0621.proved) (Cap.flag 1 5 (Cap.prior Cut1L0622.proved) (Cap.prior Cut1L0623.proved)))))))) (Cap.flag 6 7 (Cap.flag 3 4 Cut1L0624.proved (Cap.flag 15 21 (Cap.prior Cut1L0626.proved) (Cap.flag 11 19 (Cap.prior Cut1L0627.proved) (Cap.flag 16 17 (Cap.prior Cut1L0628.proved) (Cap.flag 1 5 (Cap.prior Cut1L0629.proved) (Cap.prior Cut1L0630.proved)))))) (Cap.flag 3 4 Cut1L0631.proved (Cap.flag 16 17 (Cap.prior Cut1L0633.proved) (Cap.flag 11 19 (Cap.prior Cut1L0634.proved) Cut1L0635.proved))))) (Cap.flag 3 8 (Cap.flag 16 17 (Cap.flag 3 4 (Cap.prior Cut1L0637.proved) Cut1L0638.proved) (Cap.flag 6 7 (Cap.flag 3 4 Cut1L0640.proved (Cap.flag 15 21 Cut1L0642.proved (Cap.flag 15 20 Cut1L0644.proved (Cap.flag 1 5 (Cap.prior Cut1L0646.proved) (Cap.flag 19 20 (Cap.prior Cut1L0647.proved) (Cap.flag 11 19 (Cap.prior Cut1L0648.proved) (Cap.flag 8 15 (Cap.prior Cut1L0649.proved) (Cap.flag 17 21 (Cap.prior Cut1L0650.proved) (Cap.prior Cut1L0651.proved))))))))) (Cap.flag 15 20 (Cap.flag 5 6 (Cap.prior Cut1L0652.proved) Cut1L0653.proved) (Cap.flag 5 6 (Cap.prior Cut1L0655.proved) (Cap.flag 15 21 (Cap.prior Cut1L0656.proved) (Cap.flag 3 4 (Cap.prior Cut1L0657.proved) (Cap.flag 1 5 (Cap.prior Cut1L0658.proved) (Cap.prior Cut1L0659.proved)))))))) (Cap.flag 3 4 (Cap.flag 6 7 (Cap.flag 15 20 (Cap.prior Cut1L0660.proved) Cut1L0661.proved) (Cap.flag 15 20 (Cap.prior Cut1L0663.proved) Cut1L0664.proved)) (Cap.flag 15 20 (Cap.flag 6 7 Cut1L0666.proved (Cap.flag 5 6 (Cap.prior Cut1L0668.proved) (Cap.prior Cut1L0669.proved))) (Cap.flag 15 21 Cut1L0670.proved (Cap.flag 19 20 (Cap.flag 5 6 (Cap.prior Cut1L0672.proved) (Cap.prior Cut1L0673.proved)) (Cap.flag 8 15 (Cap.prior Cut1L0674.proved) (Cap.flag 16 17 (Cap.prior Cut1L0675.proved) (Cap.flag 11 19 (Cap.prior Cut1L0676.proved) (Cap.prior Cut1L0677.proved))))))))))

theorem deepG7972 : Cap.Window after_cuts after_deep 7972 8848 :=
  Cap.leaf deepGraph7972 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG7972
