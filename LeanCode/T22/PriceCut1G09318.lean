import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut1B0732
import T22.PriceCut1B0736
import T22.PriceCut1B0740
import T22.PriceCut1B0744
import T22.PriceCut1B0748
import T22.PriceCut1B0752
import T22.PriceCut1B0756
import T22.PriceCut1B0760
import T22.PriceCut1B0764
import T22.PriceCut1B0768
import T22.PriceCut1B0772
import T22.PriceCut1B0776
import T22.PriceCut1B0780
import T22.PriceCut1B0784

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph9318 : Cap.Closed (Census.weak.row 9318) :=
  Cap.done (Cap.flag 11 20 (Cap.flag 5 12 (Cap.flag 14 17 (Cap.flag 0 2 Cut1L0735.proved Cut1L0737.proved) (Cap.flag 9 19 Cut1L0739.proved Cut1L0740.proved)) (Cap.flag 1 6 Cut1L0742.proved (Cap.flag 9 19 Cut1L0744.proved (Cap.flag 6 15 Cut1L0745.proved (Cap.flag 0 2 (Cap.flag 14 17 Cut1L0746.proved Cut1L0748.proved) Cut1L0749.proved))))) (Cap.flag 5 12 (Cap.flag 14 17 (Cap.flag 9 19 Cut1L0751.proved (Cap.flag 0 2 (Cap.flag 9 17 Cut1L0752.proved (Cap.flag 1 6 Cut1L0754.proved Cut1L0755.proved)) (Cap.flag 1 6 Cut1L0757.proved (Cap.flag 6 15 Cut1L0758.proved (Cap.flag 4 11 Cut1L0759.proved Cut1L0760.proved))))) (Cap.flag 6 15 Cut1L0762.proved (Cap.flag 1 6 Cut1L0763.proved (Cap.flag 9 19 Cut1L0764.proved (Cap.flag 13 20 Cut1L0765.proved (Cap.flag 4 11 Cut1L0766.proved Cut1L0767.proved)))))) (Cap.flag 1 6 (Cap.flag 0 2 Cut1L0769.proved Cut1L0772.proved) (Cap.flag 6 15 (Cap.flag 5 14 Cut1L0774.proved Cut1L0775.proved) (Cap.flag 9 19 Cut1L0777.proved (Cap.flag 6 14 Cut1L0778.proved (Cap.flag 5 14 Cut1L0779.proved (Cap.flag 0 6 Cut1L0780.proved (Cap.flag 0 5 Cut1L0781.proved (Cap.flag 4 11 Cut1L0782.proved (Cap.flag 13 20 Cut1L0783.proved (Cap.flag 6 7 Cut1L0784.proved Cut1L0785.proved))))))))))))

theorem deepG9318 : Cap.Window after_cuts after_deep 9318 10281 :=
  Cap.leaf deepGraph9318 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG9318
