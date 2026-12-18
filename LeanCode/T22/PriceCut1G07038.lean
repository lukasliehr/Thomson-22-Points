import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut1B0548
import T22.PriceCut1B0552
import T22.PriceCut1B0556
import T22.PriceCut1B0560
import T22.PriceCut1B0564
import T22.PriceCut1B0568
import T22.PriceCut1B0572
import T22.PriceCut1B0576
import T22.PriceCut1B0580
import T22.PriceCut1B0584
import T22.PriceCut1B0588
import T22.PriceCut1B0592
import T22.PriceCut1B0596
import T22.PriceCut1B0600
import T22.PriceCut1B0604

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph7038 : Cap.Closed (Census.weak.row 7038) :=
  Cap.done (Cap.flag 1 5 (Cap.flag 18 20 (Cap.flag 5 11 (Cap.prior Cut1L0550.proved) (Cap.flag 11 12 (Cap.flag 7 14 (Cap.prior Cut1L0551.proved) (Cap.flag 10 11 (Cap.prior Cut1L0552.proved) (Cap.prior Cut1L0553.proved))) (Cap.flag 10 11 (Cap.prior Cut1L0554.proved) (Cap.flag 11 18 (Cap.prior Cut1L0555.proved) Cut1L0556.proved)))) (Cap.flag 12 20 (Cap.flag 14 16 (Cap.flag 8 9 (Cap.prior Cut1L0559.proved) (Cap.flag 8 16 (Cap.prior Cut1L0560.proved) (Cap.flag 10 11 (Cap.prior Cut1L0561.proved) (Cap.flag 11 18 (Cap.prior Cut1L0562.proved) (Cap.flag 5 11 (Cap.prior Cut1L0563.proved) Cut1L0564.proved))))) (Cap.flag 7 14 (Cap.flag 8 9 (Cap.prior Cut1L0566.proved) Cut1L0567.proved) (Cap.flag 11 18 Cut1L0569.proved (Cap.flag 10 11 (Cap.prior Cut1L0571.proved) (Cap.flag 5 11 (Cap.prior Cut1L0572.proved) (Cap.flag 11 12 (Cap.prior Cut1L0573.proved) (Cap.prior Cut1L0574.proved))))))) (Cap.flag 7 14 (Cap.flag 14 16 (Cap.flag 11 18 (Cap.prior Cut1L0575.proved) (Cap.flag 10 11 (Cap.prior Cut1L0576.proved) (Cap.prior Cut1L0577.proved))) (Cap.flag 10 11 (Cap.prior Cut1L0578.proved) (Cap.flag 11 18 Cut1L0579.proved (Cap.flag 5 11 (Cap.prior Cut1L0581.proved) Cut1L0582.proved)))) (Cap.flag 7 8 (Cap.flag 8 9 (Cap.prior Cut1L0584.proved) Cut1L0585.proved) (Cap.flag 11 12 (Cap.flag 1 8 (Cap.prior Cut1L0587.proved) (Cap.prior Cut1L0588.proved)) (Cap.flag 11 18 (Cap.flag 8 9 (Cap.prior Cut1L0589.proved) (Cap.prior Cut1L0590.proved)) (Cap.flag 10 11 (Cap.prior Cut1L0591.proved) (Cap.flag 5 11 (Cap.prior Cut1L0592.proved) (Cap.prior Cut1L0593.proved))))))))) (Cap.flag 7 14 (Cap.flag 14 16 Cut1L0594.proved (Cap.flag 12 20 Cut1L0596.proved (Cap.flag 1 8 (Cap.prior Cut1L0598.proved) (Cap.flag 5 11 (Cap.prior Cut1L0599.proved) Cut1L0600.proved)))) (Cap.flag 5 11 (Cap.prior Cut1L0602.proved) (Cap.flag 11 12 (Cap.prior Cut1L0603.proved) (Cap.flag 10 11 (Cap.prior Cut1L0604.proved) Cut1L0605.proved)))))

theorem deepG7038 : Cap.Window after_cuts after_deep 7038 7972 :=
  Cap.leaf deepGraph7038 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG7038
