import T22.PriceCapStage
import T22.ParamForestLedger
import T22.ParamFCase0_0381
import T22.PriceCut0B0380
import T22.PriceCut0B0384
import T22.PriceCut0B0388
import T22.PriceCut0B0392
import T22.PriceCut0B0396
import T22.PriceCut0B0400
import T22.PriceCut0B0404

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph5844 : Cap.Closed (Census.weak.row 5844) :=
  Cap.done (Cap.cut 1 19 15 (Cap.flag 15 16 (Cap.prior FCase0_0381.proved) (Cap.flag 4 5 (Cap.prior Cut0L0382.proved) (Cap.flag 18 21 (Cap.prior Cut0L0383.proved) (Cap.flag 0 1 (Cap.prior Cut0L0384.proved) (Cap.flag 0 2 (Cap.prior Cut0L0385.proved) (Cap.flag 1 8 (Cap.prior Cut0L0386.proved) (Cap.flag 2 8 (Cap.prior Cut0L0387.proved) (Cap.flag 12 18 (Cap.prior Cut0L0388.proved) (Cap.flag 12 19 (Cap.prior Cut0L0389.proved) (Cap.flag 19 21 (Cap.prior Cut0L0390.proved) (Cap.flag 11 17 (Cap.prior Cut0L0391.proved) Cut0L0392.proved))))))))))) (Cap.flag 4 5 (Cap.prior Cut0L0394.proved) (Cap.flag 15 16 (Cap.prior Cut0L0395.proved) (Cap.flag 18 21 (Cap.prior Cut0L0396.proved) (Cap.flag 19 21 (Cap.prior Cut0L0397.proved) (Cap.flag 2 8 (Cap.prior Cut0L0398.proved) (Cap.flag 1 8 (Cap.prior Cut0L0399.proved) (Cap.flag 0 2 (Cap.prior Cut0L0400.proved) (Cap.flag 0 1 (Cap.prior Cut0L0401.proved) (Cap.flag 12 18 (Cap.prior Cut0L0402.proved) (Cap.flag 12 19 (Cap.prior Cut0L0403.proved) Cut0L0404.proved)))))))))))

theorem cutsG5844 : Cap.Window after_charts after_cuts 5844 5890 :=
  Cap.leaf cutsGraph5844 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG5844
