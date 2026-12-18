import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0352
import T22.PriceCut0B0356
import T22.PriceCut0B0360
import T22.PriceCut0B0364
import T22.PriceCut0B0368

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph5162 : Cap.Closed (Census.weak.row 5162) :=
  Cap.done (Cap.flag 3 8 (Cap.flag 10 18 Cut0L0354.proved (Cap.flag 2 7 (Cap.prior Cut0L0356.proved) (Cap.flag 9 16 (Cap.prior Cut0L0357.proved) Cut0L0358.proved))) (Cap.flag 9 16 (Cap.flag 10 18 (Cap.prior Cut0L0360.proved) Cut0L0361.proved) (Cap.flag 2 7 Cut0L0363.proved (Cap.flag 1 7 Cut0L0365.proved (Cap.flag 18 20 (Cap.prior Cut0L0367.proved) (Cap.flag 15 20 (Cap.prior Cut0L0368.proved) (Cap.prior Cut0L0369.proved)))))))

theorem cutsG5162 : Cap.Window after_charts after_cuts 5162 5170 :=
  Cap.leaf cutsGraph5162 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG5162
