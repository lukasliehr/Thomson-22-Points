import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0781
import T22.PriceCut0R0795
import T22.PriceCut0R0806
import T22.PriceCut0R0817


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12233 : Cap.Closed (Census.weak.row 12233) :=
  Cap.done (Cap.flag 12 20 Cut0L0789.proved (Cap.flag 11 12 Cut0L0792.proved Cut0L0793.proved))

theorem cutsG12233 : Cap.Window after_charts after_cuts 12233 12240 :=
  Cap.leaf cutsGraph12233 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12233

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12240 : Cap.Closed (Census.weak.row 12240) :=
  Cap.done Cut0L0795.proved

theorem cutsG12240 : Cap.Window after_charts after_cuts 12240 12266 :=
  Cap.leaf cutsGraph12240 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12240

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12266 : Cap.Closed (Census.weak.row 12266) :=
  Cap.done (Cap.flag 18 19 Cut0L0797.proved (Cap.flag 17 18 Cut0L0798.proved (Cap.flag 0 2 (Cap.flag 6 15 Cut0L0800.proved Cut0L0802.proved) (Cap.flag 6 15 Cut0L0804.proved (Cap.flag 5 12 Cut0L0806.proved Cut0L0807.proved)))))

theorem cutsG12266 : Cap.Window after_charts after_cuts 12266 12270 :=
  Cap.leaf cutsGraph12266 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12266

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12270 : Cap.Closed (Census.weak.row 12270) :=
  Cap.done Cut0L0809.proved

theorem cutsG12270 : Cap.Window after_charts after_cuts 12270 12271 :=
  Cap.leaf cutsGraph12270 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12270

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12271 : Cap.Closed (Census.weak.row 12271) :=
  Cap.done (Cap.flag 9 17 (Cap.flag 2 7 Cut0L0812.proved Cut0L0814.proved) Cut0L0816.proved)

theorem cutsG12271 : Cap.Window after_charts after_cuts 12271 12364 :=
  Cap.leaf cutsGraph12271 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12271

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12364 : Cap.Closed (Census.weak.row 12364) :=
  Cap.done Cut0L0817.proved

theorem cutsG12364 : Cap.Window after_charts after_cuts 12364 12370 :=
  Cap.leaf cutsGraph12364 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12364
