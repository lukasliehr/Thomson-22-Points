import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R1021
import T22.PriceCut0R1034
import T22.PriceCut0R1043


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15500 : Cap.Closed (Census.weak.row 15500) :=
  Cap.done (Cap.flag 6 15 Cut0L1033.proved Cut0L1034.proved)

theorem cutsG15500 : Cap.Window after_charts after_cuts 15500 15517 :=
  Cap.leaf cutsGraph15500 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15500

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15517 : Cap.Closed (Census.weak.row 15517) :=
  Cap.done (Cap.flag 10 17 Cut0L1036.proved (Cap.flag 0 5 Cut0L1038.proved (Cap.flag 19 21 Cut0L1039.proved Cut0L1040.proved)))

theorem cutsG15517 : Cap.Window after_charts after_cuts 15517 15520 :=
  Cap.leaf cutsGraph15517 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15517

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15520 : Cap.Closed (Census.weak.row 15520) :=
  Cap.done Cut0L1042.proved

theorem cutsG15520 : Cap.Window after_charts after_cuts 15520 15556 :=
  Cap.leaf cutsGraph15520 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15520

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15556 : Cap.Closed (Census.weak.row 15556) :=
  Cap.done Cut0L1043.proved

theorem cutsG15556 : Cap.Window after_charts after_cuts 15556 15572 :=
  Cap.leaf cutsGraph15556 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15556

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15572 : Cap.Closed (Census.weak.row 15572) :=
  Cap.done Cut0L1045.proved

theorem cutsG15572 : Cap.Window after_charts after_cuts 15572 15587 :=
  Cap.leaf cutsGraph15572 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15572

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15587 : Cap.Closed (Census.weak.row 15587) :=
  Cap.done Cut0L1047.proved

theorem cutsG15587 : Cap.Window after_charts after_cuts 15587 15591 :=
  Cap.leaf cutsGraph15587 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15587
