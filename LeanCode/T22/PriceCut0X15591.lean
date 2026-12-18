import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R1043
import T22.PriceCut0R1055
import T22.PriceCut0R1068
import T22.PriceCut0R1080


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15591 : Cap.Closed (Census.weak.row 15591) :=
  Cap.done Cut0L1049.proved

theorem cutsG15591 : Cap.Window after_charts after_cuts 15591 15600 :=
  Cap.leaf cutsGraph15591 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15591

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15600 : Cap.Closed (Census.weak.row 15600) :=
  Cap.done Cut0L1051.proved

theorem cutsG15600 : Cap.Window after_charts after_cuts 15600 15608 :=
  Cap.leaf cutsGraph15600 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15600

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15608 : Cap.Closed (Census.weak.row 15608) :=
  Cap.done (Cap.flag 18 19 (Cap.flag 0 6 Cut0L1054.proved Cut0L1055.proved) (Cap.flag 0 6 Cut0L1057.proved (Cap.flag 0 3 Cut0L1060.proved Cut0L1061.proved)))

theorem cutsG15608 : Cap.Window after_charts after_cuts 15608 15614 :=
  Cap.leaf cutsGraph15608 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15608

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15614 : Cap.Closed (Census.weak.row 15614) :=
  Cap.done (Cap.flag 18 19 Cut0L1063.proved Cut0L1065.proved)

theorem cutsG15614 : Cap.Window after_charts after_cuts 15614 15640 :=
  Cap.leaf cutsGraph15614 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15614

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15640 : Cap.Closed (Census.weak.row 15640) :=
  Cap.done (Cap.flag 4 11 Cut0L1068.proved (Cap.flag 16 18 Cut0L1071.proved Cut0L1072.proved))

theorem cutsG15640 : Cap.Window after_charts after_cuts 15640 15643 :=
  Cap.leaf cutsGraph15640 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15640

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15643 : Cap.Closed (Census.weak.row 15643) :=
  Cap.done (Cap.flag 16 20 (Cap.flag 9 19 Cut0L1074.proved Cut0L1076.proved) (Cap.flag 5 6 Cut0L1078.proved (Cap.flag 6 7 Cut0L1080.proved (Cap.flag 0 1 Cut0L1081.proved Cut0L1082.proved))))

theorem cutsG15643 : Cap.Window after_charts after_cuts 15643 16060 :=
  Cap.leaf cutsGraph15643 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15643
