import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0540
import T22.PriceCut0R0551
import T22.PriceCut0R0559
import T22.PriceCut0R0574
import T22.PriceCut0R0584


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7057 : Cap.Closed (Census.weak.row 7057) :=
  Cap.done (Cap.flag 18 19 (Cap.flag 13 15 (Cap.flag 7 15 Cut0L0546.proved Cut0L0547.proved) (Cap.flag 2 8 Cut0L0549.proved (Cap.flag 0 1 Cut0L0551.proved (Cap.flag 10 18 Cut0L0552.proved Cut0L0553.proved)))) (Cap.flag 13 19 Cut0L0555.proved (Cap.flag 0 1 Cut0L0556.proved Cut0L0557.proved)))

theorem cutsG7057 : Cap.Window after_charts after_cuts 7057 7065 :=
  Cap.leaf cutsGraph7057 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7057

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7065 : Cap.Closed (Census.weak.row 7065) :=
  Cap.done (Cap.flag 17 21 Cut0L0559.proved (Cap.flag 14 21 Cut0L0561.proved Cut0L0563.proved))

theorem cutsG7065 : Cap.Window after_charts after_cuts 7065 7077 :=
  Cap.leaf cutsGraph7065 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7065

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7077 : Cap.Closed (Census.weak.row 7077) :=
  Cap.done (Cap.flag 15 20 (Cap.flag 6 13 Cut0L0566.proved (Cap.flag 13 20 Cut0L0568.proved Cut0L0570.proved)) Cut0L0574.proved)

theorem cutsG7077 : Cap.Window after_charts after_cuts 7077 7081 :=
  Cap.leaf cutsGraph7077 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7077

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7081 : Cap.Closed (Census.weak.row 7081) :=
  Cap.done Cut0L0575.proved

theorem cutsG7081 : Cap.Window after_charts after_cuts 7081 7138 :=
  Cap.leaf cutsGraph7081 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7081

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7138 : Cap.Closed (Census.weak.row 7138) :=
  Cap.done (Cap.flag 8 15 (Cap.flag 11 19 Cut0L0577.proved Cut0L0579.proved) (Cap.flag 14 15 Cut0L0581.proved (Cap.flag 10 17 Cut0L0582.proved Cut0L0584.proved)))

theorem cutsG7138 : Cap.Window after_charts after_cuts 7138 7143 :=
  Cap.leaf cutsGraph7138 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7138

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7143 : Cap.Closed (Census.weak.row 7143) :=
  Cap.done Cut0L0586.proved

theorem cutsG7143 : Cap.Window after_charts after_cuts 7143 7151 :=
  Cap.leaf cutsGraph7143 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7143
