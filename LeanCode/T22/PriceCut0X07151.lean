import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0584
import T22.PriceCut0R0596
import T22.LocalMeshCount
import T22.PriceCut0R0608
import T22.PriceCut0R0617
import T22.PriceCut0R0627
import T22.PriceCut0R0640


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7151 : Cap.Closed (Census.weak.row 7151) :=
  Cap.done Cut0L0588.proved

theorem cutsG7151 : Cap.Window after_charts after_cuts 7151 7153 :=
  Cap.leaf cutsGraph7151 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7151

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7153 : Cap.Closed (Census.weak.row 7153) :=
  Cap.done (Cap.flag 12 20 (Cap.flag 8 15 Cut0L0590.proved (Cap.flag 15 20 Cut0L0592.proved Cut0L0593.proved)) (Cap.flag 15 20 (Cap.flag 8 15 Cut0L0596.proved Cut0L0597.proved) (Cap.flag 8 15 Cut0L0599.proved (Cap.flag 3 8 Cut0L0601.proved Cut0L0602.proved))))

theorem cutsG7153 : Cap.Window after_charts after_cuts 7153 7604 :=
  Cap.leaf cutsGraph7153 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7153

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG7604 : MeshGate.Forest 3 after_charts after_cuts 7604 7937 :=
  MeshGate.cut (k := 7604) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7604

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7937 : Cap.Closed (Census.weak.row 7937) :=
  Cap.done (Cap.flag 16 20 (Cap.flag 3 9 (Cap.flag 12 18 Cut0L0606.proved (Cap.flag 9 16 Cut0L0608.proved Cut0L0609.proved)) (Cap.flag 12 18 (Cap.flag 1 8 Cut0L0611.proved Cut0L0612.proved) (Cap.flag 1 8 Cut0L0614.proved (Cap.flag 5 14 Cut0L0616.proved (Cap.flag 6 15 Cut0L0617.proved Cut0L0618.proved))))) (Cap.flag 12 18 (Cap.flag 3 9 Cut0L0620.proved Cut0L0622.proved) (Cap.flag 3 9 Cut0L0624.proved (Cap.flag 13 20 Cut0L0626.proved Cut0L0627.proved))))

theorem cutsG7937 : Cap.Window after_charts after_cuts 7937 7979 :=
  Cap.leaf cutsGraph7937 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7937

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7979 : Cap.Closed (Census.weak.row 7979) :=
  Cap.done Cut0L0629.proved

theorem cutsG7979 : Cap.Window after_charts after_cuts 7979 7994 :=
  Cap.leaf cutsGraph7979 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7979

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7994 : Cap.Closed (Census.weak.row 7994) :=
  Cap.done (Cap.flag 4 5 (Cap.flag 6 7 (Cap.flag 9 10 Cut0L0631.proved (Cap.flag 8 15 Cut0L0634.proved Cut0L0635.proved)) (Cap.flag 8 15 Cut0L0637.proved (Cap.flag 2 8 Cut0L0640.proved Cut0L0642.proved))) (Cap.flag 8 15 Cut0L0644.proved Cut0L0646.proved))

theorem cutsG7994 : Cap.Window after_charts after_cuts 7994 7999 :=
  Cap.leaf cutsGraph7994 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7994
