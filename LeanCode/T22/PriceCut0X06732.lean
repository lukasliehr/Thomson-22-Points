import T22.LocalMeshCount
import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0503
import T22.PriceCut0R0523
import T22.PriceCut0R0532
import T22.PriceCut0R0540


/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG6732 : MeshGate.Forest 3 after_charts after_cuts 6732 6758 :=
  MeshGate.cut (k := 6732) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6732

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6758 : Cap.Closed (Census.weak.row 6758) :=
  Cap.done Cut0L0513.proved

theorem cutsG6758 : Cap.Window after_charts after_cuts 6758 6919 :=
  Cap.leaf cutsGraph6758 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6758

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6919 : Cap.Closed (Census.weak.row 6919) :=
  Cap.done Cut0L0515.proved

theorem cutsG6919 : Cap.Window after_charts after_cuts 6919 6931 :=
  Cap.leaf cutsGraph6919 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6919

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6931 : Cap.Closed (Census.weak.row 6931) :=
  Cap.done (Cap.flag 0 1 Cut0L0519.proved (Cap.flag 5 6 Cut0L0521.proved (Cap.flag 2 9 (Cap.flag 1 5 Cut0L0523.proved Cut0L0524.proved) (Cap.flag 6 13 Cut0L0526.proved (Cap.flag 6 15 Cut0L0528.proved (Cap.flag 1 7 Cut0L0530.proved (Cap.flag 1 8 Cut0L0531.proved (Cap.flag 14 20 Cut0L0532.proved (Cap.flag 4 10 Cut0L0533.proved (Cap.flag 6 7 Cut0L0534.proved Cut0L0535.proved))))))))))

theorem cutsG6931 : Cap.Window after_charts after_cuts 6931 6966 :=
  Cap.leaf cutsGraph6931 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6931

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6966 : Cap.Closed (Census.weak.row 6966) :=
  Cap.done (Cap.flag 8 9 (Cap.flag 11 18 (Cap.flag 7 13 Cut0L0536.proved Cut0L0538.proved) (Cap.flag 7 8 Cut0L0540.proved Cut0L0541.proved)) Cut0L0543.proved)

theorem cutsG6966 : Cap.Window after_charts after_cuts 6966 6970 :=
  Cap.leaf cutsGraph6966 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6966

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG6970 : MeshGate.Forest 3 after_charts after_cuts 6970 7057 :=
  MeshGate.cut (k := 6970) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6970
