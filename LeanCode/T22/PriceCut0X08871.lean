import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0681
import T22.LocalMeshCount
import T22.PriceCut0R0714


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph8871 : Cap.Closed (Census.weak.row 8871) :=
  Cap.done Cut0L0709.proved

theorem cutsG8871 : Cap.Window after_charts after_cuts 8871 9217 :=
  Cap.leaf cutsGraph8871 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG8871

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG9217 : MeshGate.Forest 3 after_charts after_cuts 9217 9970 :=
  MeshGate.cut (k := 9217) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG9217

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG9970 : MeshGate.Forest 3 after_charts after_cuts 9970 10171 :=
  MeshGate.cut (k := 9970) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG9970

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10171 : Cap.Closed (Census.weak.row 10171) :=
  Cap.done Cut0L0714.proved

theorem cutsG10171 : Cap.Window after_charts after_cuts 10171 10245 :=
  Cap.leaf cutsGraph10171 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10171

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10245 : Cap.Closed (Census.weak.row 10245) :=
  Cap.done Cut0L0716.proved

theorem cutsG10245 : Cap.Window after_charts after_cuts 10245 10249 :=
  Cap.leaf cutsGraph10245 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10245

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10249 : Cap.Closed (Census.weak.row 10249) :=
  Cap.done Cut0L0718.proved

theorem cutsG10249 : Cap.Window after_charts after_cuts 10249 10269 :=
  Cap.leaf cutsGraph10249 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10249
