import T22.LocalMeshCount
import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0828


/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG13379 : MeshGate.Forest 3 after_charts after_cuts 13379 13408 :=
  MeshGate.cut (k := 13379) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13379

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG13408 : MeshGate.Forest 3 after_charts after_cuts 13408 13723 :=
  MeshGate.cut (k := 13408) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13408

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13723 : Cap.Closed (Census.weak.row 13723) :=
  Cap.done Cut0L0897.proved

theorem cutsG13723 : Cap.Window after_charts after_cuts 13723 13725 :=
  Cap.leaf cutsGraph13723 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13723

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13725 : Cap.Closed (Census.weak.row 13725) :=
  Cap.done Cut0L0898.proved

theorem cutsG13725 : Cap.Window after_charts after_cuts 13725 13733 :=
  Cap.leaf cutsGraph13725 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13725

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13733 : Cap.Closed (Census.weak.row 13733) :=
  Cap.done Cut0L0900.proved

theorem cutsG13733 : Cap.Window after_charts after_cuts 13733 13738 :=
  Cap.leaf cutsGraph13733 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13733

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13738 : Cap.Closed (Census.weak.row 13738) :=
  Cap.done Cut0L0902.proved

theorem cutsG13738 : Cap.Window after_charts after_cuts 13738 13740 :=
  Cap.leaf cutsGraph13738 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13738
