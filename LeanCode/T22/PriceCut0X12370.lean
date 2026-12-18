import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0817
import T22.PriceCut0R0828
import T22.LocalMeshCount


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12370 : Cap.Closed (Census.weak.row 12370) :=
  Cap.done Cut0L0819.proved

theorem cutsG12370 : Cap.Window after_charts after_cuts 12370 12371 :=
  Cap.leaf cutsGraph12370 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12370

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12371 : Cap.Closed (Census.weak.row 12371) :=
  Cap.done (Cap.flag 1 2 (Cap.flag 2 9 Cut0L0821.proved Cut0L0822.proved) (Cap.flag 5 6 Cut0L0825.proved (Cap.flag 2 9 Cut0L0827.proved Cut0L0828.proved)))

theorem cutsG12371 : Cap.Window after_charts after_cuts 12371 12439 :=
  Cap.leaf cutsGraph12371 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12371

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG12439 : MeshGate.Forest 3 after_charts after_cuts 12439 12565 :=
  MeshGate.cut (k := 12439) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12439

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12565 : Cap.Closed (Census.weak.row 12565) :=
  Cap.done Cut0L0851.proved

theorem cutsG12565 : Cap.Window after_charts after_cuts 12565 12990 :=
  Cap.leaf cutsGraph12565 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12565

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG12990 : MeshGate.Forest 3 after_charts after_cuts 12990 13333 :=
  MeshGate.cut (k := 12990) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12990

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG13333 : MeshGate.Forest 3 after_charts after_cuts 13333 13379 :=
  MeshGate.cut (k := 13333) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13333
