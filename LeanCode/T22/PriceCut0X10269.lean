import T22.LocalMeshCount
import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0714
import T22.PriceCut0R0732
import T22.PriceCut0R0741


/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG10269 : MeshGate.Forest 3 after_charts after_cuts 10269 10271 :=
  MeshGate.cut (k := 10269) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10269

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG10271 : MeshGate.Forest 3 after_charts after_cuts 10271 10356 :=
  MeshGate.cut (k := 10271) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10271

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10356 : Cap.Closed (Census.weak.row 10356) :=
  Cap.done Cut0L0727.proved

theorem cutsG10356 : Cap.Window after_charts after_cuts 10356 10377 :=
  Cap.leaf cutsGraph10356 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10356

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10377 : Cap.Closed (Census.weak.row 10377) :=
  Cap.done (Cap.flag 11 17 Cut0L0729.proved (Cap.flag 15 21 Cut0L0730.proved (Cap.flag 9 17 Cut0L0732.proved Cut0L0733.proved)))

theorem cutsG10377 : Cap.Window after_charts after_cuts 10377 10397 :=
  Cap.leaf cutsGraph10377 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10377

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10397 : Cap.Closed (Census.weak.row 10397) :=
  Cap.done (Cap.flag 0 5 Cut0L0735.proved Cut0L0737.proved)

theorem cutsG10397 : Cap.Window after_charts after_cuts 10397 10402 :=
  Cap.leaf cutsGraph10397 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10397

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10402 : Cap.Closed (Census.weak.row 10402) :=
  Cap.done (Cap.flag 8 16 Cut0L0739.proved (Cap.flag 8 15 Cut0L0740.proved Cut0L0741.proved))

theorem cutsG10402 : Cap.Window after_charts after_cuts 10402 10404 :=
  Cap.leaf cutsGraph10402 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10402
