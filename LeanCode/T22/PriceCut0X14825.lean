import T22.LocalMeshCount
import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R1000
import T22.PriceCut0R1021


/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG14825 : MeshGate.Forest 3 after_charts after_cuts 14825 15136 :=
  MeshGate.cut (k := 14825) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14825

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15136 : Cap.Closed (Census.weak.row 15136) :=
  Cap.done Cut0L1014.proved

theorem cutsG15136 : Cap.Window after_charts after_cuts 15136 15395 :=
  Cap.leaf cutsGraph15136 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15136

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15395 : Cap.Closed (Census.weak.row 15395) :=
  Cap.done (Cap.flag 0 1 Cut0L1016.proved (Cap.flag 2 9 Cut0L1019.proved Cut0L1021.proved))

theorem cutsG15395 : Cap.Window after_charts after_cuts 15395 15401 :=
  Cap.leaf cutsGraph15395 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15395

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15401 : Cap.Closed (Census.weak.row 15401) :=
  Cap.done Cut0L1024.proved

theorem cutsG15401 : Cap.Window after_charts after_cuts 15401 15403 :=
  Cap.leaf cutsGraph15401 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15401

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15403 : Cap.Closed (Census.weak.row 15403) :=
  Cap.done Cut0L1027.proved

theorem cutsG15403 : Cap.Window after_charts after_cuts 15403 15457 :=
  Cap.leaf cutsGraph15403 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15403

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph15457 : Cap.Closed (Census.weak.row 15457) :=
  Cap.done (Cap.flag 10 18 Cut0L1029.proved Cut0L1031.proved)

theorem cutsG15457 : Cap.Window after_charts after_cuts 15457 15500 :=
  Cap.leaf cutsGraph15457 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG15457
