import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0B0452
import T22.PriceCut0B0456
import T22.PriceCut0B0460
import T22.PriceCut0B0464
import T22.LocalMeshCount
import T22.PriceCut0R0468
import T22.PriceCut0R0480
import T22.PriceCut0R0492
import T22.PriceCut0R0503


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6053 : Cap.Closed (Census.weak.row 6053) :=
  Cap.done (Cap.flag 15 21 Cut0L0452.proved Cut0L0453.proved)

theorem cutsG6053 : Cap.Window after_charts after_cuts 6053 6070 :=
  Cap.leaf cutsGraph6053 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6053

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6070 : Cap.Closed (Census.weak.row 6070) :=
  Cap.done Cut0L0455.proved

theorem cutsG6070 : Cap.Window after_charts after_cuts 6070 6439 :=
  Cap.leaf cutsGraph6070 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6070

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6439 : Cap.Closed (Census.weak.row 6439) :=
  Cap.done (Cap.flag 11 19 Cut0L0457.proved (Cap.flag 10 17 Cut0L0459.proved (Cap.flag 5 12 Cut0L0460.proved (Cap.flag 17 21 Cut0L0461.proved (Cap.flag 17 18 Cut0L0462.proved (Cap.flag 6 15 Cut0L0463.proved Cut0L0464.proved))))))

theorem cutsG6439 : Cap.Window after_charts after_cuts 6439 6646 :=
  Cap.leaf cutsGraph6439 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6439

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG6646 : MeshGate.Forest 3 after_charts after_cuts 6646 6647 :=
  MeshGate.cut (k := 6646) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6646

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6647 : Cap.Closed (Census.weak.row 6647) :=
  Cap.done (Cap.flag 10 18 (Cap.flag 15 16 Cut0L0468.proved Cut0L0469.proved) (Cap.flag 9 16 Cut0L0473.proved Cut0L0475.proved))

theorem cutsG6647 : Cap.Window after_charts after_cuts 6647 6660 :=
  Cap.leaf cutsGraph6647 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6647

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph6660 : Cap.Closed (Census.weak.row 6660) :=
  Cap.done (Cap.flag 11 18 Cut0L0477.proved (Cap.flag 3 11 (Cap.flag 11 17 (Cap.flag 3 9 (Cap.flag 15 20 Cut0L0478.proved Cut0L0480.proved) (Cap.flag 15 20 Cut0L0482.proved (Cap.flag 16 18 Cut0L0484.proved Cut0L0486.proved))) (Cap.flag 11 12 Cut0L0488.proved (Cap.flag 16 18 Cut0L0489.proved (Cap.flag 0 6 Cut0L0492.proved Cut0L0493.proved)))) (Cap.flag 16 18 (Cap.flag 11 12 Cut0L0495.proved Cut0L0496.proved) (Cap.flag 11 17 (Cap.flag 11 12 Cut0L0499.proved Cut0L0500.proved) (Cap.flag 11 12 Cut0L0503.proved Cut0L0504.proved)))))

theorem cutsG6660 : Cap.Window after_charts after_cuts 6660 6732 :=
  Cap.leaf cutsGraph6660 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG6660
