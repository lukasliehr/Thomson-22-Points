import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0741
import T22.PriceCut0R0751
import T22.PriceCut0R0762
import T22.ParamFCase0_0766
import T22.PriceCut0R0773
import T22.PriceCut0R0781
import T22.LocalMeshCount


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10404 : Cap.Closed (Census.weak.row 10404) :=
  Cap.done (Cap.flag 2 10 (Cap.flag 7 16 (Cap.flag 1 6 Cut0L0743.proved Cut0L0744.proved) (Cap.flag 0 3 Cut0L0747.proved (Cap.flag 1 9 Cut0L0748.proved Cut0L0749.proved))) (Cap.flag 0 3 Cut0L0751.proved (Cap.flag 8 17 Cut0L0753.proved (Cap.flag 1 9 (Cap.flag 7 16 Cut0L0756.proved Cut0L0758.proved) (Cap.flag 17 18 Cut0L0760.proved (Cap.flag 1 6 Cut0L0761.proved Cut0L0762.proved))))))

theorem cutsG10404 : Cap.Window after_charts after_cuts 10404 10414 :=
  Cap.leaf cutsGraph10404 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10404

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10414 : Cap.Closed (Census.weak.row 10414) :=
  Cap.done Cut0L0764.proved

theorem cutsG10414 : Cap.Window after_charts after_cuts 10414 10423 :=
  Cap.leaf cutsGraph10414 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10414

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph10423 : Cap.Closed (Census.weak.row 10423) :=
  Cap.done (Cap.flag 16 19 (Cap.prior FCase0_0766.proved) Cut0L0767.proved)

theorem cutsG10423 : Cap.Window after_charts after_cuts 10423 12039 :=
  Cap.leaf cutsGraph10423 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG10423

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12039 : Cap.Closed (Census.weak.row 12039) :=
  Cap.done (Cap.flag 13 21 Cut0L0768.proved Cut0L0770.proved)

theorem cutsG12039 : Cap.Window after_charts after_cuts 12039 12042 :=
  Cap.leaf cutsGraph12039 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12039

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph12042 : Cap.Closed (Census.weak.row 12042) :=
  Cap.done (Cap.flag 3 11 (Cap.flag 11 12 Cut0L0772.proved Cut0L0773.proved) (Cap.flag 0 6 (Cap.flag 11 18 Cut0L0775.proved (Cap.flag 4 11 Cut0L0776.proved (Cap.flag 11 12 Cut0L0777.proved Cut0L0778.proved))) (Cap.flag 11 18 Cut0L0780.proved (Cap.flag 4 11 Cut0L0781.proved (Cap.flag 11 17 Cut0L0783.proved Cut0L0784.proved)))))

theorem cutsG12042 : Cap.Window after_charts after_cuts 12042 12175 :=
  Cap.leaf cutsGraph12042 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12042

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG12175 : MeshGate.Forest 3 after_charts after_cuts 12175 12233 :=
  MeshGate.cut (k := 12175) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG12175
