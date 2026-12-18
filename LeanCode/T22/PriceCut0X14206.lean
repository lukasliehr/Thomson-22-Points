import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0990
import T22.PriceCut0R1000
import T22.LocalMeshCount


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14206 : Cap.Closed (Census.weak.row 14206) :=
  Cap.done (Cap.flag 14 20 Cut0L0990.proved (Cap.flag 10 17 Cut0L0991.proved Cut0L0992.proved))

theorem cutsG14206 : Cap.Window after_charts after_cuts 14206 14223 :=
  Cap.leaf cutsGraph14206 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14206

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14223 : Cap.Closed (Census.weak.row 14223) :=
  Cap.done (Cap.flag 6 7 Cut0L0994.proved Cut0L0998.proved)

theorem cutsG14223 : Cap.Window after_charts after_cuts 14223 14233 :=
  Cap.leaf cutsGraph14223 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14223

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14233 : Cap.Closed (Census.weak.row 14233) :=
  Cap.done Cut0L0999.proved

theorem cutsG14233 : Cap.Window after_charts after_cuts 14233 14266 :=
  Cap.leaf cutsGraph14233 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14233

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14266 : Cap.Closed (Census.weak.row 14266) :=
  Cap.done Cut0L1000.proved

theorem cutsG14266 : Cap.Window after_charts after_cuts 14266 14292 :=
  Cap.leaf cutsGraph14266 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14266

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14292 : Cap.Closed (Census.weak.row 14292) :=
  Cap.done (Cap.flag 10 16 Cut0L1002.proved Cut0L1004.proved)

theorem cutsG14292 : Cap.Window after_charts after_cuts 14292 14773 :=
  Cap.leaf cutsGraph14292 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14292

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG14773 : MeshGate.Forest 3 after_charts after_cuts 14773 14825 :=
  MeshGate.cut (k := 14773) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14773
