import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0640
import T22.PriceCut0R0654
import T22.PriceCut0R0661
import T22.PriceCut0R0669
import T22.PriceCut0R0681
import T22.LocalMeshCount


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph7999 : Cap.Closed (Census.weak.row 7999) :=
  Cap.done Cut0L0648.proved

theorem cutsG7999 : Cap.Window after_charts after_cuts 7999 8045 :=
  Cap.leaf cutsGraph7999 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG7999

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph8045 : Cap.Closed (Census.weak.row 8045) :=
  Cap.done (Cap.flag 6 7 Cut0L0650.proved (Cap.flag 18 20 (Cap.flag 12 18 (Cap.flag 13 20 Cut0L0654.proved (Cap.flag 3 4 Cut0L0655.proved (Cap.flag 5 13 Cut0L0656.proved (Cap.flag 4 5 Cut0L0657.proved Cut0L0658.proved)))) (Cap.flag 4 5 Cut0L0660.proved (Cap.flag 15 21 Cut0L0661.proved (Cap.flag 1 5 Cut0L0662.proved Cut0L0663.proved)))) (Cap.flag 13 20 Cut0L0665.proved (Cap.flag 15 21 Cut0L0667.proved (Cap.flag 15 20 Cut0L0668.proved Cut0L0669.proved)))))

theorem cutsG8045 : Cap.Window after_charts after_cuts 8045 8052 :=
  Cap.leaf cutsGraph8045 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG8045

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph8052 : Cap.Closed (Census.weak.row 8052) :=
  Cap.done (Cap.flag 9 10 Cut0L0671.proved (Cap.flag 8 15 Cut0L0673.proved Cut0L0675.proved))

theorem cutsG8052 : Cap.Window after_charts after_cuts 8052 8075 :=
  Cap.leaf cutsGraph8052 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG8052

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph8075 : Cap.Closed (Census.weak.row 8075) :=
  Cap.done (Cap.flag 14 21 (Cap.flag 18 21 Cut0L0677.proved (Cap.flag 1 5 Cut0L0679.proved Cut0L0681.proved)) (Cap.flag 1 5 (Cap.flag 5 14 Cut0L0683.proved Cut0L0684.proved) (Cap.flag 0 1 Cut0L0686.proved Cut0L0687.proved)))

theorem cutsG8075 : Cap.Window after_charts after_cuts 8075 8413 :=
  Cap.leaf cutsGraph8075 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG8075

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG8413 : MeshGate.Forest 3 after_charts after_cuts 8413 8734 :=
  MeshGate.cut (k := 8413) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG8413

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG8734 : MeshGate.Forest 3 after_charts after_cuts 8734 8871 :=
  MeshGate.cut (k := 8734) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG8734
