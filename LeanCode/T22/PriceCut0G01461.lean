import T22.LocalMeshCount

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cutsG1461 : MeshGate.Forest 3 after_charts after_cuts 1461 1462 :=
  MeshGate.cut (k := 1461) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG1461
