import T22.LocalMeshCount

/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem deepG6484 : MeshGate.Forest 3 after_cuts after_deep 6484 6609 :=
  MeshGate.cut (k := 6484) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG6484
