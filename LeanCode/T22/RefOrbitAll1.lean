import T22.RefOrbitEdges1
import T22.RefOrbitSheet1x0
import T22.RefOrbitSheet1x1
import T22.RefOrbitSheet1x2
import T22.RefOrbitSheet1x3
import T22.RefOrbitSheet1x4
import T22.RefOrbitSheet1x5
import T22.RefOrbitSheet1x6
import T22.RefOrbitSheet1x7
import T22.RefOrbitSheet1x8

noncomputable section
namespace T22.WeakOrbit
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option Elab.async false

def lists1 := chunk1x0 ++ chunk1x1 ++ chunk1x2 ++ chunk1x3 ++ chunk1x4 ++ chunk1x5 ++ chunk1x6 ++ chunk1x7 ++ chunk1x8
theorem trisOK1 : lists1.all (fun r : Local => r.accept chart1 0) = true := by
  simp only [lists1,List.all_append,trisOK1x0,trisOK1x1,trisOK1x2,trisOK1x3,trisOK1x4,trisOK1x5,trisOK1x6,trisOK1x7,trisOK1x8,Bool.and_self]
theorem feesOK1 : chargeList lists1 = fees1 := by rfl

end T22.WeakOrbit
