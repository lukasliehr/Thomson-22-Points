import T22.RefOrbitEdges2
import T22.RefOrbitSheet2x0
import T22.RefOrbitSheet2x1
import T22.RefOrbitSheet2x2
import T22.RefOrbitSheet2x3
import T22.RefOrbitSheet2x4
import T22.RefOrbitSheet2x5

noncomputable section
namespace T22.WeakOrbit
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option Elab.async false

def lists2 := chunk2x0 ++ chunk2x1 ++ chunk2x2 ++ chunk2x3 ++ chunk2x4 ++ chunk2x5
theorem trisOK2 : lists2.all (fun r : Local => r.accept chart2 1) = true := by
  simp only [lists2,List.all_append,trisOK2x0,trisOK2x1,trisOK2x2,trisOK2x3,trisOK2x4,trisOK2x5,Bool.and_self]
theorem feesOK2 : chargeList lists2 = fees2 := by rfl

end T22.WeakOrbit
