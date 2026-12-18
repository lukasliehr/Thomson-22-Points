import T22.RefOrbitEdges3
import T22.RefOrbitSheet3x0
import T22.RefOrbitSheet3x1
import T22.RefOrbitSheet3x2
import T22.RefOrbitSheet3x3

noncomputable section
namespace T22.WeakOrbit
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option Elab.async false

def lists3 := chunk3x0 ++ chunk3x1 ++ chunk3x2 ++ chunk3x3
theorem trisOK3 : lists3.all (fun r : Local => r.accept chart3 2) = true := by
  simp only [lists3,List.all_append,trisOK3x0,trisOK3x1,trisOK3x2,trisOK3x3,Bool.and_self]
theorem feesOK3 : chargeList lists3 = fees3 := by rfl

end T22.WeakOrbit
