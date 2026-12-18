import T22.RefOrbitEdges4
import T22.RefOrbitSheet4x0
import T22.RefOrbitSheet4x1
import T22.RefOrbitSheet4x2
import T22.RefOrbitSheet4x3

noncomputable section
namespace T22.WeakOrbit
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option Elab.async false

def lists4 := chunk4x0 ++ chunk4x1 ++ chunk4x2 ++ chunk4x3
theorem trisOK4 : lists4.all (fun r : Local => r.accept chart4 3) = true := by
  simp only [lists4,List.all_append,trisOK4x0,trisOK4x1,trisOK4x2,trisOK4x3,Bool.and_self]
theorem feesOK4 : chargeList lists4 = fees4 := by rfl

end T22.WeakOrbit
