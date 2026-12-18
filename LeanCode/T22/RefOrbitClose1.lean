import T22.RefOrbitAll1
import T22.RefOrbitFinish

namespace T22.WeakOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 75000000
set_option Elab.async false

theorem sufficient1 : enough 0 rootCaps1 zCaps1 bonus1 slopes1 groups1 lists1 = true :=
  by decide +kernel

theorem closed1 : Conclusion 0 :=
  finish storeOK1 rfl expenses1 pairsOK1 trisOK1 feesOK1 sufficient1

end T22.WeakOrbit
