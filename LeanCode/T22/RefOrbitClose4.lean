import T22.RefOrbitAll4
import T22.RefOrbitFinish

namespace T22.WeakOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 75000000
set_option Elab.async false

theorem sufficient4 : enough 3 rootCaps4 zCaps4 bonus4 slopes4 groups4 lists4 = true :=
  by decide +kernel

theorem closed4 : Conclusion 3 :=
  finish storeOK4 rfl expenses4 pairsOK4 trisOK4 feesOK4 sufficient4

end T22.WeakOrbit
