import T22.RefOrbitAll2
import T22.RefOrbitFinish

namespace T22.WeakOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 75000000
set_option Elab.async false

theorem sufficient2 : enough 1 rootCaps2 zCaps2 bonus2 slopes2 groups2 lists2 = true :=
  by decide +kernel

theorem closed2 : Conclusion 1 :=
  finish storeOK2 rfl expenses2 pairsOK2 trisOK2 feesOK2 sufficient2

end T22.WeakOrbit
