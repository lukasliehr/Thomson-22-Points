import T22.RefOrbitAll3
import T22.RefOrbitFinish

namespace T22.WeakOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 75000000
set_option Elab.async false

theorem sufficient3 : enough 2 rootCaps3 zCaps3 bonus3 slopes3 groups3 lists3 = true :=
  by decide +kernel

theorem closed3 : Conclusion 2 :=
  finish storeOK3 rfl expenses3 pairsOK3 trisOK3 feesOK3 sufficient3

end T22.WeakOrbit
