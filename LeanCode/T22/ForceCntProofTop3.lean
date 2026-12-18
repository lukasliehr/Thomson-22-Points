import T22.ForceCntIdentityTop3
import T22.ForceCntSignTop3
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntTop3

theorem checkedTop3 : rowTop.Full true true :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowTop) (a := true) (b := true)
      (by decide : 0 < ForceBern.CntTop3.scale) identityTop3 ordered cone_ok)

end T22.ForceCnt
