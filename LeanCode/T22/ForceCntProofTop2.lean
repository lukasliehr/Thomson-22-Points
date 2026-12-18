import T22.ForceCntIdentityTop2
import T22.ForceCntSignTop2
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntTop2

theorem checkedTop2 : rowTop.Full true false :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowTop) (a := true) (b := false)
      (by decide : 0 < ForceBern.CntTop2.scale) identityTop2 ordered cone_ok)

end T22.ForceCnt
