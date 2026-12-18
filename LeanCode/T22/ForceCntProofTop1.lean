import T22.ForceCntIdentityTop1
import T22.ForceCntSignTop1
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntTop1

theorem checkedTop1 : rowTop.Full false true :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowTop) (a := false) (b := true)
      (by decide : 0 < ForceBern.CntTop1.scale) identityTop1 ordered cone_ok)

end T22.ForceCnt
