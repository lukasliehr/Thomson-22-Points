import T22.ForceCntIdentityTop0
import T22.ForceCntSignTop0
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntTop0

theorem checkedTop0 : rowTop.Full false false :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowTop) (a := false) (b := false)
      (by decide : 0 < ForceBern.CntTop0.scale) identityTop0 ordered cone_ok)

end T22.ForceCnt
