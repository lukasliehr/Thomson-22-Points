import T22.ForceCntIdentityHt1
import T22.ForceCntSignHt1
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntHt1

theorem checkedHt1 : rowHt.Full false true :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowHt) (a := false) (b := true)
      (by decide : 0 < ForceBern.CntHt1.scale) identityHt1 ordered cone_ok)

end T22.ForceCnt
