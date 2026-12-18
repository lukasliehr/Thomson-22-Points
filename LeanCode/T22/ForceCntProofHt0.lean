import T22.ForceCntIdentityHt0
import T22.ForceCntSignHt0
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntHt0

theorem checkedHt0 : rowHt.Full false false :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowHt) (a := false) (b := false)
      (by decide : 0 < ForceBern.CntHt0.scale) identityHt0 ordered cone_ok)

end T22.ForceCnt
