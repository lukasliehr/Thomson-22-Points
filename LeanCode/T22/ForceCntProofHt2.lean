import T22.ForceCntIdentityHt2
import T22.ForceCntSignHt2
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntHt2

theorem checkedHt2 : rowHt.Full true false :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowHt) (a := true) (b := false)
      (by decide : 0 < ForceBern.CntHt2.scale) identityHt2 ordered cone_ok)

end T22.ForceCnt
