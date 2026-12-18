import T22.ForceCntIdentityHt3
import T22.ForceCntSignHt3
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntHt3

theorem checkedHt3 : rowHt.Full true true :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowHt) (a := true) (b := true)
      (by decide : 0 < ForceBern.CntHt3.scale) identityHt3 ordered cone_ok)

end T22.ForceCnt
