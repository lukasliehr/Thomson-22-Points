import T22.ForceCntIdentityWide3
import T22.ForceCntSignWide3
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntWide3

theorem checkedWide3 : rowWide.Full true true :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowWide) (a := true) (b := true)
      (by decide : 0 < ForceBern.CntWide3.scale) identityWide3 ordered cone_ok)

end T22.ForceCnt
