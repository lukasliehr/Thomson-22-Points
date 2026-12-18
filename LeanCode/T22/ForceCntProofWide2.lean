import T22.ForceCntIdentityWide2
import T22.ForceCntSignWide2
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntWide2

theorem checkedWide2 : rowWide.Full true false :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowWide) (a := true) (b := false)
      (by decide : 0 < ForceBern.CntWide2.scale) identityWide2 ordered cone_ok)

end T22.ForceCnt
