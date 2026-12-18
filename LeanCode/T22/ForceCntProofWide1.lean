import T22.ForceCntIdentityWide1
import T22.ForceCntSignWide1
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntWide1

theorem checkedWide1 : rowWide.Full false true :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowWide) (a := false) (b := true)
      (by decide : 0 < ForceBern.CntWide1.scale) identityWide1 ordered cone_ok)

end T22.ForceCnt
