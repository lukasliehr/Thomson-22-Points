import T22.ForceCntIdentityWide0
import T22.ForceCntSignWide0
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntWide0

theorem checkedWide0 : rowWide.Full false false :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowWide) (a := false) (b := false)
      (by decide : 0 < ForceBern.CntWide0.scale) identityWide0 ordered cone_ok)

end T22.ForceCnt
