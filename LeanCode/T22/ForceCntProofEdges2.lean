import T22.ForceCntIdentityEdges2
import T22.ForceCntSignEdges2
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntEdges2

theorem checkedEdges2 : rowEdges.Full true false :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowEdges) (a := true) (b := false)
      (by decide : 0 < ForceBern.CntEdges2.scale) identityEdges2 ordered cone_ok)

end T22.ForceCnt
