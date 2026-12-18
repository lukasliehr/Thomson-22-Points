import T22.ForceCntIdentityEdges3
import T22.ForceCntSignEdges3
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntEdges3

theorem checkedEdges3 : rowEdges.Full true true :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowEdges) (a := true) (b := true)
      (by decide : 0 < ForceBern.CntEdges3.scale) identityEdges3 ordered cone_ok)

end T22.ForceCnt
