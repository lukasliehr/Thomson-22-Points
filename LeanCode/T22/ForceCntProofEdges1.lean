import T22.ForceCntIdentityEdges1
import T22.ForceCntSignEdges1
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntEdges1

theorem checkedEdges1 : rowEdges.Full false true :=
  Data.fromOrder (all := false) (by decide)
    (Data.viaCode (D := rowEdges) (a := false) (b := true)
      (by decide : 0 < ForceBern.CntEdges1.scale) identityEdges1 ordered cone_ok)

end T22.ForceCnt
