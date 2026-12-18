import T22.ForceCntIdentityEdges0
import T22.ForceCntSignEdges0
import T22.ForceCntChamber

namespace T22.ForceCnt
open ForceBern.CntEdges0

theorem checkedEdges0 : rowEdges.Full false false :=
  Data.fromOrder (all := true) (by decide)
    (Data.viaCode (D := rowEdges) (a := false) (b := false)
      (by decide : 0 < ForceBern.CntEdges0.scale) identityEdges0 ordered cone_ok)

end T22.ForceCnt
