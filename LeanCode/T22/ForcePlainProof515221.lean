import T22.ForcePlainIdentity515221
import T22.ForcePlainSign515221
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515221

theorem checked515221 (hw : w515 ∈ Two.witnesses) : Valid w515 2 2 1 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515221 ForceBern.Plain515221.ordered cone_ok)

end T22.ForcePlain
