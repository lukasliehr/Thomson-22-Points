import T22.ForcePlainIdentity515220
import T22.ForcePlainSign515220
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515220

theorem checked515220 (hw : w515 ∈ Two.witnesses) : Valid w515 2 2 0 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515220 ForceBern.Plain515220.ordered cone_ok)

end T22.ForcePlain
