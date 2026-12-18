import T22.ForcePlainIdentity515222
import T22.ForcePlainSign515222
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515222

theorem checked515222 (hw : w515 ∈ Two.witnesses) : Valid w515 2 2 2 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515222 ForceBern.Plain515222.ordered cone_ok)

end T22.ForcePlain
