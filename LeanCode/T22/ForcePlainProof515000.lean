import T22.ForcePlainIdentity515000
import T22.ForcePlainSign515000
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515000

theorem checked515000 (hw : w515 ∈ Two.witnesses) : Valid w515 0 0 0 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515000 ForceBern.Plain515000.ordered cone_ok)

end T22.ForcePlain
