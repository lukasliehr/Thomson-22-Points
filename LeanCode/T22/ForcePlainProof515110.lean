import T22.ForcePlainIdentity515110
import T22.ForcePlainSign515110
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515110

theorem checked515110 (hw : w515 ∈ Two.witnesses) : Valid w515 1 1 0 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515110 ForceBern.Plain515110.ordered cone_ok)

end T22.ForcePlain
