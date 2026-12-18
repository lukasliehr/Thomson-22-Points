import T22.ForcePlainIdentity515001
import T22.ForcePlainSign515001
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515001

theorem checked515001 (hw : w515 ∈ Two.witnesses) : Valid w515 0 0 1 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515001 ForceBern.Plain515001.ordered cone_ok)

end T22.ForcePlain
