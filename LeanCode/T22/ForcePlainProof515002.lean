import T22.ForcePlainIdentity515002
import T22.ForcePlainSign515002
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515002

theorem checked515002 (hw : w515 ∈ Two.witnesses) : Valid w515 0 0 2 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515002 ForceBern.Plain515002.ordered cone_ok)

end T22.ForcePlain
