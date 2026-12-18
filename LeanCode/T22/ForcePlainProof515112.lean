import T22.ForcePlainIdentity515112
import T22.ForcePlainSign515112
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515112

theorem checked515112 (hw : w515 ∈ Two.witnesses) : Valid w515 1 1 2 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515112 ForceBern.Plain515112.ordered cone_ok)

end T22.ForcePlain
