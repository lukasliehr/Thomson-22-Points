import T22.ForcePlainIdentity515111
import T22.ForcePlainSign515111
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515111

theorem checked515111 (hw : w515 ∈ Two.witnesses) : Valid w515 1 1 1 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity515111 ForceBern.Plain515111.ordered cone_ok)

end T22.ForcePlain
