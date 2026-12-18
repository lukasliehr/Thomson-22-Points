import T22.ForcePlainIdentity435222
import T22.ForcePlainSign435222
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435222

theorem checked435222 (hw : w435 ∈ Two.witnesses) : Valid w435 2 2 2 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435222 ForceBern.Plain435222.ordered cone_ok)

end T22.ForcePlain
