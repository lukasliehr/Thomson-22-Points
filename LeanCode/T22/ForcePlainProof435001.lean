import T22.ForcePlainIdentity435001
import T22.ForcePlainSign435001
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435001

theorem checked435001 (hw : w435 ∈ Two.witnesses) : Valid w435 0 0 1 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435001 ForceBern.Plain435001.ordered cone_ok)

end T22.ForcePlain
