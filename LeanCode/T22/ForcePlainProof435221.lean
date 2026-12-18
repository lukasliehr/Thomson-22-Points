import T22.ForcePlainIdentity435221
import T22.ForcePlainSign435221
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435221

theorem checked435221 (hw : w435 ∈ Two.witnesses) : Valid w435 2 2 1 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435221 ForceBern.Plain435221.ordered cone_ok)

end T22.ForcePlain
