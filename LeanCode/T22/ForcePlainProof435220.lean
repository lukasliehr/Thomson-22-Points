import T22.ForcePlainIdentity435220
import T22.ForcePlainSign435220
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435220

theorem checked435220 (hw : w435 ∈ Two.witnesses) : Valid w435 2 2 0 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435220 ForceBern.Plain435220.ordered cone_ok)

end T22.ForcePlain
