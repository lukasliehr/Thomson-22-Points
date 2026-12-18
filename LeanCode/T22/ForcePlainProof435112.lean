import T22.ForcePlainIdentity435112
import T22.ForcePlainSign435112
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435112

theorem checked435112 (hw : w435 ∈ Two.witnesses) : Valid w435 1 1 2 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435112 ForceBern.Plain435112.ordered cone_ok)

end T22.ForcePlain
