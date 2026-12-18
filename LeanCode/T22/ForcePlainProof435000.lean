import T22.ForcePlainIdentity435000
import T22.ForcePlainSign435000
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435000

theorem checked435000 (hw : w435 ∈ Two.witnesses) : Valid w435 0 0 0 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435000 ForceBern.Plain435000.ordered cone_ok)

end T22.ForcePlain
