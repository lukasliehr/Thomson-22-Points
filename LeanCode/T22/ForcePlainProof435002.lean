import T22.ForcePlainIdentity435002
import T22.ForcePlainSign435002
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435002

theorem checked435002 (hw : w435 ∈ Two.witnesses) : Valid w435 0 0 2 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435002 ForceBern.Plain435002.ordered cone_ok)

end T22.ForcePlain
