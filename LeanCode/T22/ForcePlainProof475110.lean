import T22.ForcePlainIdentity475110
import T22.ForcePlainSign475110
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475110

theorem checked475110 (hw : w475 ∈ Two.witnesses) : Valid w475 1 1 0 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475110 ForceBern.Plain475110.ordered cone_ok)

end T22.ForcePlain
