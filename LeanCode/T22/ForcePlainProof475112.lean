import T22.ForcePlainIdentity475112
import T22.ForcePlainSign475112
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475112

theorem checked475112 (hw : w475 ∈ Two.witnesses) : Valid w475 1 1 2 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475112 ForceBern.Plain475112.ordered cone_ok)

end T22.ForcePlain
