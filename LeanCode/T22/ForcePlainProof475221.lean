import T22.ForcePlainIdentity475221
import T22.ForcePlainSign475221
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475221

theorem checked475221 (hw : w475 ∈ Two.witnesses) : Valid w475 2 2 1 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475221 ForceBern.Plain475221.ordered cone_ok)

end T22.ForcePlain
