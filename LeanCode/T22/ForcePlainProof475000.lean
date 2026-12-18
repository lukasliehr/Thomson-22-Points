import T22.ForcePlainIdentity475000
import T22.ForcePlainSign475000
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475000

theorem checked475000 (hw : w475 ∈ Two.witnesses) : Valid w475 0 0 0 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475000 ForceBern.Plain475000.ordered cone_ok)

end T22.ForcePlain
