import T22.ForcePlainIdentity475002
import T22.ForcePlainSign475002
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475002

theorem checked475002 (hw : w475 ∈ Two.witnesses) : Valid w475 0 0 2 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475002 ForceBern.Plain475002.ordered cone_ok)

end T22.ForcePlain
