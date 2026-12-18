import T22.ForcePlainIdentity475111
import T22.ForcePlainSign475111
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475111

theorem checked475111 (hw : w475 ∈ Two.witnesses) : Valid w475 1 1 1 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475111 ForceBern.Plain475111.ordered cone_ok)

end T22.ForcePlain
