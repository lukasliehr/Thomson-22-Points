import T22.ForcePlainIdentity475220
import T22.ForcePlainSign475220
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475220

theorem checked475220 (hw : w475 ∈ Two.witnesses) : Valid w475 2 2 0 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475220 ForceBern.Plain475220.ordered cone_ok)

end T22.ForcePlain
