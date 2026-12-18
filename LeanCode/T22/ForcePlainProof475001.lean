import T22.ForcePlainIdentity475001
import T22.ForcePlainSign475001
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475001

theorem checked475001 (hw : w475 ∈ Two.witnesses) : Valid w475 0 0 1 :=
  fromOrdered hw (all := false) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475001 ForceBern.Plain475001.ordered cone_ok)

end T22.ForcePlain
