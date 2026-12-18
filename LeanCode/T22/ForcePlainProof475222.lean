import T22.ForcePlainIdentity475222
import T22.ForcePlainSign475222
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475222

theorem checked475222 (hw : w475 ∈ Two.witnesses) : Valid w475 2 2 2 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity475222 ForceBern.Plain475222.ordered cone_ok)

end T22.ForcePlain
