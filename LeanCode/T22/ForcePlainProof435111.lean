import T22.ForcePlainIdentity435111
import T22.ForcePlainSign435111
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435111

theorem checked435111 (hw : w435 ∈ Two.witnesses) : Valid w435 1 1 1 :=
  fromOrdered hw (all := true) (by decide)
    (T22.ForcePlain.ordered_eq (by decide : 0 < scale) identity435111 ForceBern.Plain435111.ordered cone_ok)

end T22.ForcePlain
