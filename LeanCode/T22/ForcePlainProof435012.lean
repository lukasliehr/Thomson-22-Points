import T22.ForcePlainIdentity435012
import T22.ForcePlainSign435012
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain435012

theorem checked435012 (_hw : w435 ∈ Two.witnesses) : Valid w435 0 1 2 :=
  fixed_eq (by decide : 0 < scale) identity435012 sign cone_ok

end T22.ForcePlain
