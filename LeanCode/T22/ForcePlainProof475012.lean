import T22.ForcePlainIdentity475012
import T22.ForcePlainSign475012
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain475012

theorem checked475012 (_hw : w475 ∈ Two.witnesses) : Valid w475 0 1 2 :=
  fixed_eq (by decide : 0 < scale) identity475012 sign cone_ok

end T22.ForcePlain
