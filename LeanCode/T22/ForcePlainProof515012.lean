import T22.ForcePlainIdentity515012
import T22.ForcePlainSign515012
import T22.ForcePlainMoved

namespace T22.ForcePlain
open ForceBern.Plain515012

theorem checked515012 (_hw : w515 ∈ Two.witnesses) : Valid w515 0 1 2 :=
  fixed_eq (by decide : 0 < scale) identity515012 sign cone_ok

end T22.ForcePlain
