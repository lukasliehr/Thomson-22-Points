import T22.ForceCrossIdentityXXY
import T22.ForceCrossSignXXY
import T22.ForceCrossOrder

namespace T22.ForceCross
open Kind

theorem checkedXXY : SlackOK XXY :=
  permutationXXY (checked (by decide : 0 < ForceBern.CrossXXY.scale)
    identityXXY ForceBern.CrossXXY.ordered ForceBern.CrossXXY.cone_ok)

end T22.ForceCross
#print axioms T22.ForceCross.checkedXXY
