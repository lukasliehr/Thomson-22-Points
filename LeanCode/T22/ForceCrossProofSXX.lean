import T22.ForceCrossIdentitySXX
import T22.ForceCrossSignSXX

namespace T22.ForceCross
open Kind

theorem checkedSXX : SlackOK SXX :=
  Code.verified SXX (by decide : 0 < ForceBern.CrossSXX.scale)
    identitySXX ForceBern.CrossSXX.gram_valid
end T22.ForceCross
#print axioms T22.ForceCross.checkedSXX
