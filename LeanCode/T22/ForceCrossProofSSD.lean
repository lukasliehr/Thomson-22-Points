import T22.ForceCrossIdentitySSD
import T22.ForceCrossSignSSD

namespace T22.ForceCross
open Kind

theorem checkedSSD : SlackOK SSD :=
  Code.verified SSD (by decide : 0 < ForceBern.CrossSSD.scale)
    identitySSD ForceBern.CrossSSD.gram_valid
end T22.ForceCross
#print axioms T22.ForceCross.checkedSSD
