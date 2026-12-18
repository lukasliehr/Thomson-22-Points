import T22.ForceCrossIdentityDXX
import T22.ForceCrossSignDXX

namespace T22.ForceCross
open Kind

theorem checkedDXX : SlackOK DXX :=
  Code.verified DXX (by decide : 0 < ForceBern.CrossDXX.scale)
    identityDXX ForceBern.CrossDXX.gram_valid
end T22.ForceCross
#print axioms T22.ForceCross.checkedDXX
