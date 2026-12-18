import T22.ForceCrossSigned
import T22.ForceCrossBernDXX

namespace T22.ForceCross
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identityDXX : (Code.triple DXX).agreesR ForceBern.CrossDXX.box
    ForceBern.CrossDXX.slack ForceBern.CrossDXX.scale = true := R.signedR_sound (by decide +kernel)

end T22.ForceCross
