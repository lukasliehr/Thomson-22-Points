import T22.ForceCrossSigned
import T22.ForceCrossBernSXX

namespace T22.ForceCross
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identitySXX : (Code.triple SXX).agreesR ForceBern.CrossSXX.box
    ForceBern.CrossSXX.slack ForceBern.CrossSXX.scale = true := R.signedR_sound (by decide +kernel)

end T22.ForceCross
