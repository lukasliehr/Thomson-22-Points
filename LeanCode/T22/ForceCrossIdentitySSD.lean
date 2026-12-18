import T22.ForceCrossSigned
import T22.ForceCrossBernSSD

namespace T22.ForceCross
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identitySSD : (Code.triple SSD).agreesR ForceBern.CrossSSD.box
    ForceBern.CrossSSD.slack ForceBern.CrossSSD.scale = true := R.signedR_sound (by decide +kernel)

end T22.ForceCross
