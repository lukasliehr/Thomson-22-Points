import T22.TightJoin
import T22.TightRaw111
import T22.TightLocal444
import T22.TightSign444

namespace T22.TightCnt.Fit.V444
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip444
local notation "box" => T22.ForceBern.Clip444.box
local notation "scale" => T22.ForceBern.Clip444.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 43368086899420177360298112034797668457031250000000000000000000000
def ay : ℕ := 36028797018963968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1

theorem link : accepts box (source box R444.height)
    (grid box Raw.K111.height (span 4) (span 4) (span 4))
    slack R444.raw Raw.K111.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 4 4 4 box slack scale :=
  match_of (P := box) (h := R444.height) (l := Raw.K111.height)
    (X := slack) (Y := R444.raw) (Z := Raw.K111.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R444.denom) (zD := Raw.K111.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K111.identity R444.equality link

theorem good : Proven 4 4 4 :=
  Fit.ordered (all := true) (by decide) (by decide : 0 < scale) equality ForceBern.Clip444.ordered cone_ok

end T22.TightCnt.Fit.V444
