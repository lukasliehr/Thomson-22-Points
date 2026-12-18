import T22.TightJoin
import T22.TightRaw110
import T22.TightLocal441
import T22.TightSign441

namespace T22.TightCnt.Fit.V441
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip441
local notation "box" => T22.ForceBern.Clip441.box
local notation "scale" => T22.ForceBern.Clip441.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 11368683772161602973937988281250000000000000000000000
def ay : ℕ := 677135876179422125054891533533184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1

theorem link : accepts box (source box R441.height)
    (grid box Raw.K110.height (span 4) (span 4) (span 1))
    slack R441.raw Raw.K110.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 4 4 1 box slack scale :=
  match_of (P := box) (h := R441.height) (l := Raw.K110.height)
    (X := slack) (Y := R441.raw) (Z := Raw.K110.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R441.denom) (zD := Raw.K110.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K110.identity R441.equality link

theorem good : Proven 4 4 1 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip441.ordered cone_ok

end T22.TightCnt.Fit.V441
