import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal332
import T22.TightSign332

namespace T22.TightCnt.Fit.V332
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip332
local notation "box" => T22.ForceBern.Clip332.box
local notation "scale" => T22.ForceBern.Clip332.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 1392220733952358414083087388335176953909318742698255974400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R332.height)
    (grid box Raw.K000.height (span 3) (span 3) (span 2))
    slack R332.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 3 3 2 box slack scale :=
  match_of (P := box) (h := R332.height) (l := Raw.K000.height)
    (X := slack) (Y := R332.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R332.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R332.equality link

theorem good : Proven 3 3 2 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip332.ordered cone_ok

end T22.TightCnt.Fit.V332
