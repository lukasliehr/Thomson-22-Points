import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal333
import T22.TightSign333

namespace T22.TightCnt.Fit.V333
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip333
local notation "box" => T22.ForceBern.Clip333.box
local notation "scale" => T22.ForceBern.Clip333.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 1392220733952358414083087388335176953909318742698255974400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R333.height)
    (grid box Raw.K000.height (span 3) (span 3) (span 3))
    slack R333.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 3 3 3 box slack scale :=
  match_of (P := box) (h := R333.height) (l := Raw.K000.height)
    (X := slack) (Y := R333.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R333.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R333.equality link

theorem good : Proven 3 3 3 :=
  Fit.ordered (all := true) (by decide) (by decide : 0 < scale) equality ForceBern.Clip333.ordered cone_ok

end T22.TightCnt.Fit.V333
