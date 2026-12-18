import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal113
import T22.TightSign113

namespace T22.TightCnt.Fit.V113
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip113
local notation "box" => T22.ForceBern.Clip113.box
local notation "scale" => T22.ForceBern.Clip113.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R113.height)
    (grid box Raw.K000.height (span 1) (span 1) (span 3))
    slack R113.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 1 1 3 box slack scale :=
  match_of (P := box) (h := R113.height) (l := Raw.K000.height)
    (X := slack) (Y := R113.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R113.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R113.equality link

theorem good : Proven 1 1 3 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip113.ordered cone_ok

end T22.TightCnt.Fit.V113
