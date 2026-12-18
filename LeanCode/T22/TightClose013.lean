import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal013
import T22.TightSign013

namespace T22.TightCnt.Fit.V013
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip013
local notation "box" => T22.ForceBern.Clip013.box
local notation "scale" => T22.ForceBern.Clip013.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R013.height)
    (grid box Raw.K000.height (span 0) (span 1) (span 3))
    slack R013.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 0 1 3 box slack scale :=
  match_of (P := box) (h := R013.height) (l := Raw.K000.height)
    (X := slack) (Y := R013.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R013.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R013.equality link

theorem good : Proven 0 1 3 :=
  Fit.unordered (by decide) (by decide : 0 < scale) equality ForceBern.Clip013.sign cone_ok

end T22.TightCnt.Fit.V013
