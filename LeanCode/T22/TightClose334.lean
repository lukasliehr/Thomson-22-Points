import T22.TightJoin
import T22.TightRaw001
import T22.TightLocal334
import T22.TightSign334

namespace T22.TightCnt.Fit.V334
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip334
local notation "box" => T22.ForceBern.Clip334.box
local notation "scale" => T22.ForceBern.Clip334.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 16

theorem link : accepts box (source box R334.height)
    (grid box Raw.K001.height (span 3) (span 3) (span 4))
    slack R334.raw Raw.K001.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 3 3 4 box slack scale :=
  match_of (P := box) (h := R334.height) (l := Raw.K001.height)
    (X := slack) (Y := R334.raw) (Z := Raw.K001.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R334.denom) (zD := Raw.K001.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K001.identity R334.equality link

theorem good : Proven 3 3 4 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip334.ordered cone_ok

end T22.TightCnt.Fit.V334
