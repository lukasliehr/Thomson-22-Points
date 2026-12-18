import T22.TightJoin
import T22.TightRaw001
import T22.TightLocal234
import T22.TightSign234

namespace T22.TightCnt.Fit.V234
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip234
local notation "box" => T22.ForceBern.Clip234.box
local notation "scale" => T22.ForceBern.Clip234.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 16

theorem link : accepts box (source box R234.height)
    (grid box Raw.K001.height (span 2) (span 3) (span 4))
    slack R234.raw Raw.K001.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 2 3 4 box slack scale :=
  match_of (P := box) (h := R234.height) (l := Raw.K001.height)
    (X := slack) (Y := R234.raw) (Z := Raw.K001.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R234.denom) (zD := Raw.K001.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K001.identity R234.equality link

theorem good : Proven 2 3 4 :=
  Fit.unordered (by decide) (by decide : 0 < scale) equality ForceBern.Clip234.sign cone_ok

end T22.TightCnt.Fit.V234
