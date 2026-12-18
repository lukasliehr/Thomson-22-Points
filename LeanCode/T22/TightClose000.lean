import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal000
import T22.TightSign000

namespace T22.TightCnt.Fit.V000
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip000
local notation "box" => T22.ForceBern.Clip000.box
local notation "scale" => T22.ForceBern.Clip000.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R000.height)
    (grid box Raw.K000.height (span 0) (span 0) (span 0))
    slack R000.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 0 0 0 box slack scale :=
  match_of (P := box) (h := R000.height) (l := Raw.K000.height)
    (X := slack) (Y := R000.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R000.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R000.equality link

theorem good : Proven 0 0 0 :=
  Fit.ordered (all := true) (by decide) (by decide : 0 < scale) equality ForceBern.Clip000.ordered cone_ok

end T22.TightCnt.Fit.V000
