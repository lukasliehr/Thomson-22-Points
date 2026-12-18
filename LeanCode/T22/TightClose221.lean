import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal221
import T22.TightSign221

namespace T22.TightCnt.Fit.V221
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip221
local notation "box" => T22.ForceBern.Clip221.box
local notation "scale" => T22.ForceBern.Clip221.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 21243602507817968964890859807360488188313579447910400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 32768

theorem link : accepts box (source box R221.height)
    (grid box Raw.K000.height (span 2) (span 2) (span 1))
    slack R221.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 2 2 1 box slack scale :=
  match_of (P := box) (h := R221.height) (l := Raw.K000.height)
    (X := slack) (Y := R221.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R221.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R221.equality link

theorem good : Proven 2 2 1 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip221.ordered cone_ok

end T22.TightCnt.Fit.V221
