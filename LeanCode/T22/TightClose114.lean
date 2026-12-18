import T22.TightJoin
import T22.TightRaw001
import T22.TightLocal114
import T22.TightSign114

namespace T22.TightCnt.Fit.V114
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip114
local notation "box" => T22.ForceBern.Clip114.box
local notation "scale" => T22.ForceBern.Clip114.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 348055183488089603520771847083794238477329685674563993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 16

theorem link : accepts box (source box R114.height)
    (grid box Raw.K001.height (span 1) (span 1) (span 4))
    slack R114.raw Raw.K001.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 1 1 4 box slack scale :=
  match_of (P := box) (h := R114.height) (l := Raw.K001.height)
    (X := slack) (Y := R114.raw) (Z := Raw.K001.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R114.denom) (zD := Raw.K001.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K001.identity R114.equality link

theorem good : Proven 1 1 4 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip114.ordered cone_ok

end T22.TightCnt.Fit.V114
