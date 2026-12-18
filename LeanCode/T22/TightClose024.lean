import T22.TightJoin
import T22.TightRaw001
import T22.TightLocal024
import T22.TightSign024

namespace T22.TightCnt.Fit.V024
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip024
local notation "box" => T22.ForceBern.Clip024.box
local notation "scale" => T22.ForceBern.Clip024.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 348055183488089603520771847083794238477329685674563993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 16

theorem link : accepts box (source box R024.height)
    (grid box Raw.K001.height (span 0) (span 2) (span 4))
    slack R024.raw Raw.K001.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 0 2 4 box slack scale :=
  match_of (P := box) (h := R024.height) (l := Raw.K001.height)
    (X := slack) (Y := R024.raw) (Z := Raw.K001.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R024.denom) (zD := Raw.K001.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K001.identity R024.equality link

theorem good : Proven 0 2 4 :=
  Fit.unordered (by decide) (by decide : 0 < scale) equality ForceBern.Clip024.sign cone_ok

end T22.TightCnt.Fit.V024
