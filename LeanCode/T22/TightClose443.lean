import T22.TightJoin
import T22.TightRaw110
import T22.TightLocal443
import T22.TightSign443

namespace T22.TightCnt.Fit.V443
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip443
local notation "box" => T22.ForceBern.Clip443.box
local notation "scale" => T22.ForceBern.Clip443.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 11368683772161602973937988281250000000000000000000000
def ay : ℕ := 1354271752358844250109783067066368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1

theorem link : accepts box (source box R443.height)
    (grid box Raw.K110.height (span 4) (span 4) (span 3))
    slack R443.raw Raw.K110.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 4 4 3 box slack scale :=
  match_of (P := box) (h := R443.height) (l := Raw.K110.height)
    (X := slack) (Y := R443.raw) (Z := Raw.K110.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R443.denom) (zD := Raw.K110.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K110.identity R443.equality link

theorem good : Proven 4 4 3 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip443.ordered cone_ok

end T22.TightCnt.Fit.V443
