import T22.TightJoin
import T22.TightRaw110
import T22.TightLocal442
import T22.TightSign442

namespace T22.TightCnt.Fit.V442
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip442
local notation "box" => T22.ForceBern.Clip442.box
local notation "scale" => T22.ForceBern.Clip442.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 11368683772161602973937988281250000000000000000000000
def ay : ℕ := 1354271752358844250109783067066368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1

theorem link : accepts box (source box R442.height)
    (grid box Raw.K110.height (span 4) (span 4) (span 2))
    slack R442.raw Raw.K110.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 4 4 2 box slack scale :=
  match_of (P := box) (h := R442.height) (l := Raw.K110.height)
    (X := slack) (Y := R442.raw) (Z := Raw.K110.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R442.denom) (zD := Raw.K110.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K110.identity R442.equality link

theorem good : Proven 4 4 2 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip442.ordered cone_ok

end T22.TightCnt.Fit.V442
