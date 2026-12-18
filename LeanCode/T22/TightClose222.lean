import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal222
import T22.TightSign222

namespace T22.TightCnt.Fit.V222
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip222
local notation "box" => T22.ForceBern.Clip222.box
local notation "scale" => T22.ForceBern.Clip222.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 2593213196755123164659528785078184593299997491200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1

theorem link : accepts box (source box R222.height)
    (grid box Raw.K000.height (span 2) (span 2) (span 2))
    slack R222.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 2 2 2 box slack scale :=
  match_of (P := box) (h := R222.height) (l := Raw.K000.height)
    (X := slack) (Y := R222.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R222.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R222.equality link

theorem good : Proven 2 2 2 :=
  Fit.ordered (all := true) (by decide) (by decide : 0 < scale) equality ForceBern.Clip222.ordered cone_ok

end T22.TightCnt.Fit.V222
