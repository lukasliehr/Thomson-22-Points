import T22.TightJoin
import T22.TightRaw001
import T22.TightLocal224
import T22.TightSign224

namespace T22.TightCnt.Fit.V224
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip224
local notation "box" => T22.ForceBern.Clip224.box
local notation "scale" => T22.ForceBern.Clip224.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 3637978807091712951660156250000000000000
def ay : ℕ := 87013795872022400880192961770948559619332421418640998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1

theorem link : accepts box (source box R224.height)
    (grid box Raw.K001.height (span 2) (span 2) (span 4))
    slack R224.raw Raw.K001.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 2 2 4 box slack scale :=
  match_of (P := box) (h := R224.height) (l := Raw.K001.height)
    (X := slack) (Y := R224.raw) (Z := Raw.K001.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R224.denom) (zD := Raw.K001.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K001.identity R224.equality link

theorem good : Proven 2 2 4 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip224.ordered cone_ok

end T22.TightCnt.Fit.V224
