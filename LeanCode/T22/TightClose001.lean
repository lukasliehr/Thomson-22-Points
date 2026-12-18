import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal001
import T22.TightSign001

namespace T22.TightCnt.Fit.V001
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip001
local notation "box" => T22.ForceBern.Clip001.box
local notation "scale" => T22.ForceBern.Clip001.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R001.height)
    (grid box Raw.K000.height (span 0) (span 0) (span 1))
    slack R001.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 0 0 1 box slack scale :=
  match_of (P := box) (h := R001.height) (l := Raw.K000.height)
    (X := slack) (Y := R001.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R001.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R001.equality link

theorem good : Proven 0 0 1 :=
  Fit.ordered (all := false) (by decide) (by decide : 0 < scale) equality ForceBern.Clip001.ordered cone_ok

end T22.TightCnt.Fit.V001
