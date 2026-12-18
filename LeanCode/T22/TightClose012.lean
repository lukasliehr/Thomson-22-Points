import T22.TightJoin
import T22.TightRaw000
import T22.TightLocal012
import T22.TightSign012

namespace T22.TightCnt.Fit.V012
open ForcePlain.Move (source accepts)
open Two.Program (grid)
open ForceBern.Clip012
local notation "box" => T22.ForceBern.Clip012.box
local notation "scale" => T22.ForceBern.Clip012.scale
open CAP.Bernstein

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def ax : ℕ := 444089209850062616169452667236328125
def ay : ℕ := 696110366976179207041543694167588476954659371349127987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 4294967296

theorem link : accepts box (source box R012.height)
    (grid box Raw.K000.height (span 0) (span 1) (span 2))
    slack R012.raw Raw.K000.raw ax ay az = true := by decide +kernel
theorem equality : LocalMatch 0 1 2 box slack scale :=
  match_of (P := box) (h := R012.height) (l := Raw.K000.height)
    (X := slack) (Y := R012.raw) (Z := Raw.K000.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := R012.denom) (zD := Raw.K000.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    Raw.K000.identity R012.equality link

theorem good : Proven 0 1 2 :=
  Fit.unordered (by decide) (by decide : 0 < scale) equality ForceBern.Clip012.sign cone_ok

end T22.TightCnt.Fit.V012
