import T22.TwoWholeU
import T22.TwoResidual22U
import T22.TwoSign22U
namespace T22.Two.Program.Verified22U
open ForceBern.Marked22U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 30814879110195773648895647081358837096609626371446211123839020729064941406250000000000000
def ay : ℕ := 15224434599896269943272144073878702117248200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual22U.height)
    (grid box WholeU.height (left false 2) (right false 2) mid)
    ForceBern.Marked22U.slack Residual22U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper false 2 2 :=
  T22.Two.Program.close (P := box) (h := Residual22U.height) (l := WholeU.height)
    (X := ForceBern.Marked22U.slack) (Y := Residual22U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual22U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization Residual22U.equality linked sign cone_ok

end T22.Two.Program.Verified22U
