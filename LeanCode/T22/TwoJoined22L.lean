import T22.TwoWholeL
import T22.TwoResidual22L
import T22.TwoSign22L
namespace T22.Two.Program.Verified22L
open ForceBern.Marked22L
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 30814879110195773648895647081358837096609626371446211123839020729064941406250000000000000
def ay : ℕ := 15224434599896269943272144073878702117248200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual22L.height)
    (grid box WholeL.height (left false 2) (right false 2) mid)
    ForceBern.Marked22L.slack Residual22L.raw WholeL.raw ax ay az = true := by decide +kernel

theorem chart : Chart .minus false 2 2 :=
  T22.Two.Program.close (P := box) (h := Residual22L.height) (l := WholeL.height)
    (X := ForceBern.Marked22L.slack) (Y := Residual22L.raw) (Z := WholeL.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual22L.denom) (zD := WholeL.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeL.realization Residual22L.equality linked sign cone_ok

end T22.Two.Program.Verified22L
