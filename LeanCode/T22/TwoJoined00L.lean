import T22.TwoWholeL
import T22.TwoResidual00L
import T22.TwoSign00L
namespace T22.Two.Program.Verified00L
open ForceBern.Marked00L
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 36782986224113687689582384554754873155595074063484162252279929816722869873046875000000000000000000000000000000
def ay : ℕ := 194872762878672255273883444145647387100776960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual00L.height)
    (grid box WholeL.height (left false 0) (right false 0) mid)
    ForceBern.Marked00L.slack Residual00L.raw WholeL.raw ax ay az = true := by decide +kernel

theorem chart : Chart .minus false 0 0 :=
  T22.Two.Program.close (P := box) (h := Residual00L.height) (l := WholeL.height)
    (X := ForceBern.Marked00L.slack) (Y := Residual00L.raw) (Z := WholeL.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual00L.denom) (zD := WholeL.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeL.realization Residual00L.equality linked sign cone_ok

end T22.Two.Program.Verified00L
