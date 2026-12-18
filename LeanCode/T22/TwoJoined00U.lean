import T22.TwoWholeU
import T22.TwoResidual00U
import T22.TwoSign00U
namespace T22.Two.Program.Verified00U
open ForceBern.Marked00U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 36782986224113687689582384554754873155595074063484162252279929816722869873046875000000000000000000000000000000
def ay : ℕ := 194872762878672255273883444145647387100776960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual00U.height)
    (grid box WholeU.height (left false 0) (right false 0) mid)
    ForceBern.Marked00U.slack Residual00U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper false 0 0 :=
  T22.Two.Program.close (P := box) (h := Residual00U.height) (l := WholeU.height)
    (X := ForceBern.Marked00U.slack) (Y := Residual00U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual00U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization Residual00U.equality linked sign cone_ok

end T22.Two.Program.Verified00U
