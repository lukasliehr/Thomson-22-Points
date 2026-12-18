import T22.TwoWholeU
import T22.TwoResidual12U
import T22.TwoSign12U
namespace T22.Two.Program.Verified12U
open ForceBern.Marked12U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 100974195868289511092701256356196637398170423693954944610595703125000000000000
def ay : ℕ := 152244345998962699432721440738787021172482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual12U.height)
    (grid box WholeU.height (left false 1) (right false 2) mid)
    ForceBern.Marked12U.slack Residual12U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper false 1 2 :=
  T22.Two.Program.close (P := box) (h := Residual12U.height) (l := WholeU.height)
    (X := ForceBern.Marked12U.slack) (Y := Residual12U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual12U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization Residual12U.equality linked sign cone_ok

end T22.Two.Program.Verified12U
