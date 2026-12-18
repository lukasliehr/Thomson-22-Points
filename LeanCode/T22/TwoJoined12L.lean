import T22.TwoWholeL
import T22.TwoResidual12L
import T22.TwoSign12L
namespace T22.Two.Program.Verified12L
open ForceBern.Marked12L
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 100974195868289511092701256356196637398170423693954944610595703125000000000000
def ay : ℕ := 152244345998962699432721440738787021172482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual12L.height)
    (grid box WholeL.height (left false 1) (right false 2) mid)
    ForceBern.Marked12L.slack Residual12L.raw WholeL.raw ax ay az = true := by decide +kernel

theorem chart : Chart .minus false 1 2 :=
  T22.Two.Program.close (P := box) (h := Residual12L.height) (l := WholeL.height)
    (X := ForceBern.Marked12L.slack) (Y := Residual12L.raw) (Z := WholeL.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual12L.denom) (zD := WholeL.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeL.realization Residual12L.equality linked sign cone_ok

end T22.Two.Program.Verified12L
