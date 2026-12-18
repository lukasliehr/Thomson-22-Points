import T22.TwoWholeL
import T22.TwoResidual01L
import T22.TwoSign01L
namespace T22.Two.Program.Verified01L
open ForceBern.Marked01L
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 2646977960169688559588507814623881131410598754882812500000000000000
def ay : ℕ := 48718190719668063818470861036411846775194240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual01L.height)
    (grid box WholeL.height (left false 0) (right false 1) mid)
    ForceBern.Marked01L.slack Residual01L.raw WholeL.raw ax ay az = true := by decide +kernel

theorem chart : Chart .minus false 0 1 :=
  T22.Two.Program.close (P := box) (h := Residual01L.height) (l := WholeL.height)
    (X := ForceBern.Marked01L.slack) (Y := Residual01L.raw) (Z := WholeL.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual01L.denom) (zD := WholeL.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeL.realization Residual01L.equality linked sign cone_ok

end T22.Two.Program.Verified01L
