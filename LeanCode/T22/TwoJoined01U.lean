import T22.TwoWholeU
import T22.TwoResidual01U
import T22.TwoSign01U
namespace T22.Two.Program.Verified01U
open ForceBern.Marked01U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 2646977960169688559588507814623881131410598754882812500000000000000
def ay : ℕ := 48718190719668063818470861036411846775194240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual01U.height)
    (grid box WholeU.height (left false 0) (right false 1) mid)
    ForceBern.Marked01U.slack Residual01U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper false 0 1 :=
  T22.Two.Program.close (P := box) (h := Residual01U.height) (l := WholeU.height)
    (X := ForceBern.Marked01U.slack) (Y := Residual01U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual01U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization Residual01U.equality linked sign cone_ok

end T22.Two.Program.Verified01U
