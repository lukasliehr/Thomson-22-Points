import T22.TwoWholeU
import T22.TwoResidual02U
import T22.TwoSign02U
namespace T22.Two.Program.Verified02U
open ForceBern.Marked02U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 403896783473158044370805025424786549592681694775819778442382812500000000000000
def ay : ℕ := 608977383995850797730885762955148084689928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual02U.height)
    (grid box WholeU.height (left false 0) (right false 2) mid)
    ForceBern.Marked02U.slack Residual02U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper false 0 2 :=
  T22.Two.Program.close (P := box) (h := Residual02U.height) (l := WholeU.height)
    (X := ForceBern.Marked02U.slack) (Y := Residual02U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual02U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization Residual02U.equality linked sign cone_ok

end T22.Two.Program.Verified02U
