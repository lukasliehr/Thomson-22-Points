import T22.TwoWholeL
import T22.TwoResidual02L
import T22.TwoSign02L
namespace T22.Two.Program.Verified02L
open ForceBern.Marked02L
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 403896783473158044370805025424786549592681694775819778442382812500000000000000
def ay : ℕ := 608977383995850797730885762955148084689928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual02L.height)
    (grid box WholeL.height (left false 0) (right false 2) mid)
    ForceBern.Marked02L.slack Residual02L.raw WholeL.raw ax ay az = true := by decide +kernel

theorem chart : Chart .minus false 0 2 :=
  T22.Two.Program.close (P := box) (h := Residual02L.height) (l := WholeL.height)
    (X := ForceBern.Marked02L.slack) (Y := Residual02L.raw) (Z := WholeL.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual02L.denom) (zD := WholeL.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeL.realization Residual02L.equality linked sign cone_ok

end T22.Two.Program.Verified02L
