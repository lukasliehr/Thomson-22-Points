import T22.TwoWholeU
import T22.TwoResidual11U
import T22.TwoSign11U
namespace T22.Two.Program.Verified11U
open ForceBern.Marked11U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 661744490042422139897126953655970282852649688720703125000000000000
def ay : ℕ := 12179547679917015954617715259102961693798560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual11U.height)
    (grid box WholeU.height (left false 1) (right false 1) mid)
    ForceBern.Marked11U.slack Residual11U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper false 1 1 :=
  T22.Two.Program.close (P := box) (h := Residual11U.height) (l := WholeU.height)
    (X := ForceBern.Marked11U.slack) (Y := Residual11U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual11U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization Residual11U.equality linked sign cone_ok

end T22.Two.Program.Verified11U
