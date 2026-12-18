import T22.TwoWholeL
import T22.TwoResidual11L
import T22.TwoSign11L
namespace T22.Two.Program.Verified11L
open ForceBern.Marked11L
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 661744490042422139897126953655970282852649688720703125000000000000
def ay : ℕ := 12179547679917015954617715259102961693798560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box Residual11L.height)
    (grid box WholeL.height (left false 1) (right false 1) mid)
    ForceBern.Marked11L.slack Residual11L.raw WholeL.raw ax ay az = true := by decide +kernel

theorem chart : Chart .minus false 1 1 :=
  T22.Two.Program.close (P := box) (h := Residual11L.height) (l := WholeL.height)
    (X := ForceBern.Marked11L.slack) (Y := Residual11L.raw) (Z := WholeL.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := Residual11L.denom) (zD := WholeL.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeL.realization Residual11L.equality linked sign cone_ok

end T22.Two.Program.Verified11L
