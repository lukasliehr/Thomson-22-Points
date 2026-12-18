import T22.TwoWholeC
import T22.TwoResidualC22C
import T22.TwoSignC22C
namespace T22.Two.Program.VerifiedC22C
open ForceBern.MarkedC22C
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 154074395550978868244478235406794185483048131857231055619195103645324707031250000000000000000000000000
def ay : ℕ := 1522443459989626994327214407387870211724820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box ResidualC22C.height)
    (grid box WholeC.height (left true 2) (right true 2) mid)
    ForceBern.MarkedC22C.slack ResidualC22C.raw WholeC.raw ax ay az = true := by decide +kernel

theorem chart : Chart .plus true 2 2 :=
  T22.Two.Program.close (P := box) (h := ResidualC22C.height) (l := WholeC.height)
    (X := ForceBern.MarkedC22C.slack) (Y := ResidualC22C.raw) (Z := WholeC.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := ResidualC22C.denom) (zD := WholeC.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeC.realization ResidualC22C.equality linked sign cone_ok

end T22.Two.Program.VerifiedC22C
