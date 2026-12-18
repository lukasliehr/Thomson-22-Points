import T22.TwoWholeU
import T22.TwoResidualC22U
import T22.TwoSignC22U
namespace T22.Two.Program.VerifiedC22U
open ForceBern.MarkedC22U
open ForcePlain.Move (source accepts)
open CAP.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def ax : ℕ := 30814879110195773648895647081358837096609626371446211123839020729064941406250000000000000
def ay : ℕ := 15224434599896269943272144073878702117248200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def az : ℕ := 1441237924662543

theorem linked : accepts box (source box ResidualC22U.height)
    (grid box WholeU.height (left true 2) (right true 2) mid)
    ForceBern.MarkedC22U.slack ResidualC22U.raw WholeU.raw ax ay az = true := by decide +kernel

theorem chart : Chart .upper true 2 2 :=
  T22.Two.Program.close (P := box) (h := ResidualC22U.height) (l := WholeU.height)
    (X := ForceBern.MarkedC22U.slack) (Y := ResidualC22U.raw) (Z := WholeU.raw)
    (A := ax) (B := ay) (C := az)
    (xD := scale) (yD := ResidualC22U.denom) (zD := WholeU.denom)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    WholeU.realization ResidualC22U.equality linked sign cone_ok

end T22.Two.Program.VerifiedC22U
