import T22.MomentCubeBasis
import CAPNumeral.Hex

/-! Common columns for all surface tests. Normalized monomial words
and the corresponding homogeneous Bernstein words have independent
kernel checks. Neither representation is a trusted input. -/
noncomputable section
namespace T22.Moment.Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

def ok (a : Fin 3) (k w : ℕ) (u : Tile) :=
  T22.Rank.Symbolic.Poly.check params w 1 (column a (a+1) (a+2) k) && proves u w


end T22.Moment.Cube
