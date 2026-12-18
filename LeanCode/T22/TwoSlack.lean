import T22.TwoPSD
import T22.ForceLocal
import T22.RankForce
import T22.ForceBernGram

/-! Unmarked and paired slacks at the three 22-point endpoints. -/
noncomputable section
namespace T22.Two
open Finset CAP.Wsos Rank.Zonal Matrix

abbrev Mode := Fin 16
def block (w : Witness) (k : Mode) : Block :=
  w.blocks.getD k.val ⟨⟨0,0,0,0,0,0,0⟩,0,0⟩

def arg (x : ℝ) := (400*x+41)/359
def multiplier (w : Witness) (x : ℝ) :=
  ∑ i : Fin 15, (((w.force.getD i.val 0 : ℤ) : ℝ)/2^52) * tV (arg x) i.val

def zonal (w : Witness) (x : ℝ) :=
  ∑ k : Mode, weight w k.val * Rank.Zonal.P (k.val+1) x

abbrev Vec (b : Block) := Fin b.par.n → ℝ
def basis (b : Block) (k : Mode) (x : ℝ) : Vec b :=
  fun i => if i.val < 16-k.val then tV (arg x) i.val else 0
def pairing (b : Block) (f g : Vec b) : ℝ := f ⬝ᵥ b.matrix *ᵥ g

def root (w : Witness) (x y z : ℝ) :=
  ∑ k : Mode, let b := block w k
              Q k.val x y z * pairing b (basis b k x) (basis b k y)


def f (x : ℝ) := (Real.sqrt (2-2*x))⁻¹

def mass (w : Witness) := ∑ k : Mode, weight w k.val

def term (w : Witness) (x y z : ℝ) :=
  root w x y z + multiplier w x * (f y ^ 3 * (z-x*y))

def pair (w : Witness) (x : ℝ) :=
  f x - (term w x x 1 + term w x x 1) - 2*zonal w x

def slack (w : Witness) (x y z : ℝ) :=
  pair w x / 20 + pair w y / 20 + pair w z / 20 -
  (term w x y z + term w y x z + term w x z y + term w z x y +
   term w y z x + term w z y x) - (bound w + τ w + 22 * mass w / 1540)

end T22.Two
