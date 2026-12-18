import T22.ParamTensor
import T22.ParamAffine
import T22.PriceChartScalar

/-! A selected box uses the actual tensor. Each of the three univariate
price columns is repeated along its two complementary axes. -/
noncomputable section
namespace T22.Price.Chart.Tri
open CAP
namespace Patch
open Batch (scalar mass packedZ repeatZ)
abbrev Direction := Fin 3
def stride (a : Direction) := if a.val = 0 then 36 else if a.val = 1 then 6 else 1
def pos (a : Direction) (i : ℕ) : Input := ⟨i / stride a % 6, Nat.mod_lt _ (by decide)⟩

def selector (a : Direction) (r : Input) :=
  Nat.land (Cut.stripe (stride a) r.val) (ones 64 216)

def axis (a : Direction) (v : Vec) (j : ℕ) :=
  Lanes.add fun r : Input => scalar v (Nat.add (Nat.mul 6 j) r.val) * (selector a r:ℤ)

def budget (g : Weight) :=
  |g.fixed - errorCost g| + (mass g.a + mass g.b + mass g.c + mass g.d) * 2^28

def word (w : Bool) (g : Weight) (i j k : ℕ) :=
  repeatZ 216 (g.fixed-errorCost g) +
    axis 0 g.a (Edge.index w false i) + axis 1 g.b (Edge.index false w j) +
    axis 2 g.c (Edge.index false w k) + packedZ 216 (2^28) (Fit.column w i j k) g.d

def biased (w : Bool) (g : Weight) (i j k : ℕ) :=
  (word w g i j k + repeatZ 216 (2^63)).toNat

end Patch

def packed (w : Bool) (g : Weight) (i j k : ℕ) : Bool :=
  decide (Patch.budget g < 2^63) && frcN (Patch.biased w g i j k) passes

end T22.Price.Chart.Tri
