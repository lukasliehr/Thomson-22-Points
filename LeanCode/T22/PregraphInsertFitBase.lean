import T22.PregraphCode
import T22.ForcePlainRadius

/-! Coordinates on nine intervals. Two ordinary edge ranges cover
the full product box. The three auxiliary rows give separate fits
for a retained contact, a rim product and an insertion. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open Finset CAP.Wsos
open T22.ForceCross (R cheb)
open T22.Pregraph.Data.Code (Pt price)

def span : Fin 9 → ForceBern.Span :=
  ![⟨-1000,-631⟩,⟨-631,-262⟩,⟨-262,106⟩,⟨106,475⟩,
    ⟨334,555⟩,⟨555,795⟩,⟨475,795⟩,⟨515,795⟩,⟨334,475⟩]

def key (i : Fin 9) := decide (4 ≤ i.val)
def coord (i : Fin 9) (t : ℝ) := 2*(span i).coord t - 1
def poly (l : List ℤ) (u : ℝ) :=
  ∑ j ∈ range l.length, ((l.getD j 0 : ℤ) : ℝ)/2^56 * tV u j

structure Difference where
  den : ℕ
  c : ℤ
  tail : List ℤ

def valR (i : Fin 9) (u : R) :=
  R.divide (R.int ((span i).l+(span i).h) + R.int (ForceBern.width (span i))*u) 2000

def atR (i : Fin 9) (u : R) :=
  let w := box (key i)
  R.divide (R.int ((span i).l+(span i).h-w.l-w.h) + R.int (ForceBern.width (span i))*u)
    (ForceBern.width w).toNat

def point (i : Fin 9) (u : R) : Pt := ⟨key i,valR i u,atR i u⟩

def Difference.code (d : Difference) (u : R) :=
  R.divide (R.int d.c + R.sum (fun j => R.int (d.tail.getD j 0) * cheb u (j+1))
    d.tail.length) d.den

def Difference.mass (d : Difference) :=
  ∑ j ∈ range d.tail.length, (d.tail.getD j 0).natAbs

def Difference.ValidFee (d : Difference) (M : ℕ) :=
  0 < d.den ∧ (d.mass : ℤ) ≤ d.c ∧ (d.c+(d.mass:ℤ))*10^12 ≤ (M:ℤ)*d.den

def Difference.ValidInv (d : Difference) (ε N : ℕ) :=
  0 < d.den ∧ (d.c.natAbs+d.mass)*2^56 ≤ ε*d.den ∧ ε*10^12 ≤ N*2^56

instance (d : Difference) (M : ℕ) : Decidable (d.ValidFee M) := by unfold Difference.ValidFee; infer_instance
instance (d : Difference) (ε N : ℕ) : Decidable (d.ValidInv ε N) := by unfold Difference.ValidInv; infer_instance

end T22.Pregraph.Insert.Fit
