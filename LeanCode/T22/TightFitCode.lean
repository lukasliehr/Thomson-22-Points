import T22.TightFitRest

/-! Proving an identity on a subinterval uses one univariate circuit.
Keep the original root coordinates in a single normalized fraction. -/
noncomputable section
namespace T22.TightCnt.Fit
open Finset
open T22.ForceCross (R cheb)
open T22.TightCnt.Data.Code (Pt price)

def valR (i : Fin 5) (u : R) :=
  R.divide (R.int ((span i).l+(span i).h) + R.int (ForceBern.width (span i))*u) 2000

def atR (i : Fin 5) (u : R) :=
  let w := box (key i)
  R.divide (R.int ((span i).l+(span i).h-w.l-w.h) + R.int (ForceBern.width (span i))*u)
    (ForceBern.width w).toNat

def point (i : Fin 5) (u : R) : Pt := ⟨key i,valR i u,atR i u⟩

def Difference.code (d : Difference) (u : R) :=
  R.divide (R.int d.c + R.sum (fun j => R.int (d.tail.getD j 0) * cheb u (j+1))
    d.tail.length) d.den

def Difference.mass (d : Difference) :=
  ∑ j ∈ range d.tail.length, (d.tail.getD j 0).natAbs

def Difference.ValidFee (d : Difference) :=
  0 < d.den ∧ (d.mass : ℤ) ≤ d.c ∧ (d.c+(d.mass:ℤ))*10^8 ≤ 12*d.den

def Difference.ValidInv (d : Difference) (ε : ℕ) :=
  0 < d.den ∧ (d.c.natAbs+d.mass)*2^56 ≤ ε*d.den ∧ ε*10^9 ≤ 4*2^56

instance (d : Difference) : Decidable d.ValidFee := by unfold Difference.ValidFee; infer_instance
instance (d : Difference) (ε : ℕ) : Decidable (d.ValidInv ε) := by unfold Difference.ValidInv; infer_instance

def exactFee (i : Fin 5) :=
  let u := R.onevar 0
  ForcePlain.zeroR (price rowTight (point i u) - ForcePlain.polyR (lower i) u - (feeRest i).code u)
def exactInv (i : Fin 5) :=
  let u := R.onevar 0
  ForcePlain.zeroR (TightCnt.poly (rowTight.inv (key i)).num (atR i u) -
    ForcePlain.polyR (inv i) u - (invRest i).code u)

end T22.TightCnt.Fit
