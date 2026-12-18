import T22.TwoProgram

/-! Each interval-dependent polynomial omits the three Gram roots
already charged to the common angular calculation. All equalities
use the actual pair products as coordinates. -/
noncomputable section
namespace T22.Two.Program
open ForcePlain
open ForceCross (R)

def slopeR (i : Index) (a : R) : R :=
  polyR (inv i) (localR i a)

theorem slopeR_eq (i : Index) (a : R) (x y z : ℝ) :
    (slopeR i a).val x y z = slope i (a.val x y z) := by
  rw [slopeR,poly_val,local_val,slope]

def termR (w : Witness) (i : Index) (p q r : R) : R :=
  multR w (normR p) * (slopeR i q * (r-p*q)) + normR' w * s56 (err i)

theorem termR_eq (w : Witness) (i : Index) (p q r : R) (x y z : ℝ) :
    (termR w i p q r).val x y z =
      correction w i (p.val x y z) (q.val x y z) (r.val x y z) := by
  simp only [termR,correction,R.val_add,R.val_mul,R.val_sub,slopeR_eq,slope,
    mult_val _ (norm_val _ _ _ _),normR'_val,s56_val,Int.cast_natCast]

def radialR (w : Witness) (i j : Index) (t a b : R) : R :=
  polyR (rad w 2) (localR 2 t) + polyR (rad w i) (localR i a) +
    polyR (rad w j) (localR j b) -
    ((termR w i t a b + termR w 2 a t b) +
     (termR w j a b t + termR w i b a t) +
     (termR w 2 b t a + termR w j t b a)) - debitR w

theorem radialR_eq (w : Witness) (i j : Index) (t a b : R) (x y z : ℝ) :
    (radialR w i j t a b).val x y z =
      plain w 2 i j (t.val x y z) (a.val x y z) (b.val x y z) +
        Move.kernel w (t.val x y z) (a.val x y z) (b.val x y z) := by
  simp only [radialR,R.val_add,R.val_sub,termR_eq,debit_eq,poly_val,local_val,
    plain,work,Move.kernel]
  ring

def shiftR (w : Witness) (i j : Index) (t a b : R) (χ : ℕ) : R :=
  s52 w.opening * ((b-t*a)*slopeR i a + (a-t*b)*slopeR j b +
    R.divide (R.nat 2*(R.nat 1-t^2)) 20 * slopeR 2 t) +
    s52 w.charge * (R.nat χ - R.divide (R.nat 1) 20) - R.divide (R.nat 1) (10^8)

theorem shiftR_eq (w : Witness) (i j : Index) (t a b : R) (χ : ℕ) (x y z : ℝ) :
    (shiftR w i j t a b χ).val x y z =
      adjustP w i j (t.val x y z) (a.val x y z) (b.val x y z) χ := by
  simp only [shiftR,adjustP,R.val_add,R.val_sub,R.val_mul,R.val_pow,s52_val,slopeR_eq,
    R.val_div _ _ (show 0 < 20 by decide), R.val_div _ _ (show 0 < 10^8 by decide),
    R.val_nat,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]

def tiltR (w : Witness) (i j : Index) (a b : R) : R :=
  s52 w.normal * R.divide (R.nat (Nat.sqrt (10^36 / (10^6-w.endpoint.natAbs^2)))) (10^15) *
    (slopeR i a + slopeR j b)

theorem tiltR_eq (w : Witness) (i j : Index) (a b : R) (x y z : ℝ) :
    (tiltR w i j a b).val x y z = adjustQ w i j (a.val x y z) (b.val x y z) := by
  simp only [tiltR,adjustQ,base,R.val_add,R.val_mul,s52_val,slopeR_eq,
    R.val_div _ _ (show 0 < 10^15 by decide),R.val_nat,Nat.cast_pow,Nat.cast_ofNat]

def variableR (w : Witness) (i j : Index) (t a b : R) (χ : ℕ) : R :=
  radialR w i j t a b + R.nat 77 * s52 w.tau +
    polyR (feePoly w) (R.divide (R.nat 1000*t - R.nat 475) 40) + shiftR w i j t a b χ

theorem variableR_eq (w : Witness) (i j : Index) (t a b : R) (χ : ℕ) (x y z : ℝ) :
    (variableR w i j t a b χ).val x y z =
      variableP w i j (t.val x y z) (a.val x y z) (b.val x y z) χ := by
  simp only [variableR,variableP,τ,R.val_add,R.val_sub,R.val_mul,radialR_eq,s52_val,
    poly_val,R.val_div _ _ (show 0 < 40 by decide),R.val_nat,Nat.cast_ofNat,shiftR_eq]

def extraR (k : Kind) (i j : Index) (t a b : R) (χ : ℕ) : R :=
  combineR k (blendR t (fun w => variableR w i j t a b χ))
    (blendR t (fun w => tiltR w i j a b)) (detR t a b)

theorem extraR_eq (k : Kind) (i j : Index) (t a b : R) (χ : ℕ) (x y z : ℝ) :
    (extraR k i j t a b χ).val x y z =
      extra k i j (t.val x y z) (a.val x y z) (b.val x y z) χ := by
  simp only [extraR,extra,combineR_eq,blendR_eq,variableR_eq,tiltR_eq,detR_eq]

end T22.Two.Program
