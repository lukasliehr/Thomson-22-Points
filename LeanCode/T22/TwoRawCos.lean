import T22.TwoRawCheck

/-! Start the positive-frequency recursion at mode one. In mode zero,
multiplying the identically zero sine by the determinant would inflate
the syntactic degree by one through the subsequent recurrence. -/
noncomputable section
namespace T22.Two.Program
open ForceCross (R)
open ForceCross.Code (sigma sigma_val)
open T22.ForcePlain
open FeeFit (borderR border_val)
open CAP.Bernstein

def first (x d : R) : ℕ → R × R
  | 0 => (x,R.nat 1)
  | k+1 => let r := first x d k
           (x*r.1-d*r.2,r.1+x*r.2)

theorem first_eq (e d : R) (x y z : ℝ) (k : ℕ) :
    ((first e d k).1.val x y z,(first e d k).2.val x y z) =
      wave (e.val x y z) (d.val x y z) (k+1) := by
  induction k with
  | zero => simp [first,wave]
  | succ k ih =>
    rw [first,wave,←ih]
    simp

def realPart (e d : R) : ℕ → R
  | 0 => R.nat 1
  | k+1 => (first e d k).1

theorem real_eq (e d : R) (x y z : ℝ) (k : ℕ) :
    (realPart e d k).val x y z = (wave (e.val x y z) (d.val x y z) k).1 := by
  cases k with
  | zero => simp [realPart,wave]
  | succ k => exact congrArg Prod.fst (first_eq e d x y z k)

def reShort (w : Witness) (m : Mode) (t a b : R) :=
  realPart (b-t*a) (detR t a b) m.val * borderR w m 0 a

theorem reShort_eq (w : Witness) (m : Mode) (t a b : R) (x y z : ℝ) :
    (reShort w m t a b).val x y z = inphase w m (t.val x y z) (a.val x y z) (b.val x y z) := by
  simp only [reShort,R.val_mul,real_eq,R.val_sub,detR_eq,border_val,inphase]

def cosShort (w : Witness) :=
  let a := R.onevar 0
  let b := R.onevar 1
  let t := R.onevar 2
  Move.common w - sigma 16 (fun m => reShort w m t a b) - sigma 16 (fun m => reShort w m t b a)

theorem cosShort_eq (w : Witness) (x y z : ℝ) :
    (cosShort w).val x y z = cosine w z x y := by
  have e : Move.kernel w x y z = Move.kernel w z x y := by unfold Move.kernel; ring
  simp only [cosShort, R.val_sub,Move.common_val,e,sigma_val,reShort_eq,R.val_var,cosine]
  rfl

theorem fromShort {w : Witness} {p : Params} {s d : ℕ} (hd : 0 < d)
    (h : (cosShort w).agreesR p s d = true) (x y z : ℝ) :
    cosine w z x y = pEval p s x y z / (d:ℝ) := by
  rw [← R.agreesR_sound hd h, cosShort_eq]

end T22.Two.Program
