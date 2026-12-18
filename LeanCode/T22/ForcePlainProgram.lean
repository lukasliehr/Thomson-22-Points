import T22.ForcePlainBridge

/-! Rational programs for the ten distinct product interval triples.
Each endpoint uses the same angular matrix as its diagonal comparison. -/
namespace T22.ForcePlain
noncomputable section
open Two
open ForceCross.Code (sigma sigma_val)
open ForceCross (R)
open ForceBern

structure Pt where
  i : Index
  x : R
  v : R
  a : R

def pt (i : Index) (x : R) : Pt :=
  let r := R.int (span i).l + R.int (ForceBern.width (span i)) * x
  ⟨i, R.divide r 1000, R.divide (R.nat 2*r + R.nat 205) 1795, R.nat 2*x - R.nat 1⟩

def Ok (x : Pt) (u v t : ℝ) : Prop :=
  x.v.val u v t = Two.arg (x.x.val u v t) ∧ x.a.val u v t = coord x.i (x.x.val u v t)

theorem pt_val (i : Index) (x : R) (u v t : ℝ) :
    (pt i x).x.val u v t = ForceBern.arg (span i) (x.val u v t) := by
  simp [pt, ForceBern.arg,R.val_div _ _ (by decide : 0 < 1000)]

theorem pt_ok (i : Index) (x : R) (u v t : ℝ) : Ok (pt i x) u v t :=
  have hw : (ForceBern.width (span i) : ℝ) ≠ 0 :=
    (show (0:ℝ) < ForceBern.width (span i) by exact_mod_cast width i).ne'
  by
    simp only [Ok,Two.arg,coord,ForceBern.Span.coord,pt,
      R.val_div _ _ (by decide : 0 < 1000),
      R.val_div _ _ (by decide : 0 < 1795),R.val_sub,R.val_add,R.val_mul,R.val_int,R.val_nat,
      Nat.cast_ofNat,Nat.cast_one]
    constructor
    · ring
    · rw [show ∀ z : ℝ, 1000 * (z/1000) = z from fun _ => by ring,
        add_sub_cancel_left, mul_div_cancel_left₀ _ hw]

def normR' (w : Witness) :=
  sigma 15 fun j => s52 |w.force.getD j.val 0|

theorem normR'_val (w : Witness) (u v t : ℝ) : (normR' w).val u v t = norm w := by
  simp [normR', norm,abs_div]

def correctionR (w : Witness) (x y z : Pt) :=
  multR w x.v * (polyR (inv y.i) y.a * (z.x-x.x*y.x)) +
    normR' w * s56 (err y.i)

def workR (w : Witness) (x y z : Pt) :=
  R.nat 2 * rootR w x.x y.x z.x x.v y.v +
    correctionR w x y z + correctionR w y x z

def debitR (w : Witness) :=
  R.divide (R.nat w.bound) (2^52) + s52 w.tau +
    R.divide (R.nat 22 * sigma 16 (fun n => weightR w n.val)) 1540

def plane (w : Witness) (x y z : Pt) :=
  polyR (rad w x.i) x.a + polyR (rad w y.i) y.a + polyR (rad w z.i) z.a -
    (workR w x y z + workR w y z x + workR w z x y) - debitR w

def triple (w : Witness) (i j k : Index) :=
  plane w (pt i (R.onevar 0)) (pt j (R.onevar 1)) (pt k (R.onevar 2))

variable {x y z : Pt} {u v t : ℝ}
theorem corr_eq (w : Witness) (z : Pt) (hx : Ok x u v t) (hy : Ok y u v t) :
    (correctionR w x y z).val u v t = correction w y.i
      (x.x.val u v t) (y.x.val u v t) (z.x.val u v t) := by
  simp only [correctionR, correction,R.val_mul,R.val_add,R.val_sub,
    mult_val w hx.1,poly_val,hy.2,normR'_val,s56_val,Int.cast_natCast]

theorem work_eq (w : Witness) (z : Pt) (hx : Ok x u v t) (hy : Ok y u v t) :
    (workR w x y z).val u v t = work w x.i y.i
      (x.x.val u v t) (y.x.val u v t) (z.x.val u v t) := by
  simp only [workR,work,R.val_add,R.val_mul,R.val_nat,Nat.cast_ofNat,
    root_val _ _ _ _ hx.1 hy.1,corr_eq _ _ hx hy,corr_eq _ _ hy hx]

theorem debit_eq (w : Witness) (u v t : ℝ) :
    (debitR w).val u v t = bound w + τ w + 22 * mass w / 1540 := by
  simp only [debitR,bound,τ,mass,R.val_add,R.val_div _ _ (show 0 < (2^52:ℕ) by decide),
    R.val_div _ _ (by decide : 0 < 1540),R.val_nat,R.val_mul,s52_val,
    sigma_val,weight_val,Nat.cast_pow,Nat.cast_ofNat]

theorem plane_eq (w : Witness) (hx : Ok x u v t) (hy : Ok y u v t) (hz : Ok z u v t) :
    (plane w x y z).val u v t = plain w x.i y.i z.i
      (x.x.val u v t) (y.x.val u v t) (z.x.val u v t) := by
  simp only [plane,plain,R.val_sub,R.val_add,work_eq _ _ hx hy,
    work_eq _ _ hy hz,work_eq _ _ hz hx,poly_val,hx.2,hy.2,hz.2,debit_eq]

theorem triple_eq (w : Witness) (i j k : Index) (u v t : ℝ) :
    (triple w i j k).val u v t =
      plain w i j k (ForceBern.arg (span i) u) (ForceBern.arg (span j) v) (ForceBern.arg (span k) t) := by
  simp only [triple,plane_eq _ (pt_ok _ _ u v t) (pt_ok _ _ u v t) (pt_ok _ _ u v t),
    pt_val,R.val_var]
  rfl

end
end T22.ForcePlain
