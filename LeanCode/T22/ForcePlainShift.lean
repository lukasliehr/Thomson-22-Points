import T22.ForcePlainProgram
import T22.ForcePlainMove

/-! One angular identity is reused on all ten affine changes of variables
belonging to each of the endpoint matrices. -/
namespace T22.ForcePlain.Move
open Two
open CAP CAP.Bernstein
open ForceCross (R)
noncomputable section

def kernel (w : Witness) (u v t : ℝ) :=
  2*Two.root w u v t + 2*Two.root w v t u + 2*Two.root w t u v

def common (w : Witness) :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  R.nat 2 * rootR w x y z (normR x) (normR y) +
    R.nat 2 * rootR w y z x (normR y) (normR z) +
    R.nat 2 * rootR w z x y (normR z) (normR x)

theorem common_val (w : Witness) (x y z : ℝ) :
    (common w).val x y z = kernel w x y z := by
  simp only [common,kernel,R.val_add,R.val_mul,R.val_nat,Nat.cast_ofNat,
    root_val _ _ _ _ (norm_val _ _ _ _) (norm_val _ _ _ _),R.val_var]
  rfl

def variant (w : Witness) (i j k : Index) :=
  let x := pt i (R.onevar 0)
  let y := pt j (R.onevar 1)
  let z := pt k (R.onevar 2)
  polyR (rad w i) x.a + polyR (rad w j) y.a + polyR (rad w k) z.a -
    ((correctionR w x y z + correctionR w y x z) +
     (correctionR w y z x + correctionR w z y x) +
     (correctionR w z x y + correctionR w x z y)) - debitR w

theorem variant_val (w : Witness) (i j k : Index) (u v t : ℝ) :
    (variant w i j k).val u v t =
      (triple w i j k).val u v t + kernel w
        (ForceBern.arg (span i) u) (ForceBern.arg (span j) v) (ForceBern.arg (span k) t) := by
  simp only [variant,triple,plane,workR,kernel,R.val_add,R.val_sub,R.val_mul,
    root_val _ _ _ _ (pt_ok _ _ u v t).1 (pt_ok _ _ u v t).1,R.val_nat,Nat.cast_ofNat,
    pt_val,R.val_var, show ![u,v,t] (0:Fin 3) = u from rfl,
    show ![u,v,t] (1:Fin 3) = v from rfl, show ![u,v,t] (2:Fin 3) = t from rfl,
    show ∀ a b, (pt a b).i = a from fun _ _ => rfl]
  ring

theorem shown {w : Witness} {P : Params} {X Y Z A B C h l xD yD zD : ℕ} {i j k : Index}
    (h1 : 0 < A) (h2 : 0 < xD) (h3 : 0 < yD) (h4 : 0 < zD)
    (e : A*xD = B*yD) (g : C*1000^(3*P.n)*zD = B*yD)
    (hA : (common w).agreesR (source P l) Z zD = true)
    (hB : (variant w i j k).agreesR (source P h) Y yD = true)
    (hC : accepts P (source P h) (window P l i j k) X Y Z A B C = true)
    (x y z : ℝ) : (triple w i j k).val x y z = pEval P X x y z / (xD:ℝ) :=
  have ha : (zD:ℝ) * kernel w (ForceBern.arg (span i) x) (ForceBern.arg (span j) y)
       (ForceBern.arg (span k) z) =
      pEval (source P l) Z (ForceBern.arg (span i) x) (ForceBern.arg (span j) y)
        (ForceBern.arg (span k) z) :=
    by rw [← common_val, R.agreesR_sound h4 hA, mul_div_cancel₀ _ (by positivity : (zD:ℝ) ≠ 0)]
  have hb : (yD:ℝ) * ((triple w i j k).val x y z + kernel w (ForceBern.arg (span i) x)
      (ForceBern.arg (span j) y) (ForceBern.arg (span k) z)) =
      pEval (source P h) Y x y z :=
    by rw [← variant_val, R.agreesR_sound h3 hB, mul_div_cancel₀ _ (by positivity : (yD:ℝ) ≠ 0)]
  have hE : (A:ℝ)*xD = (B:ℝ)*yD := by exact_mod_cast e
  have hG : (C:ℝ)*1000^(3*P.n)*zD = (B:ℝ)*yD := by exact_mod_cast g
  have hm := move hC x y z
  by
    rw [← ha, ← hb] at hm
    rw [eq_div_iff (by positivity : (xD:ℝ) ≠ 0)]
    refine mul_left_cancel₀ (by positivity : (A:ℝ) ≠ 0) ?_
    linear_combination -(hm) + ((triple w i j k).val x y z) * hE +
      (kernel w (ForceBern.arg (span i) x) (ForceBern.arg (span j) y) (ForceBern.arg (span k) z)) * hG

end
end T22.ForcePlain.Move
