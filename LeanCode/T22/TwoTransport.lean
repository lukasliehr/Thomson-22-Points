import T22.TwoChart
import T22.TwoExtra
import T22.ForceBernTransfer

/-! Check the change of variables from physical to unit-cube coordinates
using three affine descents. All terms use the same grid. -/
noncomputable section
namespace T22.Two.Program
open CAP CAP.Bernstein ForcePlain ForceBern
open ForcePlain.Move (source accepts agreed sum3_eq data_eval desc_stage3 xyz)
open ForceCross (R)

def tArg (a : Span) (p : R) := R.divide (R.int a.l + R.int (ForceBern.width a)*p) 1000

theorem tArg_eq (a : Span) (p : R) (x y z : ℝ) :
    (tArg a p).val x y z = ForceBern.arg a (p.val x y z) := by
  simp [tArg,ForceBern.arg,R.val_div _ _ (show 0 < 1000 by decide)]

def localR' (k : Kind) (c : Bool) (i j : Index) :=
    extraR k i j (tArg mid (R.onevar 2)) (tArg (left c i) (R.onevar 0))
      (tArg (right c j) (R.onevar 1)) (indicator c)

theorem local_eq (k : Kind) (c : Bool) (i j : Index) (x y z : ℝ) :
    (localR' k c i j).val x y z = extra k i j (ForceBern.arg mid z)
      (ForceBern.arg (left c i) x) (ForceBern.arg (right c j) y) (indicator c) := by
  simp only [localR',extraR_eq,tArg_eq,R.val_var]
  rfl

def grid (p : Params) (h : ℕ) (a b c : Span) : Params :=
  ⟨p.n,p.V,h,0,1,
    a.l.toNat,(ForceBern.width a).toNat,(-a.l).toNat,1000,
    b.l.toNat,(ForceBern.width b).toNat,(-b.l).toNat,1000,
    c.l.toNat,(ForceBern.width c).toNat,(-c.l).toNat,1000⟩

theorem arg_eq (i : Span) (hi : 0 < ForceBern.width i) (x : ℝ) :
    ((i.l.toNat:ℝ) + (ForceBern.width i).toNat*x - (-i.l).toNat) / 1000 = ForceBern.arg i x :=
  have h : ((i.l.toNat:ℝ) - (-i.l).toNat) = i.l := by
    simpa only [Int.cast_sub,Int.cast_natCast] using
      congrArg ((↑) : ℤ → ℝ) (Int.toNat_sub_toNat_neg i.l)
  have h' : ((ForceBern.width i).toNat:ℝ) = (ForceBern.width i:ℝ) :=
    by exact_mod_cast Int.toNat_of_nonneg hi.le
  by rw [ForceBern.arg,h']; linarith only [h]

theorem move {P : Params} {X Y Z A B C h l : ℕ} {i j k : Span}
    (ok : accepts P (source P h) (grid P l i j k) X Y Z A B C = true)
    (wi : 0 < ForceBern.width i) (wj : 0 < ForceBern.width j) (wk : 0 < ForceBern.width k)
    (x y z : ℝ) :
    (A:ℝ) * pEval P X x y z + (C:ℝ) *
      ((1000:ℝ)^(3*P.n) * pEval (source P l) Z (ForceBern.arg i x)
        (ForceBern.arg j y) (ForceBern.arg k z)) =
      (B:ℝ) * pEval (source P h) Y x y z :=
  have hdata := agreed ok
  let ⟨a,b⟩ := data_rep P X hdata.pos hdata.xs
  let ⟨c,d⟩ := data_rep (source P h) Y hdata.pos hdata.ys
  let ⟨_,_,e,f,eq⟩ := desc_stage3 (grid P l i j k) Z hdata.pos rfl rfl rfl hdata.zs hdata.room
  have r := sum3_eq a d e b c f hdata.budget hdata.word (hwω P.n (fun _ => 1) (xyz x y z))
  have ht :
      (1000:ℝ)^(3*P.n) * pEval (source P l) Z (ForceBern.arg i x)
        (ForceBern.arg j y) (ForceBern.arg k z) =
      (1000:ℝ)^(3*P.n) * pEval (grid P l i j k) Z (ForceBern.arg i x)
        (ForceBern.arg j y) (ForceBern.arg k z) := rfl
  by
    rw [ht, ← arg_eq _ wi, ← arg_eq _ wj, ← arg_eq _ wk,← data_eval P X x y z,← data_eval (source P h) Y x y z]
    have ee := eq x y z
    simp only [grid] at ee
    simp only [grid]
    rw [← ee]
    exact r


theorem close {k : Kind} {c : Bool} {i j : Index}
    {P : Params} {X Y Z A B C h l xD yD zD G : ℕ}
    (h1 : 0 < A) (h2 : 0 < xD) (h3 : 0 < yD) (h4 : 0 < zD)
    (e : A*xD = B*yD) (g : C*1000^(3*P.n)*zD = B*yD)
    (hA : ∀ x y z, shared k z x y = pEval (source P l) Z x y z / (zD:ℝ))
    (hB : (localR' k c i j).agreesR (source P h) Y yD = true)
    (hC : accepts P (source P h) (grid P l (left c i) (right c j) mid) X Y Z A B C = true)
    (hs : Sign P X G) (hc : ConeOK P G xD (left c i) (right c j) mid) :
    Chart k c i j := by
  intro t a b ht ha hb hd
  obtain ⟨hw,wa,wb,wc,he⟩ := hc
  obtain ⟨hx,ex⟩ := Span.param wa ha
  obtain ⟨hy,ey⟩ := Span.param wb hb
  obtain ⟨hz,ez⟩ := Span.param wc ht
  let x := (left c i).coord a
  let y := (right c j).coord b
  let z := mid.coord t
  have hx0 : 0 ≤ pEval P X x y z :=
    hs _ _ _ hx hy hz (negDet_le hw he (by rw [ex,ey,ez]; unfold det at hd ⊢; linarith only [hd]))
  have hτ : (zD:ℝ)*shared k t a b = pEval (source P l) Z a b t := by
    rw [hA,mul_div_cancel₀ _ (by positivity : (zD:ℝ) ≠ 0)]
  have hρ : (yD:ℝ)*extra k i j t a b (indicator c) = pEval (source P h) Y x y z := by
    have hh := R.agreesR_sound h3 hB x y z
    simp only [local_eq,x,y,z,ex,ey,ez] at hh
    rw [hh,mul_div_cancel₀ _ (by positivity : (yD:ℝ) ≠ 0)]
  have hE : (A:ℝ)*xD = (B:ℝ)*yD := by exact_mod_cast e
  have hG : (C:ℝ)*1000^(3*P.n)*zD = (B:ℝ)*yD := by exact_mod_cast g
  have hm := move hC wa wb wc x y z
  simp only [x,y,z,ex,ey,ez] at hm
  rw [← hτ,← hρ] at hm
  have clear : extra k i j t a b (indicator c) - shared k t a b = pEval P X x y z / (xD:ℝ) := by
    rw [eq_div_iff (by positivity : (xD:ℝ) ≠ 0)]
    refine mul_left_cancel₀ (by positivity : (A:ℝ) ≠ 0) ?_
    dsimp only [x,y,z]
    linear_combination -(hm) + (extra k i j t a b (indicator c) - shared k t a b) * hE + shared k t a b*hG
  exact clear.symm ▸ div_nonneg hx0 (Nat.cast_nonneg xD)

end T22.Two.Program
