import T22.PregraphInsertTransfer
import T22.TwoTransport

/-! Degree-16 residual program. Each local series is evaluated on the
selected interval, while the force multiplier uses the unsplit interval. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open Data.Code (Pt)
open ForceCross (R)
open Two.Program (tArg tArg_eq)
open ForcePlain (polyR s56)
namespace Code

def pt (i : J) (u : R) : Pt :=
  let x := tArg (span i) u
  ⟨key i, x, Raw.arg (key i) x⟩

theorem good (i : J) (u : R) (a b c : ℝ) : Data.Code.good (pt i u) a b c :=
  Raw.arg_val _ _ _ _ _

theorem link (i : J) (u : R) (a b c : ℝ) :
    Data.Code.coord (pt i u) a b c = side i (ForceBern.arg (span i) (u.val a b c)) :=
  by simp only [Data.Code.coord,pt,side,tArg_eq]

def seriesR (l : List ℤ) (u : R) := polyR l (R.nat 2*u-R.nat 1)

theorem series_val (l : List ℤ) (i : J) (u : R) (a b c : ℝ) :
    (seriesR l u).val a b c = poly l (coord i (ForceBern.arg (span i) (u.val a b c))) := by
  have nz : (ForceBern.width (span i) : ℝ) ≠ 0 :=
    (show (0:ℝ) < ForceBern.width (span i) by exact_mod_cast width i).ne'
  have h (x : ℝ) : (span i).coord (ForceBern.arg (span i) x) = x := by
    rw [ForceBern.Span.coord,ForceBern.arg,show ∀ y : ℝ,1000*(y/1000)=y by intro y;ring,
      add_sub_cancel_left,mul_div_cancel_left₀ _ nz]
  rw [seriesR,ForcePlain.poly_val,R.val_sub,R.val_mul,R.val_nat,R.val_nat,coord,h]
  rw [Nat.cast_ofNat,Nat.cast_one]
  rfl

def pay (i j k : J) (u v t : R) :=
  let x := pt i u
  let y := pt j v
  let z := pt k t
  (z.x-x.x*y.x) * Pregraph.poly (rowInsert.st x.e) x.u * seriesR (inv j) v -
    Data.Code.norm rowInsert x.e * (lit (rowInsert.inv y.e).eps + s56 (err j))

theorem pay_val (i j k : J) (u v t : R) (a b c : ℝ) :
    (pay i j k u v t).val a b c =
    correction i j (ForceBern.arg (span i) (u.val a b c))
      (ForceBern.arg (span j) (v.val a b c)) (ForceBern.arg (span k) (t.val a b c)) := by
  simp only [pay,pt,correction,Data.weight,Curve.loss,R.val_sub,R.val_add,R.val_mul,
    series_val _ j,Data.Code.norm_val,lit_val,ForcePlain.s56_val,Pregraph.poly_val,
    Raw.arg_val,tArg_eq,Int.cast_natCast,side]

def fees (i j k : J) (u v t : R) :=
  pay i j k u v t + pay j i k v u t +
  pay i k j u t v + pay k i j t u v +
  pay j k i v t u + pay k j i t v u

def credit (x y z : Pt) :=
  Data.Code.affineC rowInsert x y z + Data.Code.feeC rowInsert (x.e.toNat + y.e.toNat + z.e.toNat) -
    (Data.Code.taxC rowInsert x y z + Data.Code.taxC rowInsert y x z + Data.Code.taxC rowInsert z x y)

def form (i j k : J) (u v t : R) :=
  -lit rowInsert.row.constant + R.divide
    (seriesR (lower i) u + seriesR (lower j) v + seriesR (lower k) t) 20 +
    credit (pt i u) (pt j v) (pt k t) + fees i j k u v t

def localR (i j k : J) := form i j k (R.onevar 0) (R.onevar 1) (R.onevar 2)

theorem credit_val (i j k : J) (u v t : R) (a b c : ℝ) :
    (credit (pt i u) (pt j v) (pt k t)).val a b c =
    rowInsert.credit (side i (ForceBern.arg (span i) (u.val a b c)))
      (side j (ForceBern.arg (span j) (v.val a b c)))
      (side k (ForceBern.arg (span k) (t.val a b c))) := by
  simp only [credit,Data.credit,R.val_add,R.val_sub,Data.Code.affine_val,Data.Code.fee_val,
    Data.Code.tax_val rowInsert (good _ _ _ _ _),link,nEdge]
  rfl

theorem localR_eq (i j k : J) (a b c : ℝ) :
    (localR i j k).val a b c = localCost i j k
      (ForceBern.arg (span i) a) (ForceBern.arg (span j) b) (ForceBern.arg (span k) c) := by
  unfold localR form
  rw [R.val_add,R.val_add,R.val_add,R.val_neg,lit_val,
    R.val_div _ _ (by decide : 0 < 20),R.val_add,R.val_add,
    series_val _ i,series_val _ j,series_val _ k,credit_val]
  simp only [fees,allFees,pay_val,R.val_add,R.val_var,Nat.cast_ofNat,localCost,scale,Data.c,neg_div]
  rfl

end Code
end T22.Pregraph.Insert.Fit
