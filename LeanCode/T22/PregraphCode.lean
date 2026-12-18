import T22.PregraphRadial

/-! A rational program for the four contact-count comparisons. The
Chebyshev coordinate is shared and evaluated directly on the unit cube. -/
noncomputable section
namespace T22.Pregraph.Data.Code
open ForceCross (R)
open ForceCross.Code (sigma sigma_val circ circ_val zpoly zpoly_val)

structure Pt where
  e : Bool
  x : R
  u : R

def coord (p : Pt) (a b c : ℝ) : Side := ⟨p.e, p.x.val a b c⟩
def good (p : Pt) (a b c : ℝ) := p.u.val a b c = (coord p a b c).normArg
def argPt (e : Bool) (u : R) : Pt :=
  ⟨e,R.divide (R.int (box e).l + R.int (ForceBern.width (box e))*u) 1000, R.nat 2*u - R.nat 1⟩

theorem coord_arg (e : Bool) (r : R) (a b c : ℝ) :
    coord (argPt e r) a b c = ⟨e,ForceBern.arg (box e) (r.val a b c)⟩ := by
  simp only [coord,argPt,ForceBern.arg,R.val_div _ _ (by decide : 0 < 1000),
    R.val_add,R.val_mul,R.val_int,Nat.cast_ofNat]

theorem good_arg (e : Bool) (r : R) (a b c : ℝ) : good (argPt e r) a b c := by
  have hw : (ForceBern.width (box e) : ℝ) ≠ 0 :=
    (show (0:ℝ) < ForceBern.width (box e) by exact_mod_cast width e).ne'
  rw [good, coord_arg]
  simp only [argPt,Side.normArg,ForceBern.Span.coord,ForceBern.arg,R.val_sub,R.val_mul,
    R.val_nat,Nat.cast_one,Nat.cast_ofNat]
  rw [show ∀ z : ℝ, 1000 * (z/1000) = z from fun _ => by ring,
    add_sub_cancel_left, mul_div_cancel_left₀ _ hw]

variable (D : Data)

def tile (P : Split) (x : Pt) :=
  sigma 3 fun n => (poly (coeffs P x.e n) x.u)^2

def kern (x y : Pt) (w : R) :=
  sigma 17 fun m => sigma 25 fun r =>
    poly (coeffs (D.roots.getD m ([],[])) x.e r) x.u *
      poly (coeffs (D.roots.getD m ([],[])) y.e r) y.u * circ x.x y.x w m

def tot (x : Pt) :=
  sigma 26 fun n => (lit (D.row.zonal.getD n.val 0))^2 * zpoly x.x (n.val+1)

def price (x : Pt) :=
  poly (D.rad x.e).num x.u - lit (D.rad x.e).eps -
    R.nat 2 * kern D x x (R.nat 1) - R.nat 2 * tot D x

def norm (e : Bool) :=
  R.sum (fun i => lit |(D.st e).getD i 0|) (D.st e).length

def pay (x y w : Pt) :=
  (w.x-x.x*y.x) * poly (D.st x.e) x.u * poly (D.inv y.e).num y.u -
  norm D x.e * lit (D.inv y.e).eps

def mixedC (x y w : Pt) :=
  kern D x y w.x - pay D x y w + (kern D y x w.x - pay D y x w) +
  (kern D x w y.x - pay D x w y) + (kern D w x y.x - pay D w x y) +
  (kern D y w x.x - pay D y w x) + (kern D w y x.x - pay D w y x)

def bitC (x : Pt) := R.nat x.e.toNat
def taxC (x y w : Pt) :=
  (R.divide (R.nat 2*(bitC x-R.nat 4)) 20 + bitC y + bitC w) * tile D.lowF x +
  (R.divide (R.nat 2*(R.nat D.maxval-bitC x)) 20 - bitC y - bitC w) * tile D.highF x +
  (R.divide (R.nat 2) 20 - bitC y*bitC w) * bitC x * tile D.commonF x +
  bitC x * (R.divide (R.nat 2) 20 - bitC y*bitC w) * poly D.transfer x.u

def affineC (x y w : Pt) :=
  lit D.row.a * R.divide (bitC x + bitC y + bitC w) 20 +
  lit D.row.b * (bitC x * bitC y * bitC w) +
  lit D.row.c * (bitC x * bitC y + bitC x * bitC w + bitC y * bitC w) +
  R.divide (lit D.row.d) 1540

def feeC (n : ℕ) := R.divide
   (lit (if n = 0 then D.row.loss0 else if n = 1 then D.row.loss1 else if n = 2 then D.row.loss2 else D.row.loss3)) (10^9)

def slackC (x y w : Pt) :=
  -lit D.row.constant + R.divide (price D x + price D y + price D w) 20 +
  (affineC D x y w + feeC D (x.e.toNat+y.e.toNat+w.e.toNat) -
    (taxC D x y w + taxC D y x w + taxC D w x y)) - mixedC D x y w

def triple (a b : Bool) :=
  slackC D (argPt a (R.onevar 0)) (argPt a (R.onevar 1)) (argPt b (R.onevar 2))

variable {x y w : Pt} {r s t : ℝ}

theorem tile_val (P : Split) (hx : good x r s t) :
    (tile P x).val r s t = sos P (coord x r s t) := by
  simp only [tile,sos,col,coord,sigma_val,R.val_pow,poly_val,show x.u.val r s t = _ from hx]

theorem kern_val (v : R) (hx : good x r s t) (hy : good y r s t) :
    (kern D x y v).val r s t = D.kernel (coord x r s t) (coord y r s t) ⟨false,v.val r s t⟩ := by
  simp only [kern,kernel,amp,col,sigma_val,R.val_mul,poly_val,circ_val,
    show x.u.val r s t = _ from hx,show y.u.val r s t = _ from hy,coord]

theorem tot_val (x : Pt) (r s t : ℝ) :
    (tot D x).val r s t = D.total (x.x.val r s t) := by
  simp only [tot,total,z,sigma_val,R.val_mul,R.val_pow,lit_val,zpoly_val]

theorem price_val (hx : good x r s t) :
    (price D x).val r s t = D.pair (coord x r s t) := by
  simp only [price,pair,Curve.approx,Curve.loss,R.val_sub,R.val_mul,poly_val,lit_val,R.val_nat,
    Nat.cast_ofNat,Nat.cast_one,tot_val,kern_val D _ hx hx,show x.u.val r s t = _ from hx,coord]

theorem norm_val (e : Bool) (r s t : ℝ) : (norm D e).val r s t = D.bound e := by
  simp [norm,bound,lit_val,scale,abs_div]

theorem pay_val (w : Pt) (hx : good x r s t) (hy : good y r s t) :
    (pay D x y w).val r s t = D.correction (coord x r s t) (coord y r s t) (coord w r s t) := by
  simp only [pay,correction,weight,Curve.approx,Curve.loss,R.val_sub,R.val_mul,poly_val,lit_val,
    norm_val,show x.u.val r s t = _ from hx,show y.u.val r s t = _ from hy,coord]

theorem mixed_val (hx : good x r s t) (hy : good y r s t) (hw : good w r s t) :
    (mixedC D x y w).val r s t = D.mixed (coord x r s t) (coord y r s t) (coord w r s t) := by
  simp only [mixedC,mixed,term,R.val_add,R.val_sub,pay_val D _ hx hy,pay_val D _ hy hx,
    pay_val D _ hx hw,pay_val D _ hw hx,pay_val D _ hy hw,pay_val D _ hw hy,
    kern_val D _ hx hy,kern_val D _ hy hx,kern_val D _ hx hw,kern_val D _ hw hx,
    kern_val D _ hy hw,kern_val D _ hw hy]
  rfl

theorem tax_val (hx : good x r s t) (y w : Pt) :
    (taxC D x y w).val r s t = D.tax (coord x r s t) (coord y r s t) (coord w r s t) := by
  simp only [taxC,bitC,tax,bit,lo,hi,common,tile_val _ hx,poly_val,show x.u.val r s t = _ from hx,R.val_sub,R.val_add,R.val_mul,
    R.val_div _ _ (by decide : 0 < 20),R.val_nat,Nat.cast_ofNat,coord]

theorem affine_val (x y w : Pt) (r s t : ℝ) :
    (affineC D x y w).val r s t = D.affine (coord x r s t) (coord y r s t) (coord w r s t) := by
  simp only [affineC,bitC,affine,bit,edgeSum,wedgeSum,triSum,lit_val,scale,a,b,g,d,
    R.val_add,R.val_mul,R.val_div _ _ (by decide : 0 < 20),R.val_div _ _ (by decide : 0 < 1540),
    R.val_nat,Nat.cast_ofNat,coord]
  ring

theorem fee_val (n : ℕ) (r s t : ℝ) : (feeC D n).val r s t = D.loss n := by
  simp only [feeC,loss,R.val_div _ _ (show 0 < (10^9:ℕ) by decide),lit_val,scale,
    Nat.cast_pow,Nat.cast_ofNat,l₀,l₁,l₂,l₃]
  split_ifs <;> ring

theorem slack_val (hx : good x r s t) (hy : good y r s t) (hw : good w r s t) :
    (slackC D x y w).val r s t = D.slack (coord x r s t) (coord y r s t) (coord w r s t) := by
  simp only [slackC,slack,credit,R.val_sub,R.val_add,R.val_neg,R.val_div _ _ (by decide : 0 < 20),
    Nat.cast_ofNat,mixed_val D hx hy hw,affine_val,tax_val D hx,tax_val D hy,tax_val D hw,
    price_val D hx,price_val D hy,price_val D hw,fee_val,lit_val,scale,c,neg_div,nEdge]
  rfl

theorem triple_val (a b : Bool) (r s t : ℝ) :
    (triple D a b).val r s t =
    D.slack ⟨a, ForceBern.arg (box a) r⟩ ⟨a,ForceBern.arg (box a) s⟩ ⟨b,ForceBern.arg (box b) t⟩ := by
  simp only [triple,slack_val D (good_arg _ _ r s t) (good_arg _ _ r s t)
    (good_arg _ _ r s t),coord_arg,R.val_var]
  rfl

end T22.Pregraph.Data.Code
