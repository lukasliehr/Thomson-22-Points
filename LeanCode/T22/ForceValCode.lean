import T22.ForceValScalar
import T22.ForceCrossSigned

/-! C07. Shared arithmetic programs for the selected neighbors, the other
vertices and the pole. Rational coefficients use only integer arithmetic. -/
noncomputable section
namespace T22.ForceVal.Data.Code
open ForceCross (R scl encodeCheb encode_val scl_val evalCheb)
open ForceCross.Code (sigma sigma_val circ circ_val zpoly zpoly_val)
open ForceBern (Span)
open Finset

structure Pair where
  u : R
  v : R
  ok (x y z : ℝ) : v.val x y z = arg (u.val x y z)

attribute [simp] Pair.ok

def axis (a : Span) (i : Fin 3) : Pair :=
  let q := R.int a.l + R.int (ForceBern.width a) * R.onevar i
  ⟨R.divide q 1000, if a.l = -1000 ∧ a.h = 795 then
    R.nat 2 * R.onevar i - R.nat 1
  else R.divide (R.nat 2 * q + R.nat 205) 1795,
    by
      intro x y z
      split_ifs with h
      · norm_num [q,ForceBern.width,h.1,h.2,R.val_div _ _ (by decide : 0 < 1000),arg]
        ring
      · simp only [R.val_div _ _ (by decide : 0 < 1000),
          R.val_div _ _ (by decide : 0 < 1795),R.val_add,R.val_mul,R.val_nat,Nat.cast_ofNat,arg]
        ring⟩

theorem axis_val (a : Span) (i : Fin 3) (x y z : ℝ) :
    (axis a i).u.val x y z = ForceBern.arg a (![x,y,z] i) := by
  simp [axis,R.val_div _ _ (by decide : 0 < 1000),ForceBern.arg]

def one : Pair := ⟨R.nat 1, R.divide (R.nat 441) 359,
  by intro x y z; norm_num [R.val_div _ _ (by decide : 0 < 359),arg]⟩

variable (D : Data)

def phi (a b : Cl) (m r : ℕ) (x : Pair) :=
  encodeCheb (D.column a b m r) x.v

@[simp] theorem phi_val (a b : Cl) (m r : ℕ) (x : Pair) (u v t : ℝ) :
    (phi D a b m r x).val u v t = D.amp a b m r (x.u.val u v t) := by
  simp only [phi, amp, scaled, encode_val, Pair.ok]

def kern (a b c : Cl) (x y z : Pair) :=
  sigma 11 fun m => sigma 12 fun r => phi D a b m r x * phi D a c m r y * circ x.u y.u z.u m

@[simp] theorem kern_val (a b c : Cl) (x y z : Pair) (u v t : ℝ) :
    (kern D a b c x y z).val u v t =
      D.angular a b c (x.u.val u v t) (y.u.val u v t) (z.u.val u v t) := by
  simp only [kern, angular, sigma_val,R.val_mul,phi_val,circ_val]

def zstr (a b : Cl) (x : Pair) :=
  sigma 16 fun m =>
    sigma 3 fun r => scl (D.zraw a m r) * scl (D.zraw b m r) * zpoly x.u (m.val+1)

@[simp] theorem zstr_val (a b : Cl) (x : Pair) (u v t : ℝ) :
    (zstr D a b x).val u v t = D.zval a b (x.u.val u v t) := by
  simp only [zstr,zval,sigma_val,R.val_mul,zpoly_val,scl_val,zcol,ForceCross.scaled,ForceCross.scale,Nat.cast_pow,Nat.cast_ofNat]

def tr (a : Cl) :=
  sigma 16 fun m => sigma 3 fun r => (scl (D.zraw a m r))^2

@[simp] theorem tr_val (a : Cl) (u v t : ℝ) :
    (tr D a).val u v t = D.trace a := by
  simp only [tr,trace,sigma_val,R.val_pow,scl_val,zcol,ForceCross.scaled,ForceCross.scale,Nat.cast_pow,Nat.cast_ofNat]

def zoneC (a b : Cl) (x : Pair) := zstr D a b x + R.divide (tr D a + tr D b) 42

@[simp] theorem zone_val (a b : Cl) (x : Pair) (u v t : ℝ) :
    (zoneC D a b x).val u v t = D.zone a b (x.u.val u v t) := by
  simp only [zoneC,zone,R.val_add,R.val_div _ _ (by decide : 0 < 42),Nat.cast_ofNat,zstr_val,tr_val]

def basicC (a b : Cl) (x : Pair) :=
  encodeCheb (D.rad (edge a b)).num x.v - scl (D.rad (edge a b)).eps -
    kern D a b b x x one - kern D b a a x x one

@[simp] theorem basic_val (a b : Cl) (x : Pair) (u v t : ℝ) :
    (basicC D a b x).val u v t = D.basic a b (x.u.val u v t) := by
  simp only [basicC,basic,R.val_sub,kern_val,encode_val,scl_val,Curve.approx,Curve.loss,
    scaled,Pair.ok,one,R.val_nat,Nat.cast_one]

def coefC (b c : Cl) :=
  R.nat (if c = 0 then 20 else 0) - (R.nat D.d - R.nat (if b = 0 then 1 else 0))

@[simp] theorem coef_val (b c : Cl) (u v t : ℝ) : (coefC D b c).val u v t = D.coeff b c := by
  simp [coefC,coeff]

def extraC (e : Cl) (x : Pair) :=
  let a := D.spans e
  encodeCheb (D.transfer e) (if a.l = -1000 ∧ a.h = 795 then x.v else
    (R.nat 2 * R.divide (R.nat 1000*x.u-R.int a.l) (ForceBern.width a).toNat - R.nat 1))

theorem extra_val (h : ∀ i, 0 < ForceBern.width (D.spans i)) (e : Cl) (x : Pair) (u v t : ℝ) :
    (extraC D e x).val u v t = D.extra e (x.u.val u v t) := by
  have h₀ : (((ForceBern.width (D.spans e)).toNat:ℕ):ℝ) = (ForceBern.width (D.spans e) : ℝ) :=
    by exact_mod_cast Int.toNat_of_nonneg (h e).le
  simp only [extraC,extra,scaled,encode_val]
  split_ifs with he
  · rw [x.ok]
    congr 1
    norm_num [arg,ForceBern.Span.coord,ForceBern.width,he.1,he.2]
    ring
  · simp only [R.val_sub,R.val_mul,R.val_int,R.val_nat,
      R.val_div _ _ (by have := h e; omega : 0 < (ForceBern.width (D.spans e)).toNat),
      h₀,Nat.cast_ofNat,Nat.cast_one,ForceBern.Span.coord]

def shareC (a b c : Cl) (x : Pair) :=
  if a = 2 then R.divide (basicC D a b x - zoneC D a b x - coefC D b c * extraC D b x) 20
  else if c = 2 then extraC D 2 x + zoneC D 1 1 x - zoneC D a b x
  else R.divide (basicC D a b x - extraC D 2 x - zoneC D 1 1 x) 19

theorem share_val (h : ∀ i, 0 < ForceBern.width (D.spans i)) (a b c : Cl) (x : Pair) (u v t : ℝ) :
    (shareC D a b c x).val u v t = D.share a b c (x.u.val u v t) := by
  unfold shareC share
  split_ifs <;> simp only [R.val_div _ _ (by decide : 0 < 20),R.val_div _ _ (by decide : 0 < 19),
    R.val_add,R.val_sub,R.val_mul,extra_val D h,basic_val,zone_val,coef_val,Nat.cast_ofNat]

def alpha (l : dirList) := R.sum (fun j => scl |l.getD j 0|) l.length

@[simp] theorem alpha_val (l : dirList) (u v t : ℝ) : (alpha l).val u v t = norm1 l := by
  simp [alpha,norm1,scl_val,ForceCross.scaled,abs_div]

def termC (a b c : Cl) (x y z : Pair) :=
  kern D a b c x y z +
    ((z.u - x.u*y.u) * encodeCheb (D.directed a b) x.v * encodeCheb D.inv.num y.v +
      scl D.inv.eps * alpha (D.directed a b))

@[simp] theorem term_val (a b c : Cl) (x y z : Pair) (u v t : ℝ) :
    (termC D a b c x y z).val u v t =
      D.term a b c (x.u.val u v t) (y.u.val u v t) (z.u.val u v t) := by
  simp only [termC, term, force, weight, R.val_sub,R.val_add,R.val_mul,kern_val,alpha_val,
    scaled,Pair.ok,encode_val,scl_val,Curve.approx,Curve.loss]

def mixedC (a b c : Cl) (x y z : Pair) :=
  termC D a b c x y z + termC D a c b y x z +
  termC D b a c x z y + termC D b c a z x y +
  termC D c a b y z x + termC D c b a z y x

@[simp] theorem mixed_val (a b c : Cl) (x y z : Pair) (u v t : ℝ) :
    (mixedC D a b c x y z).val u v t =
      D.mixed a b c (x.u.val u v t) (y.u.val u v t) (z.u.val u v t) := by
  simp only [mixedC,mixed,R.val_add,term_val]

def triple (a b c : Cl) (s : Span) (mark : Bool) :=
  let x := axis (D.spans (edge a b)) 0
  let y := axis (D.spans (edge a c)) 1
  let z := axis s 2
  shareC D a b c x + shareC D a c b y + shareC D b c a z -
    mixedC D a b c x y z - R.divide (R.nat (D.c (cas a b c))) (2^48*10^10) +
    (if a = 2 ∧ b = 0 ∧ c = 0 then R.divide (R.nat D.mu) (2^48) *
      (R.nat mark.toNat - R.divide (R.nat 5) 21) else R.nat 0)

end T22.ForceVal.Data.Code
