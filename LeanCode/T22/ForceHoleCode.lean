import T22.ForceHoleModel
import T22.ForceCrossSigned

/-! Rational circuits for the two residuals. The 23rd label contributes
no radial term and appears only as a test vector in a force identity. -/
noncomputable section
namespace T22.ForceHole.Code
open ForceCross (R scaled scl evalCheb encodeCheb cheb cheb_val encode_val scl_val)
open ForceCross.Code (sigma sigma_val circ circ_val zpoly zpoly_val)
open Finset

instance (p : Bool) : NeZero (count p) := by cases p <;> exact ⟨by decide⟩

def vec (x : R) := R.divide (R.nat 400*x + R.nat 41) 359

@[simp] theorem vec_val (x : R) (u v t : ℝ) :
    (vec x).val u v t = vector (x.val u v t) := by
  simp [vec, vector, R.val_div _ _ (by decide : 0 < 359)]

def axis (a i : ℕ) := R.divide (R.nat a * R.onevar (Fin.ofNat 3 i)) 1000 - R.nat 1

@[simp] theorem axis_val (a i : ℕ) (u v t : ℝ) :
    (axis a i).val u v t = (a:ℝ) * ![u,v,t] (Fin.ofNat 3 i)/1000-1 := by
  simp [axis, R.val_div _ _ (by decide : 0 < 1000)]

structure Pair where
  u : R
  v : R
  sound (x y t : ℝ) : v.val x y t = vector (u.val x y t)

attribute [simp] Pair.sound

def realVar (i : ℕ) : Pair where
  u := axis 1795 i
  v := R.nat 2 * R.onevar (Fin.ofNat 3 i) - R.nat 1
  sound x y t := by simp only [R.val_sub, R.val_mul, R.val_nat, R.val_var, axis_val,
    Nat.cast_one,Nat.cast_ofNat,vector]; ring

def poleVar (i : ℕ) : Pair where
  u := axis 1817 i
  v := R.divide (R.nat 3634 * R.onevar (Fin.ofNat 3 i)) 1795 - R.nat 1
  sound x y t := by simp only [R.val_sub, R.val_mul, R.val_nat, R.val_var, axis_val,
    R.val_div _ _ (by decide : 0 < 1795),Nat.cast_one,Nat.cast_ofNat,vector]; ring

def A (p f : Bool) (m r : ℕ) (x : Pair) :=
  let N := count p - m
  let B := bank p m
  let w := fun i => scl ((B.getD i []).getD r 0)
  R.sum (fun i => w i * cheb x.v i) N +
    if f then R.sum (fun i => w (N+i) * cheb x.v i) (B.length-N) else R.nat 0

@[simp] theorem A_val (p f : Bool) (m r : ℕ) (x : Pair) (u v t : ℝ) :
    (A p f m r x).val u v t = amp p f m r (x.u.val u v t) := by
  cases f <;> simp [A, amp, scl_val]

def kern (p f g : Bool) (x y : Pair) (z : R) :=
  sigma (count p) fun m => sigma 14 fun r => A p f m r x * A p g m r y * circ x.u y.u z m

@[simp] theorem kern_val (p f g : Bool) (x y : Pair) (z : R) (u v t : ℝ) :
    (kern p f g x y z).val u v t = K p f g (x.u.val u v t) (y.u.val u v t) (z.val u v t) := by
  simp only [kern,K,sigma_val,R.val_mul,A_val,circ_val]

def mat (p q : Bool) (n : ℕ) :=
  sigma 3 fun j => scl ((zon p n).getD j 0) * scl ((zon q n).getD j 0)

@[simp] theorem mat_val (p q : Bool) (n : ℕ) (u v t : ℝ) :
    (mat p q n).val u v t = M p q n := by
  simp only [mat,M,sigma_val,R.val_mul,col,scl_val]

def zone (p q : Bool) (x : R) :=
  sigma 16 fun n => mat p q n * zpoly x (n.val+1) + R.divide (mat p p n + mat q q n) 44

@[simp] theorem zone_val (p q : Bool) (x : R) (u v t : ℝ) :
    (zone p q x).val u v t = Z p q (x.val u v t) := by
  simp only [zone,Z,sigma_val,R.val_mul,R.val_add,zpoly_val,mat_val,
    R.val_div _ _ (by decide : 0 < 44), Nat.cast_ofNat]

def cap (x : Pair) := -(zone true false x.u + kern true false false x x (R.nat 1) +
  kern false true true x x (R.nat 1))

@[simp] theorem cap_val (x : Pair) (u v t : ℝ) : (cap x).val u v t = capTerm (x.u.val u v t) := by
  simp only [cap,capTerm,R.val_neg,R.val_add,zone_val,kern_val,R.val_nat,Nat.cast_one]

def ord (x : Pair) :=
  encodeCheb radial x.v - scl errRad - encodeCheb H x.v -
  zone false false x.u - R.nat 2 * kern false false false x x (R.nat 1)

@[simp] theorem ord_val (x : Pair) (u v t : ℝ) : (ord x).val u v t = ordinary (x.u.val u v t) := by
  simp [ord,ordinary,scl_val]

def price (f : Bool) :=
  R.sum (fun j => scl |(coeff f).getD j 0| *
    cheb (if f then R.divide (R.nat 1839) 1795 else R.nat 1) j) (coeff f).length

@[simp] theorem price_val (f : Bool) (u v t : ℝ) : (price f).val u v t = bound f := by
  cases f <;> simp [price, bound, scl_val, scaled, abs_div, upper,
    R.val_div _ _ (by decide : 0 < 1795)]

def pay (f : Bool) (x y : Pair) (z : R) :=
  (z-x.u*y.u)*encodeCheb (coeff f) x.v*encodeCheb inverse y.v + scl errInv * price f

@[simp] theorem pay_val (f : Bool) (x y : Pair) (z : R) (u v t : ℝ) :
    (pay f x y z).val u v t = penalty f (x.u.val u v t) (y.u.val u v t) (z.val u v t) := by
  simp [pay,penalty,scl_val]

def both (x y : Pair) (z : R) :=
  R.nat 2 * kern false false false x y z + pay false x y z + pay false y x z

@[simp] theorem both_val (x y : Pair) (z : R) (u v t : ℝ) :
    (both x y z).val u v t = cross (x.u.val u v t) (y.u.val u v t) (z.val u v t) := by
  simp [both,cross]

def twoExpr :=
  let x := poleVar 0
  let y := poleVar 1
  let z := realVar 2
  R.divide (cap x) 21 + R.divide (cap y) 21 + encodeCheb H z.v - scl C2 -
    R.nat 2 * kern true false false x y z.u -
    R.nat 2 * kern false true false x z y.u - pay true x z y.u -
    R.nat 2 * kern false true false y z x.u - pay true y z x.u

def threeExpr :=
  let x := realVar 0
  let y := realVar 1
  let z := realVar 2
  R.divide (ord x) 20 + R.divide (ord y) 20 + R.divide (ord z) 20 - scl C3 -
    both x y z.u - both x z y.u - both y z x.u

theorem two_val (u v t : ℝ) :
    twoExpr.val u v t = two (ForceBern.arg pp u) (ForceBern.arg pp v) (ForceBern.arg rr t) := by
  have h0 : (poleVar 0).u.val u v t = ForceBern.arg pp u := by
    norm_num [poleVar,ForceBern.arg, pp, ForceBern.width, Fin.ofNat]; ring
  have h1 : (poleVar 1).u.val u v t = ForceBern.arg pp v := by
    norm_num [poleVar,ForceBern.arg, pp, ForceBern.width, Fin.ofNat]; ring
  have h2 : (realVar 2).u.val u v t = ForceBern.arg rr t := by
    norm_num [realVar,ForceBern.arg, rr, ForceBern.width, Fin.ofNat]; ring
  simp only [twoExpr, two, R.val_sub, R.val_add, R.val_mul, R.val_div _ _ (by decide : 0 < 21),
    R.val_nat,Nat.cast_ofNat, cap_val, encode_val, Pair.sound, scl_val, kern_val, pay_val, h0,h1,h2]

theorem three_val (u v t : ℝ) :
    threeExpr.val u v t = three (ForceBern.arg rr u) (ForceBern.arg rr v) (ForceBern.arg rr t) := by
  have h0 : (realVar 0).u.val u v t = ForceBern.arg rr u := by
    norm_num [realVar,ForceBern.arg, rr, ForceBern.width, Fin.ofNat]; ring
  have h1 : (realVar 1).u.val u v t = ForceBern.arg rr v := by
    norm_num [realVar,ForceBern.arg, rr, ForceBern.width, Fin.ofNat]; ring
  have h2 : (realVar 2).u.val u v t = ForceBern.arg rr t := by
    norm_num [realVar,ForceBern.arg, rr, ForceBern.width, Fin.ofNat]; ring
  simp only [threeExpr, three, R.val_sub, R.val_add, R.val_div _ _ (by decide : 0 < 20),
    Nat.cast_ofNat, ord_val, scl_val, both_val, h0,h1,h2]

end T22.ForceHole.Code
