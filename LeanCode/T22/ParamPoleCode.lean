import T22.ParamSeven
import T22.ParamSevenData
import T22.LocalSevenData
import T22.ForceValOrder

/-! Polynomial test at the pole. The two coefficients of the link
transfer are fixed by its two actual incidences out of seven pairs.
The sector contribution charges a rational upper bound for π/4. -/
noncomputable section
namespace T22.Seven.Pole
open ForceVal
open ForceCross (R encodeCheb encode_val evalCheb)
open ForceVal.Data.Code (Pair axis axis_val mixedC mixed_val shareC share_val)
open ForceBern (Span)

inductive Kind | outside | strong | weak | rim

def X : Kind → Span
  | .outside => ⟨334,795⟩
  | .strong => ⟨475,795⟩
  | .weak => ⟨334,475⟩
  | .rim => ⟨515,795⟩
def Y : Kind → Span
  | .weak => ⟨515,795⟩
  | j => X j
def Z : Kind → Span
  | .outside => ⟨-1000,475⟩
  | .strong => ⟨475,795⟩
  | .weak => ⟨515,795⟩
  | .rim => ⟨334,475⟩

def rate : ℝ := anglePrice / 2^48
def shift (x : ℝ) := evalCheb transfer ((2000*x-1129)/461)
def bonus (e : Bool) (x y h : ℝ) :=
  if e then -(5/7)*(shift x + shift y) + rate*(h-0.785399)
  else (2/7)*(shift x + shift y)

def present : Kind → Bool
  | .outside => false
  | _ => true

def estimate : Kind → ℝ → ℝ → ℝ → ℝ
  | .outside,_,_,_ => 0
  | .strong,x,y,z => Hn z x y
  | .weak,x,y,z => Hw x y z
  | .rim,x,y,z => Hr z x y

def target (j : Kind) (x y z : ℝ) :=
  eight.slack 2 0 0 x y z + bonus (present j) x y (estimate j x y z)

def Passed (j : Kind) : Prop :=
  ∀ x y z : ℝ, (X j).contains x → (Y j).contains y → (Z j).contains z →
    0 ≤ ForceBern.det x y z → 0 ≤ target j x y z

namespace Code

def term (q : Term) (t u v : R) :=
  R.divide (R.int q.num) (10^8) * t^q.i * u^q.j * v^q.k

def poly (t u v : R) : List Term → R
  | [] => R.nat 0
  | q::l => term q t u v + poly t u v l

theorem poly_val (t u v : R) (l : List Term) (x y z : ℝ) :
    (poly t u v l).val x y z = value l (t.val x y z) (u.val x y z) (v.val x y z) := by
  induction l with
  | nil => simp [poly,value]
  | cons q l ih =>
    simp only [poly,term,R.val_add,R.val_mul,R.val_div _ _ (show 0 < (10^8:ℕ) by decide),
      R.val_int,R.val_pow,Nat.cast_pow,Nat.cast_ofNat,ih,value,List.map_cons,List.sum_cons]

def est (j : Kind) (x y z : R) :=
  match j with
  | .outside => R.nat 0
  | .strong => poly z x y Data.Hn
  | .weak => poly x y z Data.Hw
  | .rim => poly z x y Data.Hr

theorem est_val (j : Kind) (x y z : R) (u v t : ℝ) :
    (est j x y z).val u v t = estimate j (x.val u v t) (y.val u v t) (z.val u v t) := by
  cases j <;> simp only [est,estimate,poly_val,Hn,Hw,Hr,R.val_nat,Nat.cast_zero]

def charge (x : R) :=
  encodeCheb transfer (R.divide (R.nat 2000*x-R.nat 1129) 461)

theorem charge_val (x : R) (u v t : ℝ) : (charge x).val u v t = shift (x.val u v t) := by
  simp only [charge,shift,encode_val,R.val_div _ _ (show 0 < 461 by decide),R.val_sub,
    R.val_mul,R.val_nat,Nat.cast_ofNat]

def extra (j : Kind) (x y z : R) :=
  if present j then
    -(R.divide (R.nat 5) 7) * (charge x + charge y) +
      R.divide (R.nat anglePrice) (2^48) *
      (est j x y z - R.divide (R.nat 785399) 1000000)
  else R.divide (R.nat 2) 7 * (charge x + charge y)

theorem extra_val (j : Kind) (x y z : R) (u v t : ℝ) :
    (extra j x y z).val u v t = bonus (present j) (x.val u v t) (y.val u v t)
      (estimate j (x.val u v t) (y.val u v t) (z.val u v t)) := by
  unfold extra bonus
  split <;> simp only [R.val_div _ _ (by decide : 0 < 7),R.val_div _ _ (by decide : 0 < 1000000),
    R.val_div _ _ (by decide : 0 < (2^48:ℕ)),R.val_add,R.val_mul,R.val_neg,R.val_sub,R.val_nat,
    Nat.cast_pow,Nat.cast_ofNat,est_val,charge_val,rate]
  norm_num

def raw (j : Kind) :=
  let x := axis (X j) 0
  let y := axis (Y j) 1
  let z := axis (Z j) 2
  shareC eight 2 0 0 x + shareC eight 2 0 0 y + shareC eight 0 0 2 z -
    mixedC eight 2 0 0 x y z - R.divide (R.nat (eight.c 0)) (2^48*10^10) +
    extra j x.u y.u z.u

theorem raw_val (j : Kind) (x y z : ℝ) :
    (raw j).val x y z =
      target j (ForceBern.arg (X j) x) (ForceBern.arg (Y j) y) (ForceBern.arg (Z j) z) := by
  have h : ∀ v, 0 < ForceBern.width (eight.spans v) := by intro v; fin_cases v <;> decide +kernel
  have hz : eight.mu = 0 := rfl
  have hc : cas 2 0 0 = 0 := rfl
  have hd (u : ℝ) : eight.adjust 2 0 0 u = 0 := by simp [ForceVal.Data.adjust,hz]
  simp only [raw,target,ForceVal.Data.slack,ForceVal.Data.constant,hc,hd,add_zero,
    R.val_add,R.val_sub,R.val_div _ _ (by decide : 0 < (2^48*10^10:ℕ)),R.val_nat,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,extra_val,mixed_val,share_val eight h,axis_val]
  rfl

theorem checked {j : Kind} {P : CAP.Bernstein.Params} {S D d : ℕ}
    (hd : 0 < d) (hi : (raw j).agreesR P S d = true)
    (hs : ForceBern.Sign P S D)
    (hc : ForceBern.ConeOK P D d (X j) (Y j) (Z j)) : Passed j := by
  intro u v t hu hv ht hm
  obtain ⟨hw,wa,wb,wc,he⟩ := hc
  obtain ⟨hx,ex⟩ := Span.param wa hu
  obtain ⟨hy,ey⟩ := Span.param wb hv
  obtain ⟨hz,ez⟩ := Span.param wc ht
  have hp := hs _ _ _ hx hy hz (ForceBern.negDet_le hw he (by rw [ex,ey,ez]; exact hm))
  have H := (div_nonneg hp (Nat.cast_nonneg d : (0:ℝ) ≤ d)).trans_eq
    (R.agreesR_sound hd hi _ _ _).symm
  simpa only [raw_val,ex,ey,ez] using H

end Code
end T22.Seven.Pole
