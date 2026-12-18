import T22.RankFixed
import T22.RankZone

/-! Algebraic expansion of the exact shifted polynomial. -/
noncomputable section
namespace T22.Rank.Scalar
open Finset CAP.Wsos

def cheb (v : ℕ → ℤ) (x : ℝ) := ∑ i ∈ range 10, (v i : ℝ) * tV x i
def zon (v : ℕ → ℤ) (x : ℝ) := ∑ i ∈ range 5, (v i : ℝ) * leg (i+1) x

set_option maxHeartbeats 1200000 in
theorem cheb_eq (v : ℕ → ℤ) (x : ℝ) : eval9 (power v) x = cheb v x := by
  simp [eval9, cheb, Finset.sum_range_succ, power, tV]
  ring

set_option maxHeartbeats 1200000 in
theorem zon_eq (v : ℕ → ℤ) (x : ℝ) : eval9 (legPower v) x = 8 * zon v x := by
  norm_num [eval9, zon, Finset.sum_range_succ, legPower, leg, qV, qPair, Nat.factorial]
  ring

namespace Input

variable (s : Input)

def shareValue (e r : ℕ) (x : ℝ) := cheb (s.share e r) x / 2^49 + loss (e+r) / (3*2^39*10^7)
def corrValue (e i : ℕ) (x : ℝ) := cheb (s.corr e i) x / 2^81
def diagValue (i : ℕ) := (s.diag i : ℝ) / 2^64
def yValue (i k : ℕ) := (s.y i k : ℝ) / 2^32
def zoneValue (i j : ℕ) (t : ℝ) :=
  ∑ k ∈ range 5, s.yValue i k * s.yValue j k * leg (k+1) t

def original (v : Kind) (x : ℝ) : ℝ :=
  let e : ℝ := v.e
  let d := (v.i:ℝ) + v.j
  let c : ℝ := v.c;
  -((12-d+2*e+c)*s.shareValue v.e 0 x + (8+d-2*e-2*c)*s.shareValue v.e 1 x +
    c*s.shareValue v.e 2 x)

theorem adjust_value (e r : ℕ) (x : ℝ) :
    cheb (s.adjust e r) x = priceDen * s.shareValue e r x :=
  have ha : (∑ i ∈ range 10, ((if i = 0 then loss (e+r) * (2^42*7) else 0 : ℤ) : ℝ) * tV x i)
      = (loss (e+r) : ℝ) * (2^42*7) := by
    norm_num [apply_ite (fun k : ℤ => (k:ℝ)), ite_mul, tV]
  by
    simp only [cheb, adjust, Int.cast_add, Int.cast_mul, add_mul, sum_add_distrib, ha]
    simp only [shareValue, cheb, priceDen, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm _ ((2:ℝ)^32*21*10^7), ← sum_mul]
    ring

theorem zon_value (v : Kind) (t : ℝ) :
    zon (s.legCoeff v) t = -(2*priceDen : ℝ)*s.zoneValue v.i v.j t := by
  simp only [zon, legCoeff, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat,
    zoneValue, yValue, priceDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sum]
  exact sum_congr rfl fun k _ => by ring

def adjusted (v : Kind) (x : ℝ) :=
  s.original v x - 2*(s.corrValue v.e v.i x + s.corrValue v.e v.j x)
    - (s.diagValue v.i + s.diagValue v.j)/21

theorem cheb_value (v : Kind) (x : ℝ) :
    cheb (s.chebCoeff v) x = priceDen * s.adjusted v x :=
  let a : ℝ := 12-((v.i:ℝ)+v.j)+2*v.e+v.c
  let b : ℝ := 8+((v.i:ℝ)+v.j)-2*v.e-2*v.c
  have e : cheb (s.chebCoeff v) x =
      -(a * cheb (s.adjust v.e 0) x + b * cheb (s.adjust v.e 1) x +
        v.c * cheb (s.adjust v.e 2) x) -
        (2*21*10^7)*(cheb (s.corr v.e v.i) x + cheb (s.corr v.e v.j) x) -
        (2^17*10^7)*((s.diag v.i:ℝ)+s.diag v.j) := by
    simp only [cheb, chebCoeff, a, b, Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_pow, apply_ite (fun z : ℤ => (z : ℝ)),
      Int.cast_zero, neg_mul, sub_mul, add_mul, ite_mul, zero_mul, mul_assoc, sum_neg_distrib,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_range, Nat.zero_lt_succ,
      if_true, show tV x 0 = 1 by rfl, mul_one, mul_add]
  by
    rw [e, adjust_value, adjust_value, adjust_value]
    simp only [adjusted, original, a, b, corrValue, diagValue, priceDen,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

theorem price_eq (v : Kind) (t : ℝ) :
    s.price v t = 250*(s.adjusted v (Kind.arg v.e t) - 2*s.zoneValue v.i v.j t) := by
  simp only [price, polynomial, PolynomialPair.value, cheb_eq, zon_eq, cheb_value, zon_value,
    priceDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end Input
end T22.Rank.Scalar
