import T22.RankBern
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Evaluation of a pair of degree-nine polynomials on two rational affine grids.
Raw integers remain unbounded throughout the checker. -/
noncomputable section
namespace T22.Rank
open Finset CAP.Enum Thomson22.Scalar

structure Grid where
  start : ℤ
  step : ℤ
  den : ℕ

def Grid.point (a : Grid) (x : ℝ) : ℝ := ((a.start:ℝ) + a.step * x) / a.den
def Grid.num (a : Grid) (k : ℕ) : ℤ := a.start + a.step * k

theorem Grid.poly (a : Grid) : PolyFn 1 (fun x => a.point x) :=
  by simpa only [Grid.point, div_eq_inv_mul] using!
    ((((PolyFn.const (a.start:ℝ) 1).add (PolyFn.variable.scale a.step))).scale (a.den:ℝ)⁻¹)

def eval9 (w : ℕ → ℤ) (x : ℝ) := ∑ k ∈ range 10, (w k : ℝ) * x^k

theorem poly_sum {f : ℕ → ℝ → ℝ} :
    ∀ n : ℕ, (∀ i < n, PolyFn 9 (f i)) → PolyFn 9 (fun x => ∑ i ∈ range n, f i x)
  | 0, _ => by simpa only [sum_range_zero] using! PolyFn.const 0 9
  | n+1, h => by simpa only [sum_range_succ] using!
      ((poly_sum n (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h n (Nat.lt_succ_self n)))

theorem eval9_poly (w : ℕ → ℤ) (a : Grid) : PolyFn 9 (fun x => eval9 w (a.point x)) :=
  poly_sum (f := fun i x => (w i:ℝ) * a.point x ^ i) 10
    (fun i hi => ((a.poly.power i).raise (Nat.le_of_lt_succ hi)).scale _)

def isum (v : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i s => s + v i)

theorem isum_eq (v : ℕ → ℤ) : ∀ n, isum v n = ∑ i ∈ range n, v i
  | 0 => (sum_range_zero _).symm
  | n+1 => (congrArg (· + v n) (isum_eq v n)).trans (sum_range_succ _ n).symm

def int9 (w : ℕ → ℤ) (a : Grid) (k : ℕ) :=
  isum (fun i => w i * a.num k ^ i * (a.den : ℤ)^(9-i)) 10

theorem int9_eq (w : ℕ → ℤ) (a : Grid) (ha : 0 < a.den) (k : ℕ) :
    (int9 w a k : ℝ) = (a.den:ℝ)^9 * eval9 w (a.point k) :=
  have eq : (a.num k : ℝ) = a.point k * a.den := by
    simp [Grid.num, Grid.point, div_mul_cancel₀ _ (Nat.cast_pos.mpr ha : (0:ℝ) < a.den).ne']
  have term (i : ℕ) (hi : i ∈ range 10) :
      ((w i * a.num k ^ i * (a.den:ℤ)^(9-i) : ℤ) : ℝ) =
      (a.den:ℝ)^9 * ((w i:ℝ) * a.point k ^ i) :=
    have e : i + (9-i) = 9 := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
    by simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, eq, mul_pow, mul_assoc,
         ← pow_add, e, mul_left_comm ((a.den:ℝ)^9), mul_comm ((a.den:ℝ)^9) (a.point _ ^ _)]
  by simpa only [int9, isum_eq, Int.cast_sum, eval9, mul_sum] using!
    sum_congr (s₁ := range 10) rfl term

structure PolynomialPair where
  left : ℕ → ℤ
  right : ℕ → ℤ

def priceDen : ℕ := 2^81 * 21 * 10^7

namespace PolynomialPair

def value (p : PolynomialPair) (u t : ℝ) : ℝ :=
  250 / (8 * priceDen : ℝ) * (8 * eval9 p.left u + eval9 p.right t)

def denominator (a b : Grid) : ℕ := 8 * priceDen * a.den^9 * b.den^9

def numerator (p : PolynomialPair) (a b : Grid) (k : ℕ) : ℤ :=
  250 * (8 * int9 p.left a k * (b.den:ℤ)^9 + int9 p.right b k * (a.den:ℤ)^9)

theorem poly (p : PolynomialPair) (a b : Grid) :
    PolyFn 9 (fun x => p.value (a.point x) (b.point x)) :=
  (((eval9_poly p.left a).scale 8).add (eval9_poly p.right b)).scale _

theorem numerator_eq (p : PolynomialPair) {a b : Grid}
    (ha : 0 < a.den) (hb : 0 < b.den) (k : ℕ) :
    (p.numerator a b k : ℝ) = denominator a b * p.value (a.point k) (b.point k) :=
  by
    simp only [numerator, denominator, value, Int.cast_mul, Int.cast_add, Int.cast_pow,
     Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
     int9_eq _ _ ha, int9_eq _ _ hb, priceDen]
    ring

def agrees (p : PolynomialPair) (a b : Grid) (g : ℕ) (l : List ℤ) : Bool :=
  allBelow (fun k => g * p.numerator a b k == denominator a b * bint (l.length-1) l k) 10

theorem sound {p : PolynomialPair} {a b : Grid} {q : ℤ} {g : ℕ} {l : List ℤ} {t : Cuts}
    (ha : 0 < a.den) (hb : 0 < b.den) (hm : p.agrees a b g l = true)
    (hc : check q g l t = true) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (q:ℝ) ≤ 1000000 * p.value (a.point x) (b.point x) :=
  interp_bound (p.poly a b) (by unfold denominator priceDen; positivity)
     (p.numerator_eq ha hb) hm hc hx hx'

end PolynomialPair
end T22.Rank
