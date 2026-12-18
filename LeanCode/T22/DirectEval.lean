import T22.DirectEnvelope

/-! Coefficient identities for the 250 and 292 rank screens. A common
denominator 2^98 · 21 · 10^7 accounts for both dyadic factors, shares
of the diagonal, and rounded triple losses. -/
noncomputable section
namespace T22.Rank.Direct
open Finset CAP.Wsos Scalar

def coeff (e i k : ℕ) : ℤ :=
  isum (fun r => rSlot e k r * Aug.raw (min i 3) r) 16

def diagonalSq (i : ℕ) : ℤ :=
  isum (fun r => Aug.raw (min i 3) r ^ 2) 16 +
  isum (fun r => Aug.raw (min i 3) (16+r) ^ 2) 4 +
  isum (fun r => isum (fun k => Aug.extra k (min i 3) r ^ 2) 5) 4

def inner5 (i j k : ℕ) : ℤ :=
  isum (fun r => Aug.extra k (min i 3) r * Aug.extra k (min j 3) r) 4

def leftRow (v : Kind) (k : ℕ) : ℤ :=
  let e : ℤ := v.e
  let d := (v.i:ℤ) + v.j
  let c : ℤ := v.c;
  -((12-d+2*e+c)*fixed.adjust v.e 0 k + (8+d-2*e-2*c)*fixed.adjust v.e 1 k +
    c*fixed.adjust v.e 2 k) * 2^17 -
    (2*21*10^7)*(coeff v.e v.i k + coeff v.e v.j k) -
    (if k = 0 then 10^7*(diagonalSq v.i + diagonalSq v.j) else 0)

def rightRow (v : Kind) (k : ℕ) := -(2*21*10^7 : ℤ) * inner5 v.i v.j k

def amountPoly (v : Kind) : PolynomialPair :=
  ⟨Scalar.power (leftRow v), Scalar.legPower (rightRow v)⟩

theorem diagonal_eq (i : ℕ) : (diagonalSq i : ℝ) / 2^98 = norm2 i := by
  simp only [diagonalSq, isum_eq, Int.cast_add, Int.cast_sum, Int.cast_pow,
    norm2, Aug.h, Aug.y, div_pow, ← pow_mul, show 49 * 2 = 98 by rfl, add_div, sum_div]

theorem core_eq (e i : ℕ) (t : ℝ) :
    cheb (coeff e i) (Kind.arg e t) / 2^98 = coreDot e i t :=
  have h : cheb (coeff e i) (Kind.arg e t) =
      ∑ k ∈ range 10, ∑ r ∈ range 16,
        (rSlot e k r : ℝ) * (Aug.raw (min i 3) r : ℝ) * tV (Kind.arg e t) k := by
    simp only [cheb, coeff, isum_eq, Int.cast_sum, sum_mul, Int.cast_mul]
  by
    rw [h, sum_comm, sum_div]
    exact sum_congr rfl fun r _ => by
      simp only [phi, Aug.h, sum_div, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

theorem right_eq (v : Kind) (t : ℝ) :
    zon (rightRow v) t = -(2^98*21*10^7 : ℝ) *
      ∑ r ∈ range 4, 2 * power v.i v.j r t := by
  simp only [zon, rightRow, inner5, isum_eq, Int.cast_neg, Int.cast_mul, Int.cast_pow,
    Int.cast_sum, Int.cast_ofNat, power, Aug.y, sum_mul, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem left_eq (v : Kind) (x : ℝ) :
    cheb (leftRow v) x =
      -((12-((v.i:ℝ)+v.j)+2*v.e+v.c) * cheb (fixed.adjust v.e 0) x +
        (8+((v.i:ℝ)+v.j)-2*v.e-2*v.c) * cheb (fixed.adjust v.e 1) x +
        v.c * cheb (fixed.adjust v.e 2) x) * 2^17 -
        (2*21*10^7)*(cheb (coeff v.e v.i) x + cheb (coeff v.e v.j) x) -
        10^7*((diagonalSq v.i:ℝ)+diagonalSq v.j) := by
  simp only [cheb, leftRow, Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_pow, apply_ite (fun z : ℤ => (z : ℝ)),
    Int.cast_zero, neg_mul, sub_mul, add_mul, ite_mul, zero_mul, mul_assoc, sum_neg_distrib,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_range, Nat.zero_lt_succ,
    if_true, show tV x 0 = 1 by rfl, mul_one, mul_add, mul_right_comm _ ((2:ℝ)^17)]
  simp only [sum_mul, mul_assoc]

set_option maxHeartbeats 1200000 in
theorem amount_eq (v : Kind) (t : ℝ) :
    amount v t = (8 * eval9 (amountPoly v).left (Kind.arg v.e t) +
      eval9 (amountPoly v).right t) / (8 * 2^98 * 21 * 10^7) := by
  simp only [amountPoly, cheb_eq, zon_eq, left_eq, right_eq, amount, fee,
    ← core_eq, ← diagonal_eq, Input.adjust_value, priceDen, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_pow, Input.original]
  ring

end T22.Rank.Direct
