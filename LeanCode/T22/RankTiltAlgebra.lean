import T22.RankTiltData
import T22.RankShift

/-! Complete the square with an arbitrary choice of a feature row at
each label. Choices for two vertices of the same degree can differ. -/
noncomputable section
namespace T22.Rank.Tilt
open T22.Site Rank Rank.Scalar Rank.Labels Finset CAP.Enum CAP.Wsos
open scoped RealInnerProductSpace

def h (i r : ℕ) : ℝ := (shift i r : ℝ) / 2^32
def product (i k : ℕ) := isum (fun r => roots k r * shift i r) 16
def squared (i : ℕ) := isum (fun r => (shift i r)^2) 16 + isum (fun r => (siteData.y i r)^2) 5

def checkRows : Bool :=
  allBelow (fun i => (siteData.diag i == squared i) &&
    allBelow (fun k => digit siteData.corrections 96 (16*i+k) == product i k) 16) 28

set_option maxHeartbeats 3000000 in
theorem input_check : checkRows = true := by decide +kernel

private theorem data {i : ℕ} (hi : i < 28) : siteData.diag i = squared i ∧
    ∀ k < 16, digit siteData.corrections 96 (16*i+k) = product i k :=
  let ⟨hd, ht⟩ := Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp input_check i hi)
  ⟨eq_of_beq hd, fun k hk => eq_of_beq ((allBelow_iff _ _).mp ht k hk)⟩

theorem corr_dot (e : ℕ) {i k : ℕ} (hi : i < 28) (hk : k < 10) :
    siteData.corr e i k = ∑ r ∈ range 16, rSlot e k r * shift i r :=
  if he : e = 0 then
    by simpa only [Input.corr, rSlot, if_pos he, product, isum_eq] using!
      (data hi).2 k (by omega)
  else if hl : k < 6 then
    by simpa only [Input.corr, rSlot, if_neg he, if_pos hl, product, isum_eq, Nat.add_assoc] using!
      (data hi).2 (10+k) (by omega)
  else by simp [Input.corr, rSlot, he, hl]

theorem diag_eq {i : ℕ} (hi : i < 28) :
    siteData.diagValue i =
      (∑ r ∈ range 16, h i r ^ 2) + ∑ k ∈ range 5, siteData.yValue i k ^ 2 := by
  simp only [Input.diagValue, (data hi).1, squared, isum_eq, Int.cast_add, Int.cast_sum,
    Int.cast_pow, add_div, h, Input.yValue, div_pow, ← pow_mul, show 32 * 2 = 64 by rfl, sum_div]

theorem corr_eq (e : ℕ) (t : ℝ) {i : ℕ} (hi : i < 28) :
    siteData.corrValue e i (Kind.arg e t) = ∑ r ∈ range 16, h i r * phi e t r :=
  have eq : cheb (siteData.corr e i) (Kind.arg e t) =
      ∑ k ∈ range 10, ∑ r ∈ range 16,
        (rSlot e k r : ℝ) * (shift i r : ℝ) * tV (Kind.arg e t) k :=
    sum_congr rfl fun k hk => by
      rw [corr_dot e hi (mem_range.mp hk), Int.cast_sum, sum_mul]
      simp only [Int.cast_mul]
  by
    rw [Input.corrValue, eq, sum_comm, sum_div]
    exact sum_congr rfl fun r _ => by
      simp only [phi, h, sum_div, mul_sum]
      exact sum_congr rfl fun k _ => by ring


def adjusted (v : Kind) (a b : ℕ) (x : ℝ) :=
  fixed.original v x - 2*(siteData.corrValue v.e a x + siteData.corrValue v.e b x)
    - (siteData.diagValue a + siteData.diagValue b)/21

theorem coefficients (v : Kind) (u w : ℕ) (x : ℝ) :
    cheb (shifted siteData v u w) x = priceDen * adjusted v u w x :=
  let a : ℝ := 12-((v.i:ℝ)+v.j)+2*v.e+v.c
  let b : ℝ := 8+((v.i:ℝ)+v.j)-2*v.e-2*v.c
  have e : cheb (shifted siteData v u w) x =
      -(a * cheb (fixed.adjust v.e 0) x + b * cheb (fixed.adjust v.e 1) x +
        v.c * cheb (fixed.adjust v.e 2) x) -
        (2*21*10^7)*(cheb (siteData.corr v.e u) x + cheb (siteData.corr v.e w) x) -
        (2^17*10^7)*((siteData.diag u:ℝ)+siteData.diag w) := by
    simp only [cheb, shifted, a, b, Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_pow, apply_ite (fun z : ℤ => (z : ℝ)),
      Int.cast_zero, neg_mul, sub_mul, add_mul, ite_mul, zero_mul, mul_assoc, sum_neg_distrib,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_range, Nat.zero_lt_succ,
      if_true, show tV x 0 = 1 by rfl, mul_one, mul_add]
  by
    rw [e, Input.adjust_value, Input.adjust_value, Input.adjust_value]
    simp only [adjusted, Input.original, a, b, Input.corrValue, Input.diagValue, priceDen,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring


theorem zone_eval (u w : ℕ) (x : ℝ) :
    zon (harmonics siteData u w) x = -(2*priceDen : ℝ)*siteData.zoneValue u w x := by
  simp only [zon, harmonics, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat,
    Input.zoneValue, Input.yValue, priceDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem price_eq (v : Kind) (u w : ℕ) (t : ℝ) :
    price siteData v u w t = 250*(adjusted v u w (Kind.arg v.e t) - 2*siteData.zoneValue u w t) := by
  simp only [price, poly, PolynomialPair.value, cheb_eq, zon_eq, coefficients, zone_eval,
    priceDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end T22.Rank.Tilt
