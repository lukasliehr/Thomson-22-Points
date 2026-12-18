import T22.RankExpansion
import T22.RankTable

/-! The two shift arrays are the coefficients of completed squares at the
vertices and of the Legendre corrections of orders one through five. -/
noncomputable section
namespace T22.Rank.Scalar
open CAP.Enum CAP.Wsos Finset Labels
open scoped RealInnerProductSpace

def rSlot (e k r : ℕ) : ℤ :=
  if e = 0 then roots k r else if k < 6 then roots (10+k) r else 0
def phi (e : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  (∑ k ∈ range 10, (rSlot e k r : ℝ) * tV (Kind.arg e t) k) / 2^49
def h (i r : ℕ) : ℝ := (shiftH i r : ℝ) / 2^32

private theorem data {i : ℕ} (hi : i < 7) : fixed.diag i = normSq i ∧
    ∀ k < 16, digit fixed.corrections 96 (16*i+k) = product i k :=
  let ⟨hd, ht⟩ := Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp input_check i hi)
  ⟨eq_of_beq hd, fun k hk => eq_of_beq ((allBelow_iff _ _).mp ht k hk)⟩

theorem corr_dot (e : ℕ) {i k : ℕ} (hi : i < 7) (hk : k < 10) :
    fixed.corr e i k = ∑ r ∈ range 16, rSlot e k r * shiftH i r :=
  if he : e = 0 then
    by simpa only [Input.corr, rSlot, if_pos he, product, isum_eq] using!
      (data hi).2 k (by omega)
  else if hl : k < 6 then
    by simpa only [Input.corr, rSlot, if_neg he, if_pos hl, product, isum_eq, Nat.add_assoc] using!
      (data hi).2 (10+k) (by omega)
  else by simp [Input.corr, rSlot, he, hl]

theorem diag_eq {i : ℕ} (hi : i < 7) :
    fixed.diagValue i =
      (∑ r ∈ range 16, h i r ^ 2) + ∑ k ∈ range 5, fixed.yValue i k ^ 2 := by
  simp only [Input.diagValue, (data hi).1, normSq, isum_eq, Int.cast_add, Int.cast_sum,
    Int.cast_pow, add_div, h, Input.yValue, div_pow, ← pow_mul, show 32 * 2 = 64 by rfl, sum_div]

theorem corr_eq (e : ℕ) (t : ℝ) {i : ℕ} (hi : i < 7) :
    fixed.corrValue e i (Kind.arg e t) = ∑ r ∈ range 16, h i r * phi e t r :=
  have eq : cheb (fixed.corr e i) (Kind.arg e t) =
      ∑ k ∈ range 10, ∑ r ∈ range 16,
        (rSlot e k r : ℝ) * (shiftH i r : ℝ) * tV (Kind.arg e t) k :=
    sum_congr rfl fun k hk => by
      rw [corr_dot e hi (mem_range.mp hk), Int.cast_sum, sum_mul]
      simp only [Int.cast_mul]
  by
    rw [Input.corrValue, eq, sum_comm, sum_div]
    exact sum_congr rfl fun r _ => by
      simp only [phi, h, sum_div, mul_sum]
      exact sum_congr rfl fun k _ => by ring

def cls (q : ℕ) (i : Label) := degree q i - 4

def origin (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  fixed.original (kind q i j) (Kind.arg (edge q i j).toNat ⟪Y i,Y j⟫)

def corr (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  let e := (edge q i j).toNat
  fixed.corrValue e (cls q i) (Kind.arg e ⟪Y i,Y j⟫)

def diag (q : ℕ) (i : Label) : ℝ := fixed.diagValue (cls q i)

def zone (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  fixed.zoneValue (cls q i) (cls q j) ⟪Y i,Y j⟫

def fee (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  2*(corr q Y i j + corr q Y j i) + (diag q i + diag q j)/21 + 2*zone q Y i j

theorem zone_swap (i j : ℕ) (t : ℝ) :
    fixed.zoneValue i j t = fixed.zoneValue j i t :=
  sum_congr rfl fun k _ => by rw [mul_comm (fixed.yValue i k) (fixed.yValue j k)]

theorem valuation_eq (q : ℕ) (Y : Config) (i j : Label) :
    valuation q Y i j = 250 * (origin q Y i j - fee q Y i j) :=
  (le_total (degree q i) (degree q j)).elim
    (fun hi => by
      simp only [valuation, Input.price_eq, Input.adjusted, origin, fee, corr, diag, zone,
        cls, kind, min_eq_left hi, max_eq_right hi, edge_swap q j i,
        real_inner_comm (Y i) (Y j)]
      ring)
    (fun hj => by
      simp only [valuation, Input.price_eq, Input.adjusted, origin, fee, corr, diag, zone,
        cls, kind, min_eq_right hj, max_eq_left hj, edge_swap q j i,
        real_inner_comm (Y i) (Y j), zone_swap (degree q j - 4) (degree q i - 4)]
      ring)

end T22.Rank.Scalar
