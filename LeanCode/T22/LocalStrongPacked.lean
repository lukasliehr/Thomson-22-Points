import CAP.Core.PackedLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-!
A14. The packed minimum test, using Lean4CAP's slot arithmetic.
Only the selected rows take part in the comparison. All entries, including
the ones outside the selected range, must satisfy the size bound.
-/

namespace T22.Packed

open CAP Finset

/-- Restrict to a consecutive block of 64-bit rows. -/
def slice (a start count : ℕ) : ℕ :=
  a / 2 ^ (64 * start) % 2 ^ (64 * count)

/-- Compare all active rows to a proposed minimum simultaneously. -/
def minOK (a count hint : ℕ) : Bool :=
  let x := slot 64 a hint
  let s := ones 64 count
  decide (hint < count) && decide (x < 2^63) &&
    ((a + (2^63 - x) * s) &&& (2^63 * s) == 2^63 * s)

variable {f : ℕ → ℕ} {m hint start count : ℕ}

theorem fits (hf : ∀ j, j < m → f j < 2^63) :
    ∀ j, j < m → f j < 2^64 :=
  fun j hj => (hf j hj).trans (by decide)

theorem slice_eq (hf : ∀ j, j < m → f j < 2^63) (hs : start + count ≤ m) :
    slice (packSum 64 m f) start count = packSum 64 count (fun j => f (j + start)) := by
  rw [slice, packSum_div 64 start m f (by omega) (fun j hj => fits hf j (by omega)),
    packSum_mod 64 count (m - start) _ (by omega) (fun j hj => fits hf (j + start) (by omega))]

theorem shifted_bound (hf : ∀ j, j < m → f j < 2^63) (x : ℕ) :
    ∀ j, j < m → f j + (2^63 - x) < 2^64 :=
  fun j hj => Nat.add_lt_add_of_lt_of_le (hf j hj) (Nat.sub_le (2^63) x)

/-- The high flag test extracts the inequality in every slot. -/
theorem flag_bound (hf : ∀ j, j < m → f j < 2^63) {x : ℕ}
    (hx : x < 2^63)
    (h : (packSum 64 m f + (2^63 - x) * ones 64 m) &&& (2^63 * ones 64 m)
      = 2^63 * ones 64 m) (j : ℕ) (hj : j < m) : x ≤ f j :=
  let hit := CAP.slots_bounds_of_and_hi 64 63 m (2^63)
    (fun k => f k + (2^63 - x)) (by decide) (by decide) (shifted_bound hf x)
    (by simpa only [ones_eq _ _ (by decide : 0 < 64), packSum_add_const,
      show (2:ℕ)^64 - 2^63 = 2^63 by decide] using h) j hj
  by omega

theorem minOK_sound (hf : ∀ j, j < m → f j < 2^63)
    (h : minOK (packSum 64 m f) m hint = true) :
    hint < m ∧ ∀ j, j < m → f hint ≤ f j := by
  simp only [minOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, (slot_packSum 64 m f (fits hf) hint h.1.1) ▸ flag_bound hf h.1.2 h.2⟩



/- Integer weighted sums before and after adding the lane bias. -/
variable {ι : Type} [Fintype ι]

def score (b : ℕ → ι → ℤ) (w : ι → ℤ) (j : ℕ) : ℤ :=
  ∑ k, w k * b j k

def digit (b : ℕ → ι → ℤ) (w : ι → ℤ) (j : ℕ) : ℕ :=
  (2^62 + score b w j).toNat

def col (m : ℕ) (b : ℕ → ι → ℤ) (k : ι) : ℤ :=
  ∑ j ∈ range m, b j k * 2^(64*j)

def combined (m : ℕ) (b : ℕ → ι → ℤ) (w : ι → ℤ) : ℤ :=
  2^62 * (ones 64 m : ℤ) + ∑ k, w k * col m b k

variable {b : ℕ → ι → ℤ} {w : ι → ℤ}

structure Budget (m : ℕ) (b : ℕ → ι → ℤ) (w : ι → ℤ) : Prop where
  coeff : ∀ j, j < m → ∀ k, |b j k| ≤ 2^28
  weight : ∑ k, |w k| < 2^34

theorem score_bound (h : Budget m b w) {j : ℕ} (hj : j < m) :
    |score b w j| < 2^62 :=
  calc
    _ ≤ ∑ k, |w k * b j k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |w k| * 2^28 := sum_le_sum fun k _ =>
      (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h.coeff j hj k) (abs_nonneg _))
    _ = (∑ k, |w k|) * 2^28 := (sum_mul ..).symm
    _ < (2^34 : ℤ) * 2^28 := mul_lt_mul_of_pos_right h.weight (by decide)
    _ = 2^62 := by decide


theorem digit_cast (h : Budget m b w) {j : ℕ} (hj : j < m) :
    (digit b w j : ℤ) = 2^62 + score b w j :=
  Int.toNat_of_nonneg (by linarith [(abs_lt.mp (score_bound h hj)).1])

theorem digit_bound (h : Budget m b w) (j : ℕ) (hj : j < m) :
    digit b w j < 2^63 :=
  let hd := digit_cast h hj
  let hs := (abs_lt.mp (score_bound h hj)).2
  by omega

theorem combined_eq (h : Budget m b w) :
    combined m b w = (packSum 64 m (digit b w) : ℤ) := by
  simp only [combined, col, ones_eq 64 m (by decide), packSum, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun j hj =>
    by simp only [digit_cast h (mem_range.mp hj), score, add_mul, sum_mul, mul_assoc]



/-- A single pair's packed check, for precomputed signed columns. -/
def rowOK (m start count hint : ℕ) (a : ℤ) : Bool :=
  decide (start + count ≤ m) && minOK (slice a.toNat start count) count hint

def lower (a : ℤ) (start hint : ℕ) : ℤ :=
  (slot 64 a.toNat (hint + start) : ℤ) - 2^62

theorem digit_le (h : Budget m b w) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hij : digit b w i ≤ digit b w j) : score b w i ≤ score b w j :=
  let ei := digit_cast h hi
  let ej := digit_cast h hj
  by omega

theorem lower_eq (h : Budget m b w) (hi : hint + start < m) :
    lower (combined m b w) start hint = score b w (hint + start) := by
  simp only [lower, combined_eq h, Int.toNat_natCast,
    slot_packSum 64 m _ (fits (digit_bound h)) _ hi, digit_cast h hi, add_sub_cancel_left]

/-- A successful check recovers the true minimum, allowing ties. -/
theorem rowOK_sound (h : Budget m b w)
    (hr : rowOK m start count hint (combined m b w) = true) :
    hint < count ∧
    lower (combined m b w) start hint = score b w (hint + start) ∧
    ∀ j, j < count → lower (combined m b w) start hint ≤ score b w (j + start) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, combined_eq h, Int.toNat_natCast] at hr
  exact
    let hs := hr.1
    let hm := minOK_sound (m := count) (hint := hint) (f := fun j => digit b w (j + start))
      (fun j hj => digit_bound h _ (by omega))
      (by simpa only [slice_eq (digit_bound h) hs] using hr.2)
    let hh := hm.1
    let hl := lower_eq (hint := hint) (start := start) h (by omega)
    ⟨hh, hl, fun j hj => hl.le.trans (digit_le h (by omega) (by omega) (hm.2 j hj))⟩



end T22.Packed
