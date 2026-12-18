import T22.RankSpan
import T22.RankDomain
import T22.RankKernel

/-! The scalar screen. Every pair in an admissible mesh receives the
corresponding integer floor, including interval endpoints. -/
noncomputable section
namespace T22.Rank
open scoped RealInnerProductSpace
open Finset

abbrev Pairs := Label → Label → ℝ

theorem pairs_add (f g : Pairs) :
    pairs (fun i j => f i j + g i j) = pairs f + pairs g := by
  simp only [pairs, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem pairs_sub (f g : Pairs) :
    pairs (fun i j => f i j - g i j) = pairs f - pairs g := by
  simp only [pairs, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem pairs_scale (c : ℝ) (f : Pairs) :
    pairs (fun i j => c * f i j) = c * pairs f := by
  simp only [pairs, mul_sum, mul_ite, mul_zero]

theorem pairs_congr {f g : Pairs} (h : ∀ i j, i < j → f i j = g i j) : pairs f = pairs g :=
  (pairs_mono (fun i j hi => (h i j hi).le)).antisymm (pairs_mono (fun i j hi => (h i j hi).ge))

namespace Scalar

def base (U : ℝ) : ℝ := 1540 * (C₀:ℝ)/2^49 - 22 * (zsum:ℝ)/2^98 - U

theorem base_bound {U : ℝ} (hu : U ≤ 18528753615/100000000) :
    -14304781 ≤ 250000000 * base U :=
  have he := (Int.cast_le (R := ℝ)).mpr base_check
  by
    push_cast at he
    unfold base
    linarith only [hu, he]

def entry (q : ℕ) (i j : Label) : ℤ := scores (kind q i j)
def score (q : ℕ) : ℤ := -14304781 + pairs (entry q)

def net (q : ℕ) : ℤ := -14304781 + total fun i => total fun j =>
  if i < j then entry q i j else 0

theorem net_eq (q : ℕ) : net q = score q := by simp only [net, score, pairs, total_eq]

def valuation (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  fixed.price (kind q i j) ⟪Y i,Y j⟫

variable {q : ℕ} {Y : Config} {U : ℝ}

theorem pair_bound (hy : admissible Y) (hm : Mesh Y q) {i j : Label} (hij : i < j) :
    (entry q i j : ℝ) ≤ 1000000 * valuation q Y i j :=
  floor_bound (kind_valid hm.toValidCounts hij) _ (kind_contains hy hm hij)

theorem total_bound (hy : admissible Y) (hm : Mesh Y q) :
    ((pairs (entry q) : ℤ) : ℝ) ≤ 1000000 * pairs (valuation q Y) :=
  have hp := pairs_mono (fun _ _ hij => pair_bound hy hm hij)
  by simpa only [pairs_scale, pairs, Int.cast_sum, apply_ite (fun z : ℤ => (z:ℝ)),
     Int.cast_zero, mul_sum, mul_ite, mul_zero] using! hp

theorem exclude (hy : admissible Y) (hm : Mesh Y q)
    (hu : U ≤ 18528753615/100000000)
    (hshift : 250 * base U + pairs (valuation q Y) ≤ 250 * (energy Y - U))
    (hpos : 0 < net q) : U < energy Y :=
  have hs := (Int.cast_lt (R := ℝ)).mpr hpos
  by
    simp only [net_eq, score, Int.cast_add, Int.cast_neg, Int.cast_zero, Int.cast_ofNat] at hs
    linarith only [hs, hshift, base_bound hu, total_bound hy hm]

end Scalar
end T22.Rank
