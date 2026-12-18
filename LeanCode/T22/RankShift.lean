import T22.RankCorrection

/-! Complete squares on all 22 vertices, then charge every diagonal
equally to its 21 incident pairs. -/
noncomputable section
namespace T22.Rank
open Finset Labels
open scoped RealInnerProductSpace

theorem directed_sum (f : Pairs) :
    pairs (fun i j => f i j + f j i) =
    ∑ i, ∑ j ∈ (univ.erase i : Finset Label), f i j :=
  have term (i j : Label) :
      (if j ≠ i then f i j else 0) =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) :=
    (lt_trichotomy i j).elim
      (fun h => by simp [h, h.ne', h.asymm])
      (fun h => h.elim (fun e => by simp [e]) fun h => by simp [h, h.ne, h.asymm])
  have row (i : Label) : (∑ j ∈ (univ.erase i : Finset Label), f i j) =
      ∑ j, if j ≠ i then f i j else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext j; simp) (fun _ _ => rfl)
  by
    rw [pairs_add f (fun i j => f j i)]
    simp only [pairs, row, term, sum_add_distrib]
    rw [sum_comm (f := fun i j : Label => if j < i then f i j else 0)]

theorem equal_charge (a : Label → ℝ) :
    pairs (fun i j => (a i + a j)/21) = ∑ i, a i :=
  have hp := directed_sum (fun i _ => a i / 21)
  have row (i : Label) : (∑ _j ∈ (univ.erase i : Finset Label), a i / 21) = a i := by
    simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, show Fintype.card Label = 22 by decide,
      nsmul_eq_mul]
    norm_num
    ring
  by simpa only [add_div, row] using! hp

namespace Scalar

def Z (q : ℕ) (Y : Config) (i : Label) (r : ℕ) : ℝ :=
  ∑ j ∈ (univ.erase i : Finset Label), phi (edge q i j).toNat ⟪Y i,Y j⟫ r

def rooted (q : ℕ) (Y : Config) : ℝ := ∑ i, ∑ r ∈ range 16, (Z q Y i r)^2
def hNorm (q : ℕ) := ∑ i, ∑ r ∈ range 16, h (cls q i) r ^ 2
def yNorm (q : ℕ) := ∑ i, ∑ k ∈ range 5, fixed.yValue (cls q i) k ^ 2

variable {Y : Config} {q : ℕ}

theorem cls_lt (hm : ValidCounts q) (i : Label) : cls q i < 7 :=
  have hd := hm.deg i
  by unfold cls; omega

theorem diag_sum (hm : ValidCounts q) :
    ∑ i, diag q i = hNorm q + yNorm q := by
  simp only [diag, diag_eq (cls_lt hm _), sum_add_distrib, hNorm, yNorm]

theorem zone_sum (hy : admissible Y) (q : ℕ) :
    0 ≤ yNorm q + 2 * pairs (zone q Y) :=
  have hs (i j : Label) : zone q Y i j = zone q Y j i := by
    rw [zone, zone, real_inner_comm, zone_swap]
  have hd (i : Label) : zone q Y i i = ∑ k ∈ range 5, fixed.yValue (cls q i) k ^ 2 := by
    simp [zone, Input.zoneValue, hy.2, leg_one, sq]
  have hz : 0 ≤ ∑ i, ∑ j, zone q Y i j :=
    let f := fun i j k => fixed.yValue (cls q i) k * fixed.yValue (cls q j) k *
          leg (k+1) ⟪Y i,Y j⟫
    calc
      _ ≤ ∑ k ∈ range 5, ∑ i, ∑ j, f i j k :=
        sum_nonneg fun k hk => zonal_nonneg hy (k := k+1) (by have := mem_range.mp hk; omega) _
      _ = ∑ i, ∑ k ∈ range 5, ∑ j, f i j k := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  by simpa only [split_sum _ hs, hd, yNorm] using! hz

theorem corr_sum (hm : ValidCounts q) (Y : Config) :
    pairs (fun i j => corr q Y i j + corr q Y j i) =
      ∑ i, ∑ r ∈ range 16, h (cls q i) r * Z q Y i r := by
  rw [directed_sum (corr q Y)]
  simp only [corr, corr_eq _ _ (cls_lt hm _), Z, mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem square_sum (hm : ValidCounts q) (Y : Config) :
    0 ≤ rooted q Y + hNorm q + 2 * pairs (fun i j => corr q Y i j + corr q Y j i) := by
  rw [corr_sum hm]
  simp only [rooted, hNorm, mul_sum, ← sum_add_distrib]
  exact sum_nonneg fun i _ => sum_nonneg fun r _ =>
    by linarith only [sq_nonneg (Z q Y i r + h (cls q i) r)]

theorem fee_bound (hy : admissible Y) (hm : ValidCounts q) :
    0 ≤ rooted q Y + pairs (fee q Y) := by
  unfold fee
  simp only [pairs_add, pairs_scale, equal_charge, diag_sum hm]
  have hp := square_sum hm Y
  rw [pairs_add] at hp
  linarith only [hp, zone_sum hy q]

/-- The unshifted spectral estimate, prior to any degree correction.
The order-zero rooted squares must still be present. -/
def Spectral (Y : Config) (q : ℕ) (U : ℝ) : Prop :=
  base U + pairs (origin q Y) + rooted q Y ≤ energy Y - U

theorem shift {U : ℝ} (hy : admissible Y) (hm : ValidCounts q) (hs : Spectral Y q U) :
    250 * base U + pairs (valuation q Y) ≤ 250 * (energy Y - U) := by
  have hp : valuation q Y = fun i j => 250 * (origin q Y i j - fee q Y i j) :=
    funext fun i => funext fun j => valuation_eq q Y i j
  rw [hp, pairs_scale, pairs_sub]
  unfold Spectral at hs
  linarith only [hs, fee_bound hy hm]

end Scalar
end T22.Rank
