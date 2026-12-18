import T22.RankCounts
import Mathlib.Tactic.FieldSimp

/-! Section 5. Mesh product intervals deduced from the common-neighbor path bound. -/
noncomputable section
namespace T22.Rank
open Finset Labels
open scoped RealInnerProductSpace

variable {Y : Config} {q : ℕ}

structure Mesh (Y : Config) (q : ℕ) : Prop extends ValidCounts q where
  cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 0.795
  edgeLo : ∀ i j, edge q i j = true → 0.334978 ≤ ⟪Y i,Y j⟫
  full : ∀ i j, i < j → edge q i j = true → min (degree q i) (degree q j) = 4 → 0.475 ≤ ⟪Y i,Y j⟫
  nonedge : ∀ i j, i < j → edge q i j = false → ⟪Y i,Y j⟫ ≤ 0.475
  gapZero : ∀ i j, i < j → edge q i j = false → common q i j = 0 → ⟪Y i,Y j⟫ ≤ 0.115
  gapOne : ∀ i j, i < j → edge q i j = false → common q i j = 1 → ⟪Y i,Y j⟫ ≤ 0.435

theorem gram_lower (hy : admissible Y) (i j : Label) : -1 ≤ ⟪Y i,Y j⟫ :=
  have hn := norm_add_sq_real (Y i) (Y j)
  by
    rw [hy.2,hy.2] at hn
    linarith only [hn, sq_nonneg ‖Y i + Y j‖]

theorem aggregate (hy : admissible Y)
    (hc : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 0.795) (W : Finset Label) :
    ‖∑ k ∈ W, Y k‖^2 ≤ W.card * ((205 + 795 * W.card) / 1000 : ℝ) :=
  have hrow (k : Label) (hk : k ∈ W) :
      ∑ l ∈ W, ⟪Y k,Y l⟫ ≤ (205 + 795 * W.card) / 1000 :=
    calc
      _ ≤ ∑ l ∈ W, ((795 : ℝ)/1000 + if l = k then 205/1000 else 0) :=
        sum_le_sum fun l _ =>
          if e : l = k then by norm_num [e, hy.2] else
            by simpa only [if_neg e, add_zero, show (0.795 : ℝ) = 795/1000 by norm_num]
               using! hc k l (Ne.symm e)
      _ = _ := by simp [sum_add_distrib, hk]; ring
  calc
    _ = ∑ k ∈ W, ∑ l ∈ W, ⟪Y k,Y l⟫ := by rw [← real_inner_self_eq_norm_sq, sum_inner]; simp only [inner_sum]
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul] using! sum_le_sum hrow


/-- This form includes the empty set where cancellation of k is invalid. -/
def pathLow (c : ℕ) : ℝ :=
  2 * 334978^2 * c / (10^9 * (205 + 795*c)) - 1

private theorem cancel_count (n : ℕ) (t : ℝ) (ht : -1 ≤ t)
    (h : ((n:ℝ)*(669956/1000000))^2 ≤ (1+2*t+1)*(n*((205+795*n)/1000))) :
    pathLow n ≤ t :=
  (Nat.eq_zero_or_pos n).elim
    (fun e => by simpa only [e, pathLow, Nat.cast_zero, mul_zero, zero_div, zero_sub] using ht)
    (fun e =>
      have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr e
      have hd : 0 < 10^9 * (205 + 795*(n:ℝ)) := by positivity
      (sub_le_iff_le_add).mpr ((div_le_iff₀ hd).mpr
        (le_of_mul_le_mul_left (by linarith only [h]) hn)))

theorem inner_sq_le (v w : V) : ⟪v,w⟫^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using real_inner_mul_inner_self_le v w

theorem cauchy (hy : admissible Y) (hm : Mesh Y q) (i j : Label) :
    pathLow (common q i j) ≤ ⟪Y i,Y j⟫ :=
  let W := neighbors q i ∩ neighbors q j
  have hl : W.card * (669956/1000000 : ℝ) ≤ ⟪Y i + Y j, ∑ k ∈ W, Y k⟫ :=
    calc
      _ = ∑ _ ∈ W, (669956/1000000:ℝ) := by simp
      _ ≤ _ := by
        rw [inner_sum]
        exact sum_le_sum fun k hk =>
          have h₁ := hm.edgeLo i k (mem_filter.mp (mem_inter.mp hk).1).2
          have h₂ := hm.edgeLo j k (mem_filter.mp (mem_inter.mp hk).2).2
          by rw [inner_add_left]; linarith only [h₁,h₂]
  have h1 := pow_le_pow_left₀ (show 0 ≤ W.card * (669956/1000000 : ℝ) by positivity) hl 2
  have h2 := h1.trans ((inner_sq_le _ _).trans
    (mul_le_mul_of_nonneg_left (aggregate hy hm.cap W) (sq_nonneg _)))
  cancel_count _ _ (gram_lower hy i j)
    (by simpa only [norm_add_sq_real, hy.2, one_pow, W, common_card] using! h2)

end T22.Rank
