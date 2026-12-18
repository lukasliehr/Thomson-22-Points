import T22.PriceLoss

/-! Joint lower chord bounds for the surviving paths and all paths.
The same bound, with a vanishing denominator, gives -1 at zero paths. -/
noncomputable section
namespace T22.Price
open Finset Rank Rank.Labels
open scoped RealInnerProductSpace

def pathMin (c : ℕ) (x : ℝ) : ℝ :=
  2*x^2 / (c * ((205+795*(c:ℝ))/1000)) - 1

variable {Y : Config} {q : ℕ} {i j : Label}

theorem path_estimate (hy : Census.State Y q) (W : Finset Label)
    (x : ℝ) (hx : 0 ≤ x) (hl : 2*x ≤ ⟪Y i + Y j,∑ k ∈ W, Y k⟫) :
    pathMin W.card x ≤ ⟪Y i,Y j⟫ :=
  have ha := hy.minimal.1
  if h : W.card = 0 then by simpa [pathMin,h] using! gram_lower ha i j
  else
    have hn : 0 < (W.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hp : 0 < W.card * ((205+795*(W.card:ℝ))/1000) := by positivity
    have hs := pow_le_pow_left₀ (show 0 ≤ 2*x by positivity) hl 2
    have ht := hs.trans ((inner_sq_le _ _).trans
      (mul_le_mul_of_nonneg_left (aggregate ha hy.cap W) (sq_nonneg _)))
    have eh : ‖Y i + Y j‖^2 = 2 * (⟪Y i,Y j⟫ + 1) :=
      (norm_add_sq_real _ _).trans (by rw [ha.2,ha.2]; ring)
    have hm : (2*x)^2 ≤ 2*(⟪Y i,Y j⟫ + 1) * (W.card * ((205+795*(W.card:ℝ))/1000)) :=
      ht.trans_eq (congrArg (· * _) eh)
    (sub_le_iff_le_add).mpr ((div_le_iff₀ hp).mpr (by linarith only [hm]))

theorem true_path (k : Label) (hk : k ∈ direct Y i j) :
    2*(0.475:ℝ) ≤ ⟪Y i + Y j,Y k⟫ :=
  let ⟨a,b⟩ := mem_inter.mp hk
  (two_mul _).trans_le ((add_le_add (DrawingCounts.mem_neighbors.mp a).2
    (DrawingCounts.mem_neighbors.mp b).2).trans_eq (inner_add_left _ _ _).symm)

theorem kept_sum (Y : Config) (i j : Label) :
    2 * (DrawingCounts.common Y i j * (0.475:ℝ)) ≤
      ∑ k ∈ direct Y i j, ⟪Y i + Y j,Y k⟫ :=
  calc
    _ = ∑ _k ∈ direct Y i j, (2*(0.475:ℝ)) :=
      by simp only [DrawingCounts.common,direct,sum_const,nsmul_eq_mul,mul_left_comm]
    _ ≤ _ := sum_le_sum (true_path (i := i) (j := j))

theorem lost_sum_min (hy : Census.State Y q) (i j : Label) :
    2 * (lost q (actual Y q) i j * (0.334978:ℝ)) ≤
      ∑ k ∈ allPaths q i j \ direct Y i j, ⟪Y i + Y j,Y k⟫ :=
  calc
    _ = ∑ _k ∈ allPaths q i j \ direct Y i j, (2*(0.334978:ℝ)) :=
      by simp only [lost, loss_eq, sum_const,nsmul_eq_mul,mul_left_comm]
    _ ≤ _ := sum_le_sum fun k hk =>
      let ⟨a,b⟩ := mem_inter.mp (mem_sdiff.mp hk).1
      (two_mul _).trans_le ((add_le_add (hy.edgeLo i k ((neighbor _ _ _).mp a))
        (hy.edgeLo j k ((neighbor _ _ _).mp b))).trans_eq (inner_add_left _ _ _).symm)


def floor (c h : ℕ) : ℝ :=
  max (pathMin (c-h) ((c-h : ℕ) * (0.475:ℝ)))
    (pathMin c ((c-h : ℕ) * (0.475:ℝ) + h * (0.334978:ℝ)))

theorem paths (hy : Census.State Y q) (i j : Label) :
    floor (Rank.common q i j) (lost q (actual Y q) i j) ≤ ⟪Y i,Y j⟫ :=
  have e : Rank.common q i j - lost q (actual Y q) i j = DrawingCounts.common Y i j :=
    Nat.sub_eq_of_eq_add ((lost_eq hy i j).symm.trans (add_comm _ _))
  have hl := path_estimate (i := i) (j := j) hy (direct Y i j)
    (DrawingCounts.common Y i j * (0.475:ℝ)) (by positivity)
    ((kept_sum Y i j).trans_eq (inner_sum _ _ _).symm)
  have hh : 2 * (DrawingCounts.common Y i j * (0.475:ℝ) +
      lost q (actual Y q) i j * 0.334978) ≤ ⟪Y i + Y j,∑ k ∈ allPaths q i j, Y k⟫ :=
    (mul_add _ _ _).trans_le ((add_le_add (kept_sum Y i j) (lost_sum_min hy i j)).trans_eq
      ((add_comm _ _).trans ((sum_sdiff (direct_sub hy i j)).trans (inner_sum _ _ _).symm)))
  have hu := path_estimate hy (allPaths q i j) _ (by positivity) hh
  by simpa only [floor,e,allPaths,common_card] using! (max_le hl hu)

end T22.Price
