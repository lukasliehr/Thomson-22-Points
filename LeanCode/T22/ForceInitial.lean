import T22.ForceBase
import T22.ForceGain
import T22.RankFeatures
import T22.RankTable

/-! # C06. Initial Legendre minorant and exclusion of dot products ≥ .86 -/
noncomputable section
namespace T22.Force
open T22.Rank T22.Rank.Zonal Finset Matrix
open scoped RealInnerProductSpace

theorem pairs_const (c : ℝ) : pairs (fun _ _ => c) = 231 * c :=
  have ht : (22:ℝ)*c + 2 * pairs (fun _ _ => c) = 22 * (22 * c) := by
    simpa [pairs_scale, Label] using (split_sum (fun _ _ => c) (fun _ _ => rfl)).symm
  by linarith only [ht]


variable {X : Config}
theorem zonal_lower (ha : admissible X) (n : ℕ) :
    -11 ≤ pairs (fun i j => T22.Rank.Zonal.P n ⟪X i, X j⟫) :=
  have h : 0 ≤ ∑ i, ∑ j, T22.Rank.Zonal.P n ⟪X i, X j⟫ := by
    simpa [Matrix.vecMulVec] using!
      projection (posSemidef_vecMulVec_self_star (fun _ : Label => (1:ℝ))) ha.2 n
  have sym (i j : Label) : T22.Rank.Zonal.P n ⟪X i, X j⟫ = T22.Rank.Zonal.P n ⟪X j, X i⟫ :=
    congrArg _ (real_inner_comm _ _)
  have hp : 0 ≤ 22 + 2 * pairs (fun i j => T22.Rank.Zonal.P n ⟪X i, X j⟫) := by
    simpa [split_sum _ sym, ha.2, P_one, Label] using! h
  by linarith only [hp]

theorem initial_lower (ha : admissible X) :
    185.28753615 + 0.0038 <
      pairs (fun i j => initial ⟪X i, X j⟫) + 0.1168589903605 := by
  simp only [initial, pairs_add, pairs_scale, pairs_const]
  linarith only [zonal_lower ha 1, zonal_lower ha 2, zonal_lower ha 3, zonal_lower ha 4,
    zonal_lower ha 5, zonal_lower ha 6, zonal_lower ha 7, zonal_lower ha 10,
    zonal_lower ha 11, zonal_lower ha 12, zonal_lower ha 13]

theorem chord (ha : admissible X) (i j : Label) :
    ⟪X i,X j⟫ = 1 - ‖X i-X j‖^2 / 2 := by
  rw [norm_sub_sq_real, ha.2 i, ha.2 j]
  ring

theorem chord_pos (ha : admissible X) {i j : Label} (hne : i ≠ j) :
    0 < ‖X i-X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hne))

theorem chord_upper (ha : admissible X) (i j : Label) :
    ‖X i-X j‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by norm_num [ha.2])

theorem normal_price (ha : admissible X) {i j : Label} (hne : i ≠ j) :
    initial ⟪X i,X j⟫ ≤ ‖X i-X j‖⁻¹ := by
  simpa only [add_zero, ← chord ha] using initial.bound _ (chord_pos ha hne) (chord_upper ha i j)

theorem marked_price (ha : admissible X) {i j : Label} (hne : i ≠ j)
    (ht : 0.86 ≤ ⟪X i,X j⟫) :
    initial ⟪X i,X j⟫ + 0.1168589903605 ≤ ‖X i-X j‖⁻¹ :=
  have hu : ‖X i-X j‖ ≤ 18181464567 / 34359738368 := by
    nlinarith only [ht, chord ha i j, norm_nonneg (X i-X j)]
  have hh : initial = gain := rfl
  by simpa only [← chord ha, hh, show (0.1168589903605:ℝ) = 233717980721 / 2000000000000
    from by norm_num] using gain.bound _ (chord_pos ha hne) hu

theorem marked_rejection (ha : admissible X) {i j : Label} (hij : i < j)
    (ht : 0.86 ≤ ⟪X i,X j⟫) :
    185.28753615 + 0.0038 < energy X :=
  let bump := fun r s : Label => if r = i ∧ s = j then (0.1168589903605:ℝ) else 0
  have keep : ∀ x : Label, (i < x ∧ x = j) ↔ x = j :=
    fun x => ⟨And.right, fun e => ⟨e.symm ▸ hij, e⟩⟩
  have hb : pairs bump = 0.1168589903605 :=
    calc
      _ = ∑ r, if r = i then (0.1168589903605:ℝ) else 0 :=
        sum_congr rfl fun r _ =>
          if e : r = i then by simp [bump, e, ← ite_and, keep]
          else by simp [bump, e]
      _ = _ := by simp
  have hc : ∀ r s : Label, r < s → initial ⟪X r,X s⟫ + bump r s ≤ ‖X r-X s‖⁻¹ :=
    fun r s hrs =>
      if e : r = i ∧ s = j then by simpa [bump, e.1, e.2] using marked_price ha hij.ne ht
      else by simpa [bump, e] using normal_price ha hrs.ne
  (initial_lower ha).trans_le (calc
    _ = pairs (fun r s => initial ⟪X r,X s⟫ + bump r s) := by rw [pairs_add, hb]
    _ ≤ energy X := pairs_mono hc)

theorem initial_cap (ha : admissible X) (he : energy X ≤ 185.28753615) {i j : Label}
    (hne : i ≠ j) : ⟪X i,X j⟫ < 0.86 :=
  lt_of_not_ge (fun ht =>
    have h : 185.28753615 + 0.0038 < energy X :=
      (lt_or_gt_of_ne hne).elim (fun hij => marked_rejection ha hij ht)
        (fun hji => marked_rejection ha hji (ht.trans_eq (real_inner_comm _ _)))
    by linarith only [he, h])

#print axioms initial_cap
end T22.Force

