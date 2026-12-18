import T22.LocalStrongFaces

/-! C14. The triples all have the same cube of products. A split of
a nonedge never changes a face comparison. -/
namespace T22.Strong
open Real Finset Rank Rank.Labels
open scoped RealInnerProductSpace
noncomputable section

theorem cyclic_face (q : ℕ) (i j k : Label) : face q i j k = face q j k i := by
  simp only [face,edge_swap q j i,edge_swap q k i,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]

namespace Leaf
variable (L : Leaf) (q : ℕ) (Y : Config)

def price (i j : Label) (t : ℝ) :=
  2^56 * (√(2-2*t))⁻¹ - 2^27 * L.zonal i j t - L.credit i j

def cell (i j k : Label) (x y z : ℝ) :=
  L.price (min i j) (max i j) x +
    sign q i j k * (2^27 * L.share i j x) + 2^27 * L.mulAngle k * angle x y z

def CubeCheck : Prop :=
  ∀ i j k, face q i j k = true →
    ∀ x ∈ Set.Icc (0.475:ℝ) 0.795, ∀ y ∈ Set.Icc (0.475:ℝ) 0.795,
    ∀ z ∈ Set.Icc (0.475:ℝ) 0.795,
      0 ≤ L.cell q i j k x y z + L.cell q j k i z x y + L.cell q k i j y z x

theorem price_eq (hy : admissible Y) (i j : Label) :
    L.price i j ⟪Y i,Y j⟫ = L.residual Y i j :=
  have hc : 2-2*⟪Y i,Y j⟫ = ‖Y i-Y j‖^2 := by
    rw [norm_sub_sq_real,hy.2,hy.2]
    ring
  by rw [price,hc,Real.sqrt_sq (norm_nonneg _)]; rfl

theorem cell_eq (hy : admissible Y) (i j k : Label) (hf : face q i j k = true) :
    L.term Y q i j k =
    L.cell q i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  have hprod : ⟪Y (min i j), Y (max i j)⟫ = ⟪Y i,Y j⟫ :=
    (le_total i j).elim
      (fun h => by rw [min_eq_left h,max_eq_right h])
      (fun h => by rw [min_eq_right h,max_eq_left h,real_inner_comm])
  have hv := L.price_eq Y hy (min i j) (max i j)
  by
    rw [hprod] at hv
    simp only [term,edgeTerm,transfer,turn,hf,ite_true,cell,hv,corner]

theorem total_nonneg (hy : admissible Y) (hc : L.CubeCheck q)
    (he : ∀ i j, edge q i j = true → ⟪Y i,Y j⟫ ∈ Set.Icc (0.475:ℝ) 0.795) :
    0 ≤ total (L.term Y q) :=
  cyclic_sum _ fun i j k =>
    if hf : face q i j k = true then
      have hs := (cyclic_face q i j k).symm.trans hf
      have ht := (cyclic_face q j k i).symm.trans hs
      have h₁ := Bool.and_eq_true_iff.mp hf
      have h₂ := Bool.and_eq_true_iff.mp h₁.1
      have hc' := hc i j k hf _ (he _ _ h₂.1) _ (he _ _ h₂.2) _ (he _ _ h₁.2)
      by
        rw [L.cell_eq q Y hy i j k hf,L.cell_eq q Y hy j k i hs,L.cell_eq q Y hy k i j ht]
        simpa only [real_inner_comm (Y i) (Y j), real_inner_comm (Y i) (Y k),
          real_inner_comm (Y j) (Y k)] using hc'
    else
      have hs := (cyclic_face q i j k).symm.trans (Bool.eq_false_iff.mpr hf)
      have ht := (cyclic_face q j k i).symm.trans hs
      by simp [term,edgeTerm,transfer,turn,hs,ht,hf]

theorem bound (hy : admissible Y) (hv : ValidCounts q)
    (he : ∀ i j, edge q i j = true → ⟪Y i,Y j⟫ ∈ Set.Icc (0.475:ℝ) 0.795)
    (ha : Angles q Y) (h : valid L = true) (hc : L.CubeCheck q)
    (hn : ∀ i j, i < j → edge q i j = false → 0 ≤ L.price i j ⟪Y i,Y j⟫) :
    185.28753615 < energy Y :=
  have hf := L.total_nonneg q Y hy hc he
  have ht : total (L.term Y q) = total (L.edgeTerm Y q) + total (L.transfer Y q) +
      total (L.turn Y q) := by simp only [total,term,sum_add_distrib]
  have hle : pairs (fun i j => if edge q i j then L.residual Y i j else 0) ≤
      pairs (L.residual Y) :=
    pairs_mono fun i j hij => if hg : edge q i j then by simp only [if_pos hg,le_refl]
      else by simpa only [if_neg hg, L.price_eq Y hy] using hn i j hij (Bool.eq_false_iff.mpr hg)
  L.exclusion Y hy h (by
    linarith only [hf,ht,L.edge_sum Y q hv,L.transfer_cancel Y q,L.turn_sum Y q ha,hle])

end Leaf
end
end T22.Strong
