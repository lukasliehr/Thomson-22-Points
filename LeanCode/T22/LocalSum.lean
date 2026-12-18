import T22.LocalPair
/-! Sum both oriented force terms and the quartic loss over unordered pairs. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset

private theorem charge_total {X : Config} (hs : Stationary X) (d : Config) :
    ∑ i, ∑ j, charge X d i j = -8 * (sizeSq d)^2 :=
  let f := fun i j => (‖X i - X j‖⁻¹)^3 * (⟪X j, d i⟫ - ⟪X i, X j⟫ * ⟪X i, d i⟫)
  let ht : ∀ i, ∑ j, f i j = 0 := fun i => by
    simpa only [f, sum_inner, real_inner_smul_left, inner_sub_left, inner_zero_left]
      using congrArg (fun v : V => ⟪v, d i⟫) (hs i)
  calc
    _ = ∑ i, ((∑ j, f i j) - ∑ j, 8 * ‖d i‖^2 * ‖d j‖^2) :=
      sum_congr rfl fun i _ => sum_sub_distrib (f i) (fun j => 8 * ‖d i‖^2 * ‖d j‖^2)
    _ = _ := by simp only [ht, sizeSq, zero_sub, sum_neg_distrib, ← mul_sum, ← sum_mul,
      neg_mul, sq (∑ i, ‖d i‖^2), mul_assoc]

private theorem charge_diag (X d : Config) : (∑ i, charge X d i i) ≤ 0 :=
  sum_nonpos fun i _ => by simpa [charge] using neg_nonpos.mpr (show 0 ≤ 8 * ‖d i‖^2 * ‖d i‖^2 by positivity)

private theorem charge_cut {X : Config} (hs : Stationary X) (d : Config) :
    -8 * (sizeSq d)^2 ≤
    ∑ i, ∑ j, if i < j then charge X d i j + charge X d j i else 0 := by
  linarith only [sum_diag_cross univ (charge X d), charge_total hs d, charge_diag X d]

private theorem all_pairs {X d : Config} (hx : admissible X)
    (hz : admissible (X+d)) (hr : sizeSq d ≤ (29/1000)^2) (hch : Chords X) :
    quadratic X d + cubic X d +
      (∑ i, ∑ j, if i < j then charge X d i j + charge X d j i else 0) ≤
    energy (X+d) - energy X :=
  let he : ∀ i j : Fin 22,
      (if i < j then qpair X d i j else 0) + (if i < j then cpair X d i j else 0) +
      (if i < j then charge X d i j + charge X d j i else 0) ≤
      (if i < j then ‖(X+d) i - (X+d) j‖⁻¹ else 0) -
      (if i < j then ‖X i - X j‖⁻¹ else 0) :=
    fun i j => if h : i < j then
      by simpa only [if_pos h] using charged_pair hx hz hr hch h
    else by simp only [if_neg h, add_zero, sub_zero, le_refl]
  by simpa only [energy, quadratic, cubic, sum_add_distrib, sum_sub_distrib] using
    (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j)

theorem cubic_growth {X d : Config} (hx : admissible X) (hz : admissible (X+d))
    (hr : sizeSq d ≤ (29/1000)^2) (hch : Chords X) (hs : Stationary X) :
    quadratic X d + cubic X d + -8 * (sizeSq d)^2 ≤ energy (X+d) - energy X :=
  (add_le_add le_rfl (charge_cut hs d)).trans (all_pairs hx hz hr hch)

end T22.Local
