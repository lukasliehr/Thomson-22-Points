import T22.RefDomain
import T22.LocalLabelledBox

/-! The common-neighbor argument as a pair of nonnegative squares.
At two common neighbors the scalar multiplier is 0.95 / 1.795. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Reference
open Face

variable {Y : Config}

set_option maxHeartbeats 3000000 in
theorem edge_swap : ∀ i j, edge i j = edge j i := by decide +kernel

theorem edge_low (hd : Domain Y) {i j : Label} (he : edge i j = true) :
    0.475 ≤ ⟪Y i,Y j⟫ :=
  (lt_or_gt_of_ne (of_decide_eq_true he : i ≠ j ∧ 47500000 < approx i j).1).elim
    (fun h => ((hd i j h).1 he).1)
    (fun h => ((hd j i h).1 ((edge_swap j i).trans he)).1.trans_eq (real_inner_comm _ _))

theorem upper (hd : Domain Y) {i j : Label} (hne : i ≠ j) :
    ⟪Y i,Y j⟫ ≤ 0.795 :=
  have h (a b : Label) (hab : a < b) : ⟪Y a,Y b⟫ ≤ 0.795 :=
    (Bool.eq_false_or_eq_true (edge a b)).elim
      (fun he => ((hd a b hab).1 he).2)
      (fun he => ((hd a b hab).2.1 he).trans (by norm_num))
  (lt_or_gt_of_ne hne).elim (h i j) (fun e => (real_inner_comm _ _).trans_le (h j i e))

theorem square_bound (ha : admissible Y) (i j : Label) (z : V) (r : ℝ) :
    0 ≤ 1^2 + 2 * ⟪Y i,Y j⟫ + 1^2 - 2 * (r * (⟪Y i,z⟫ + ⟪Y j,z⟫)) +
      r^2 * ‖z‖^2 := by
  simpa only [norm_sub_sq_real,norm_add_sq_real,ha.2,real_inner_smul_right,inner_add_left,
    norm_smul,mul_add,mul_pow,Real.norm_eq_abs,sq_abs] using sq_nonneg ‖Y i + Y j - r • z‖

theorem shared_one (ha : admissible Y) (hd : Domain Y) {i j k : Label}
    (ik : edge i k = true) (jk : edge j k = true) :
    -439/800 ≤ ⟪Y i,Y j⟫ :=
  have h := square_bound ha i j (Y k) 0.95
  have e : ‖Y k‖^2 = 1^2 := congrArg (· ^ 2) (ha.2 k)
  by linarith only [h,e,edge_low hd ik,edge_low hd jk]

theorem shared_two (ha : admissible Y) (hd : Domain Y) {i j k l : Label}
    (hne : k ≠ l) (ik : edge i k = true) (jk : edge j k = true)
    (il : edge i l = true) (jl : edge j l = true) :
    -49721449/100000000 ≤ ⟪Y i,Y j⟫ :=
  have h := square_bound ha i j (Y k + Y l) (190/359)
  have e : ‖Y k + Y l‖^2 = 1^2 + 2 * ⟪Y k,Y l⟫ + 1^2 :=
    by simp only [norm_add_sq_real,ha.2]
  by linarith only [h,e,upper hd hne,inner_add_right (𝕜 := ℝ) (Y i) (Y k) (Y l),
    inner_add_right (𝕜 := ℝ) (Y j) (Y k) (Y l),edge_low hd ik,edge_low hd jk,edge_low hd il,edge_low hd jl]

end T22.Reference
