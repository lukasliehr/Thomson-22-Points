import T22.DirectWide

/-! Exact agreement of the multiplication-based graph gather with all
the original graph6 incidence and common-neighbor tests. -/
noncomputable section
namespace T22.Rank.Direct.Wide
open Fast CAP CAP.PSD Labels CAP.Enum Finset

set_option exponentiation.threshold 1024

theorem mul_eq (i : ℕ) : multiplier i = packSum 480 22 (digit i) := by
  rw [multiplier, addUp_eq, Fin.sum_univ_eq_sum_range (fun j =>
    Nat.shiftLeft (digit i j) (Nat.mul 480 j))]
  simp only [packSum, show ∀ x k, Nat.shiftLeft x k = x * 2^k from Nat.shiftLeft_eq, Nat.mul_eq]

theorem gather {g : ℕ} (h : g < 2^234) (i : Label) :
    (g * multiplier i) &&& ((2:ℕ)^234 * ones 480 22) =
      2^234 * packSum 480 22 (bits g i) := by
  have ht (j : ℕ) (_ : j < 22) : g * digit i j < 2^480 :=
    lt_of_le_of_lt (Nat.mul_le_mul h.le (digit_le _ _)) (by decide)
  rw [mul_eq, ones_eq _ _ (by decide), ← packSum_mul, ← packSum_mul,
    packSum_and _ _ _ _ ht (fun _ _ => by decide), ← packSum_mul]
  exact packSum_congr _ _ fun j hj => by rw [mul_one,digit_eq g i hj]

theorem neigh_eq {g : ℕ} (h : g < 2^234) (i : Label) :
    neigh g i = nbr g i := by
  have hg := congrArg (fun x => x / 2^234) (gather h i)
  rw [Nat.and_div_two_pow,Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide)] at hg
  change (((g * multiplier i) >>> 234) &&& ones 480 22) % (2^472-1) = _
  rw [Nat.shiftRight_eq_div_pow,hg,nbr,encode_eq]
  exact Eq.trans (reduce 22 (bits g i)) (Nat.mod_eq_of_lt
    (lt_trans (packSum_lt 8 22 (bits g i) (fun j _ => (small g i j).trans (by decide)))
      (by decide)))

theorem classify_eq {g : ℕ} (h : g < 2^234) (i j : Label) (hij : i < j) :
    classify g i j = pairType g i j := by
  have e : edge g i j = Labels.upper g i j := by
    rw [edge,if_pos (Nat.blt_eq.mpr hij)]
  unfold classify pairType
  rw [neigh_eq h,neigh_eq h,e,upper_eq]
  simp only [deg_eq,common_eq', Nat.shiftRight_eq]
  rfl

end T22.Rank.Direct.Wide
