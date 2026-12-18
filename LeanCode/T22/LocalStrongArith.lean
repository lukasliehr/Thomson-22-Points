import T22.LocalStrongKernel
import T22.RankZone
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact interpretation of the packed angular comparison and its two
signed constants. All credits use the lexicographic order of pairs. -/
namespace T22.Strong
open Finset Real Rank
open scoped RealInnerProductSpace
noncomputable section

theorem tot_eq (f : ℕ → ℕ) (n : ℕ) : (tot f n : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (Nat.cast_add _ _).trans (congrArg (· + (f n : ℝ)) ih)

theorem dist_eq (x y : ℕ) : (dist x y : ℝ) = |(x:ℝ) - y| :=
  if h : x ≤ y then by
    rw [show dist x y = (x-y)+(y-x) from rfl, Nat.sub_eq_zero_of_le h, zero_add,
      Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  else by
    have k := le_of_not_ge h
    rw [show dist x y = (x-y)+(y-x) from rfl, Nat.sub_eq_zero_of_le k, add_zero,
      Nat.cast_sub k, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr k))]

namespace Leaf
variable (L : Leaf)

def factor (k : Fin 61) (i : Label) : ℝ := (unpackF L k i : ℝ) - 32768
def mulAngle (i : Label) : ℝ := (unpackL L i : ℝ) - 2147483648
def credit (i j : Label) : ℝ := (unpackC L i j : ℝ) - 2361183241434822606848

theorem trace_eq : (normSq L : ℝ) = ∑ k, ∑ i, L.factor k i ^ 2 := by
  simp only [normSq, tot_eq, show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl, Nat.cast_pow, ← sq, dist_eq, sq_abs, factor, Nat.cast_ofNat]

theorem abs_eq : (absL L : ℝ) = ∑ i, |L.mulAngle i| := by
  simp only [absL, tot_eq, dist_eq, mulAngle, Nat.cast_ofNat]

theorem lambda_eq : ∑ i, L.mulAngle i = rawL L - 22 * 2147483648 := by
  simp [mulAngle, sum_sub_distrib, rawL, tot_eq]

theorem credits_eq : pairs L.credit = rawC L - 484 * 2361183241434822606848 :=
  have he (i j : Label) :
      (if i < j then L.credit i j else 0) =
      (↑(if Nat.blt i j then unpackC L i j else 2361183241434822606848) : ℝ) -
        2361183241434822606848 :=
    if h : i < j then by simp [Nat.blt_eq, h,credit]
    else by simp [Nat.blt_eq, h]
  by simp only [pairs, he, sum_sub_distrib, rawC, tot_eq, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, Nat.cast_ofNat]; ring

private theorem pi_round (x : ℝ) :
    4 * (π * 2^26) * x ≤ 4 * 210828714 * x + 8 * |x| :=
  have h₁ : 210828714 ≤ π * 2^26 := by linarith only [Real.pi_gt_d20]
  have h₂ : π * 2^26 ≤ 210828715 := by linarith only [Real.pi_lt_d20]
  (le_total x 0).elim
    (fun hx => by linarith only [mul_le_mul_of_nonpos_right h₁ hx, abs_nonneg x])
    (fun hx => by linarith only [mul_le_mul_of_nonneg_right h₂ hx, le_abs_self x, abs_nonneg x])

theorem budget (h : valid L = true) :
    2^57 * (185.28753615:ℝ) + 2^27 * (∑ k, ∑ i, L.factor k i ^ 2)
      + 4 * (π * 2^26) * (∑ i, L.mulAngle i) < 2 * pairs L.credit :=
  have h₀ : 18528753615 * 144115188075855872 + 100000000 *
      (968 * 2361183241434822606848 * 1 + 134217728 * normSq L +
         (4*210828714 * rawL L + 8 * absL L))
      < 100000000 * (2 * rawC L + 4*210828714 * (22*2147483648)) :=
    Nat.blt_eq.mp h
  have ht := Nat.cast_lt (α := ℝ) |>.mpr h₀
  have hpi : 4 * (π * 2^26) * (∑ i, L.mulAngle i) ≤
      4 * 210828714 * (∑ i, L.mulAngle i) + 8 * absL L := by
    rw [abs_eq]
    simpa only [sum_add_distrib, ← mul_sum] using
      sum_le_sum (s := univ) fun i _ => pi_round (L.mulAngle i)
  by
    rw [← trace_eq, credits_eq]
    rw [lambda_eq] at hpi ⊢
    push_cast at ht
    linarith only [ht,hpi]

end Leaf
end
end T22.Strong
