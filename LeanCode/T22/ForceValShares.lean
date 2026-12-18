import T22.ForceValTrace
import T22.ForceValSort


/-! The oriented pair shares sum correctly for each fixed pair. The
exceptions at the pole use the padded class sizes 3 and 18, 8 and 13, or 7 and 19. -/
noncomputable section
namespace T22.ForceVal.Data
open Finset T22.Rank.TripleSum T22.ForceLocal

def useCount (d : ℕ) (j : I) : ℕ :=
  ForceCross.tally fun k => if 0 ≠ k ∧ j ≠ k then
    if kind d k = 0 then 1 else 0 else 0

def balanced (d : ℕ) := ∀ j : I, j ≠ 0 → useCount d j + (if kind d j = 0 then 1 else 0) = d

theorem low_balance : balanced 3 := by unfold balanced; decide +kernel
theorem high_balance : balanced 8 := by unfold balanced; decide +kernel
theorem seven_balance : balanced 7 := by unfold balanced; decide +kernel

variable (D : Data) (Y : Config)
theorem picked {j : I} (hb : balanced D.d) (hj : j ≠ 0) :
    (∑ k : I, if (0:I) ≠ k ∧ j ≠ k then (if D.classes k = 0 then (1:ℝ) else 0) else 0) +
      (if D.classes j = 0 then 1 else 0) = D.d := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (hb j hj)
  simpa only [useCount, ForceCross.tally_eq, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ite, Nat.cast_sum, classes] using! he

theorem twenty {i j : I} (hne : i ≠ j) (z : ℝ) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then z else 0) = 20*z := by
  have h := Rank.incidence 0 hne (fun _ => z)
  exact h.trans (by ring)

theorem balanced_coeff (hb : balanced D.d) {j : I} (hj : j ≠ 0) :
    (∑ k : I, if 0 ≠ k ∧ j ≠ k then D.coeff (D.classes j) (D.classes k) else 0) = 0 := by
  have h := D.picked hb hj
  simp only [coeff]
  have he (k : I) : (if 0 ≠ k ∧ j ≠ k then (if D.classes k = 0 then (20:ℝ) else 0) -
      (D.d - (if D.classes j = 0 then (1:ℝ) else 0)) else 0) =
      20 * (if 0 ≠ k ∧ j ≠ k then if D.classes k = 0 then (1:ℝ) else 0 else 0) -
      (if 0 ≠ k ∧ j ≠ k then D.d - (if D.classes j = 0 then (1:ℝ) else 0) else 0) :=
    by split_ifs <;> simp
  simp only [he, sum_sub_distrib, ← mul_sum, twenty hj.symm]
  linarith only [h]

theorem split_sum (p : I → Prop) [DecidablePred p] (a : ℝ) (f : I → ℝ) :
    (∑ k, if p k then a - f k else 0) = (∑ k, if p k then a else 0) - (∑ k, if p k then f k else 0) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by split <;> simp

theorem from_pole (hb : balanced D.d) {j : I} (hj : j ≠ 0) :
    shareSum (D.distributed Y) 0 j = D.base Y 0 j - D.zpair Y 0 j := by
  have hp := D.balanced_coeff hb hj
  have h0 : D.classes 0 = 2 := kind_zero D.d
  simp only [shareSum, distributed, share, h0, if_true, base, zpair]
  have ht (p : Prop) [Decidable p] (x : ℝ) :
      (if p then x/20 else 0) = (if p then x else 0) / 20 := by split <;> simp
  have hm (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x*y else 0) = (if p then x else 0)*y := by split <;> simp
  simp only [ht, ← sum_div, split_sum, hm, ← sum_mul, twenty hj.symm, hp]
  ring

theorem among (a b : ℝ) {i j : I} (h : i ≠ j) (h₁ : i ≠ 0) (h₂ : j ≠ 0) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) = a + 19*b := by
  have he (k : I) : (if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) =
      (if i ≠ k ∧ j ≠ k then b else 0) + if k=0 then a-b else 0 := by
    by_cases e : k = 0 <;> simp [e,h₁,h₂]
  simp only [he, sum_add_distrib, twenty h, sum_ite_eq', mem_univ, if_true]
  ring

theorem others {i j : I} (h : i < j) (hi : i ≠ 0) :
    shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j := by
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hk (k : I) : D.classes k = 2 ↔ k = 0 :=
    if h : k = 0 then by simp [h,classes,kind_zero] else iff_of_false (kind_ne D.d h) h
  simp only [shareSum, distributed, share, hk, if_neg hi, among _ _ h.ne hi hj, base, zpair]
  ring

def income : ℕ :=
  ForceCross.tally fun i => ForceCross.tally fun j => ForceCross.tally fun k =>
    if i < j ∧ j < k then D.c (cas (D.classes i) (D.classes j) (D.classes k)) else 0

theorem income_eq : triples D.bound = (D.income:ℝ)/(2^48*10^10) := by
  simp only [triples, income, ForceCross.tally_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    sum_div, ite_div, zero_div, bound, constant]

end T22.ForceVal.Data
