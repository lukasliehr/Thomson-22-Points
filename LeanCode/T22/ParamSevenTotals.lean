import T22.FaceSevenRaw
import T22.ParamPoleCode
import Mathlib.Analysis.Real.Pi.Bounds

/-! A spoke occurs in seven pairs and exactly two sectors. This cancels
the radial transfer. The corrected polar sum pays the remaining charge. -/
noncomputable section
namespace T22.Seven
open Finset Rank.TripleSum
open Pole (bonus shift rate)
set_option maxHeartbeats 1400000

variable {Y : Config} (m : Mesh Y)

def fee (p : I × I) :=
  bonus (m.e p.1 p.2) (u Y p.1) (u Y p.2)
    (sector (u Y p.1) (u Y p.2) (gram Y p.1 p.2))

def added (i j k : I) : ℝ := if i = 0 ∧ (j,k) ∈ links then fee m (j,k) else 0

theorem total_eq :
    triples (added m) = ∑ p ∈ links, fee m p := by
  have e (i j k : I) :
      (if i < j ∧ j < k then added m i j k else 0) =
      (if i = 0 then if j < k ∧ j ≠ 0 ∧ k.val ≤ 8 then fee m (j,k) else 0 else 0) := by
    by_cases h : i = 0
    · subst i
      by_cases ha : j < k ∧ j ≠ 0 ∧ k.val ≤ 8
      · have hl : (0:I) < j := lt_of_le_of_ne (Fin.zero_le _) ha.2.1.symm
        simp only [added,links,mem_filter,mem_univ,ha,hl,ha.1,true_and,if_true]
      · simp only [added,links,mem_filter,mem_univ,ha,true_and,if_true,if_false,ite_self]
    · simp [added,h]
  simp only [triples,e,links,sum_filter,Fintype.sum_prod_type]
  simp only [← ite_sum_zero,sum_ite_eq',mem_univ,if_true]

theorem fee_eq (p : I × I) :
    fee m p =
      (2/7)*(shift (u Y p.1)+shift (u Y p.2)) -
      (if m.e p.1 p.2 then 1 else 0 : ℝ)*(shift (u Y p.1)+shift (u Y p.2)) +
      rate*((if m.e p.1 p.2 then sector (u Y p.1) (u Y p.2) (gram Y p.1 p.2) else 0) -
        0.785399 * (if m.e p.1 p.2 then 1 else 0 : ℝ)) := by
  unfold fee bonus
  split <;> ring

theorem nonpositive : triples (added m) ≤ 0 := by
  let f := fun i => shift (u Y i)
  have he := m.incidence f
  have hu := links_sum f
  have hp : (∑ p ∈ links, if m.e p.1 p.2 then
      sector (u Y p.1) (u Y p.2) (gram Y p.1 p.2) else 0) ≤ 0.785399 * 8 :=
    m.total.trans (by linarith only [Real.pi_lt_d20])
  have hr : 0 ≤ rate := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  rw [total_eq]
  simp only [fee_eq,sum_add_distrib,sum_sub_distrib,←mul_sum,m.selected]
  unfold f at he hu
  rw [sum_add_distrib] at hu
  linarith only [he,hu,mul_le_mul_of_nonneg_left hp hr]

end T22.Seven
#print axioms T22.Seven.nonpositive
