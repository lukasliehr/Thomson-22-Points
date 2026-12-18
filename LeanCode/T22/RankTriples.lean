import T22.RankShift
import CAP.Schema.ThreePoint.Triples

/-! The ordered-label accounting identity of Section 4.3. -/
noncomputable section
namespace T22.Rank.TripleSum
open Finset CAP.ThreePoint

abbrev I := Fin 22
abbrev Triple := I → I → I → ℝ


def triples (f : Triple) : ℝ := ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0

def shareSum (s : Triple) (i j : I) : ℝ :=
  ∑ k, if i ≠ k ∧ j ≠ k then s i j k else 0

def shares (s : Triple) (i j k : I) := s i j k + s i k j + s j k i

theorem share_point (s : Triple) (i j k : I) :
    (if i < j then if i ≠ k ∧ j ≠ k then s i j k else 0 else 0) =
    (if i < j ∧ j < k then s i j k else 0) +
    (if i < k ∧ k < j then s i j k else 0) +
    (if k < i ∧ i < j then s i j k else 0) := by
  simp only [ne_eq, ← Fin.val_inj, Fin.lt_def]
  split_ifs <;> first | omega | simp

theorem triples_mono {f g : Triple} (h : ∀ i j k, i < j → j < k → f i j k ≤ g i j k) :
    triples f ≤ triples g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    split_ifs with e
    · exact h i j k e.1 e.2
    · exact le_rfl

theorem triples_add (f g : Triple) :
    triples (fun i j k => f i j k + g i j k) = triples f + triples g := by
  simp only [triples, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem share_identity (s : Triple) : pairs (shareSum s) = triples (shares s) := by
  have h (i j : I) : (if i < j then shareSum s i j else 0) =
      ∑ k, (if i < j then if i ≠ k ∧ j ≠ k then s i j k else 0 else 0) := by
    by_cases e : i < j <;> simp [e, shareSum]
  simp only [pairs, h, share_point, sum_add_distrib]
  unfold shares
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (sum3_swap23 (fun i j k => if i < j ∧ j < k then s i k j else 0)))
      (sum3_perm312 (fun i j k => if i < j ∧ j < k then s j k i else 0))).trans
    (by
      rw [triples_add, triples_add]
      rfl)


theorem pairs_constant (c : ℝ) : pairs (fun _ _ => c) = 231 * c :=
  have he := split_sum (fun _ _ => c) (fun _ _ => rfl)
  by
    simp only [sum_const, card_univ, show Fintype.card Label = 22 by decide, nsmul_eq_mul] at he
    push_cast at he
    linarith only [he]

theorem triples_constant (c : ℝ) : triples (fun _ _ _ => c) = 1540 * c :=
  let s : Triple := fun _ _ _ => c/3
  have hs : shares s = fun _ _ _ => c := funext fun _ => funext fun _ => funext fun _ =>
    by simp only [shares, s] <;> ring
  have hp : pairs (shareSum s) = pairs (fun _ _ => 20*(c/3)) :=
    pairs_congr fun i j hij =>
      have he := incidence 0 hij.ne (fun _ => c/3)
      by simpa only [shareSum, s] using!
         he.trans (show _ = 20*(c/3) by ring)
  by
    rw [← hs, ← share_identity, hp, pairs_constant]
    ring

end T22.Rank.TripleSum
