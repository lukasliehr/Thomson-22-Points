import T22.MomentScreenRouted
import T22.MomentScreen

/-! The candidate banks partition the surviving addresses. Coverage is
checked against each original bank's native addressing function.
Equality of the two finite cardinalities gives the converse and
uniqueness without any pairwise disjointness checks. -/
noncomputable section
namespace T22.Split.Filter18
open Layers Finset

def ChargedIndex (j : ℕ) := ∃ k < 24791, chargedAddr k = j
def ProcessedIndex (j : ℕ) := ∃ k < 15525, fourPick k = j
def SmallIndex (j : ℕ) := ∃ k < 1350, lowGroupPick k = j
def CrownIndex (j : ℕ) := ∃ k < 5516, crownPick k = j

theorem stamp_hit {j q : ℕ} (h : (stamp (j/128) q).testBit (j%128) = true) : q = j := by
  unfold stamp at h
  split at h
  · simp only [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  · simp at h

theorem emit_hit {j z n : ℕ} (h : (emit (j/128) z n).testBit (j%128) = true) :
    ∃ i < 48417, select i = j := by
  induction n with
  | zero => simp [emit] at h
  | succ n ih =>
    change ((emit (j/128) z n) ||| stamp (j/128)
      (select (CAP.slot 16 z n % 48417))).testBit (j%128) = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih fun hm => ⟨_,Nat.mod_lt _ (by decide : 0 < 48417),stamp_hit hm⟩

theorem covered {j : ℕ} (hj : j < 399540) (ha : allowed j) :
    ∃ i < 48417, select i = j := by
  have h := Nat.beq_eq.mp (routed_all (k:=j/128) (by omega))
  rw [allowed,←h] at ha
  exact emit_hit ha

theorem exact_image :
    (range 48417).image select = (range 399540).filter allowed := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    have hm := mem_filter.mp hj
    have ⟨i,hi,he⟩ := covered (mem_range.mp hm.1) hm.2
    exact mem_image.mpr ⟨i,mem_range.mpr hi,he⟩
  · rw [countAllowed]
    exact card_image_le.trans_eq (card_range _)

theorem disjoint : Set.InjOn select (↑(range 48417) : Set ℕ) :=
  card_image_iff.mp (by rw [exact_image,countAllowed,card_range])

theorem partition {j : ℕ} (hj : j < 399540) (ha : allowed j) :
    ChargedIndex j ∨ ProcessedIndex j ∨ SmallIndex j ∨ CrownIndex j ∨
    LowRank.ZeroRoot j ∨ Single j ∨ Double j ∨ Previous j := by
  obtain ⟨i,hi,he⟩ := covered hj ha
  unfold select at he
  split_ifs at he
  · exact .inl ⟨_,by omega,he⟩
  · exact .inr (.inl ⟨_,by omega,he⟩)
  · exact .inr (.inr (.inl ⟨_,by omega,he⟩))
  · exact .inr (.inr (.inr (.inl ⟨_,by omega,he⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,by omega,he⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,by omega,he⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,by omega,he⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,by omega,he⟩))))))

end T22.Split.Filter18
#print axioms T22.Split.Filter18.partition
#print axioms T22.Split.Filter18.disjoint
