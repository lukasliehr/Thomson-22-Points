import T22.MomentScreenIndex
import T22.MomentScreenData
import T22.SplitCritical

/-! Relate the verified bitset to the actual decorated order-18 bank,
including the 41 specialized roots and three already dormant roots. -/
noncomputable section
namespace T22.Split.Filter18
open Finset CAP Layers T22.Rank.Labels
set_option maxHeartbeats 1200000

def Verified := ∀ k < 3122, verify k = true

theorem index_live {j : ℕ} (h : j < 399540) : j%128 < live (j/128) :=
  by unfold live; omega

theorem at_index (h : Verified) {j : ℕ} (hj : j < 399540) :
    allowed j ↔ primary (edge (flat18.row j)) := by
  have v := h (j/128) (by omega)
  simp only [verify,check,Bool.and_eq_true,Nat.beq_eq] at v
  rw [allowed,←v.1.1,filter,primary_eq,thin_iff _ _ (index_live hj),graph_eq]

theorem extra_hit (j : ℕ) (l : List ℕ) :
    (extraBits (j/128) l).testBit (j%128) = true ↔ j ∈ l := by
  induction l with
  | nil => simp [extraBits]
  | cons i l ih =>
    by_cases e : i/128 = j/128
    · simp only [extraBits,e,if_true,Nat.one_shiftLeft,Nat.testBit_or,
        Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
      exact or_congr (by omega) Iff.rfl
    · simp [extraBits,e,ih,show j ≠ i by omega]

theorem second_index (h : Verified) {j : ℕ} (hj : j < 399540) :
    j ∈ extras ↔ secondary (edge (flat18.row j)) := by
  have v := h (j/128) (by omega)
  simp only [verify,check,Bool.and_eq_true,Nat.beq_eq] at v
  rw [←extra_hit,←v.1.2,rescue,secondary_eq,thin_iff _ _ (index_live hj),graph_eq]

theorem routed {j : ℕ} (hj : j ∈ extras) : Joint.Critical j ∨ Three.Dormant j := by
  have ok : extras.all (fun i => (((List.range 41).map jointAddr) ++
      [sixAt 2952,sixAt 3526,sixAt 3670]).contains i) = true := by decide +kernel
  have t := List.contains_iff_mem.mp (List.all_eq_true.mp ok j hj)
  rcases List.mem_append.mp t with h|h
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    exact Or.inl ⟨k,List.mem_range.mp hk,e⟩
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun e => ⟨2952,by decide,e.symm⟩)
      (fun g => g.elim (fun e => ⟨3526,by decide,e.symm⟩) (fun e => ⟨3670,by decide,e.symm⟩))

theorem none_high {G : AdjTable} :
    num G 8 = 0 ↔ ∀ i, (hood G i).card ≤ 7 := by
  simp only [num,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies]
  exact forall_congr' fun _ => by omega

theorem sound (h : Verified) {j : ℕ} (hj : j < 399540)
    (b : Restrict.Bounds 3 0 18 (edge (flat18.row j)))
    (g : JointLimit 3 18 (edge (flat18.row j))) :
    allowed j ∨ Joint.Critical j ∨ Three.Dormant j := by
  have hi := none_high.mpr (Refined.lowerSeven b)
  by_cases low : fours (edge (flat18.row j)) < 6
  · exact Or.inl ((at_index h hj).mpr ⟨hi,low⟩)
  · have ub := g (by omega)
    exact Or.inr (routed ((second_index h hj).mpr ⟨hi,by omega,by omega⟩))

theorem modulo_sum (w m : ℕ) (f : ℕ → ℕ) :
    packSum w m f ≡ ∑ j ∈ range m, f j [MOD 2^w-1] := by
  have h : (2:ℕ)^w ≡ 1 [MOD 2^w-1] := by
    have e : (2:ℕ)^w - 1 + 1 = 2^w := Nat.sub_add_cancel Nat.one_le_two_pow
    calc 2^w % (2^w-1) = (2^w-1+1) % (2^w-1) := by rw [e]
         _ = 1 % (2^w-1) := Nat.add_mod_left _ _
  unfold packSum
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,pow_mul]
    exact ih.add (by simpa using (h.pow m).mul_left (f m))

theorem counted (h : Verified) {k : ℕ} (hk : k < 3122) :
    rowCount k = ∑ j ∈ range (live k), if allowed (128*k+j) then 1 else 0 := by
  have v := h k hk
  simp only [verify,check,Bool.and_eq_true,Nat.beq_eq] at v
  rw [←v.2,filter,primary_eq,crop_eq,count]
  let f := indicator (fun j => primary (graphAt (raw k) j))
  have lo : ∑ j ∈ range (live k), f j < 2^153-1 :=
    calc
      _ ≤ ∑ _j ∈ range (live k), (1:ℕ) := sum_le_sum (fun _ _ => by unfold f indicator; split <;> decide)
      _ = live k := by simp
      _ < 2^153-1 := (min_le_left _ _).trans_lt (by decide)
  refine Eq.trans (modulo_sum 153 (live k) f) ?_
  rw [Nat.mod_eq_of_lt lo]
  apply sum_congr rfl
  intro j hj
  have hh := mem_range.mp hj
  unfold live at hh
  have e := at_index h (show 128*k+j < 399540 by omega)
  rw [← graph_eq,show (128*k+j)/128 = k by omega,show (128*k+j)%128 = j by omega] at e
  exact if_congr e.symm rfl rfl

theorem partial_sum (h : Verified) (k : ℕ) (hk : k ≤ 3122) :
    listSum rowCount k = ∑ j ∈ range (min 399540 (128*k)), if allowed j then 1 else 0 := by
  induction k with
  | zero => simp [listSum]
  | succ k ih =>
    rw [sum_eq,sum_range_succ,←sum_eq,ih (by omega),counted h (by omega)]
    have h₁ : min 399540 (128*k) = 128*k := by omega
    have h₂ : min 399540 (128*(k+1)) = 128*k + live k := by unfold live; omega
    rw [h₁,h₂,sum_range_add]

theorem card_ok (h : Verified) (hc : listSum rowCount 3122 = 48417) :
    ((range 399540).filter allowed).card = 48417 := by
  rw [partial_sum h _ le_rfl,show min 399540 (128*3122) = 399540 by decide,
    sum_boole,Nat.cast_id] at hc
  exact hc

end T22.Split.Filter18
