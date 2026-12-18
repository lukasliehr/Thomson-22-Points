import T22.SplitStarScreen
import T22.SplitStrict
import T22.RankCensusLimit

/-! Two named fours and two named sevens at order 21 force both
old fours to be the nonadjacent marked neighbors of one pivot.
One intersection test suffices to disprove that condition. -/
noncomputable section
namespace T22.Split.PairSkip
open Layers Rank.Labels Finset CAP CAP.Enum

def gate (q : ℕ) (x y c d : Vertex) :=
  let m := parent q
  (x != y) && (c != d) &&
    Nat.beq (population (m x)) 4 && Nat.beq (population (m y)) 4 &&
    Nat.beq (population (m c)) 7 && Nat.beq (population (m d)) 7 &&
    (testEdge m x y || Nat.beq (Nat.land (m x) (m y)) 0)

def inspect (q w : ℕ) :=
  gate q (vertex (val w 0)) (vertex (val w 1)) (vertex (val w 2)) (vertex (val w 3)) &&
    allBelow (fun k => Nat.blt 0 (slot 22 (matrix q) k)) 21

variable {q w : ℕ} {x y c d i : Vertex}

theorem at_least_two (G : AdjTable) {u v : Vertex} {n : ℕ} (ne : u≠v)
    (hu : (hood G u).card=n) (hv : (hood G v).card=n) :
    2 ≤ (univ.filter fun j => (hood G j).card=n).card := by
  have s : ({u,v} : Finset Vertex) ⊆ univ.filter fun j => (hood G j).card=n :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,hu⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hv⟩))
  simpa only [card_insert_of_notMem (show u ∉ ({v} : Finset Vertex) from by simp [ne]),card_singleton]
    using card_le_card s

theorem no_pair (hq : layout q = true) (h : gate q x y c d = true) :
    ¬ Strict.Permit (edge q) 21 i := by
  simp only [gate,Bool.and_eq_true,bne_iff_ne,Nat.beq_eq,pop_degree,parent_eq hq] at h
  obtain ⟨⟨⟨⟨⟨⟨ne,cd⟩,dx⟩,dy⟩,dc⟩,dd⟩,off⟩ := h
  have fs : 2 ≤ fours (edge q) := at_least_two _ ne dx dy
  have sv : 2 ≤ sevens (edge q) := at_least_two _ cd dc dd
  rintro ⟨a,b,ia,ib,ab,nab,test⟩
  have leA := four_flag_le (edge q) a
  have leB := four_flag_le (edge q) b
  have eq : fours (edge q)=2 ∧ isFour (edge q) a=1 ∧ isFour (edge q) b=1 := by
    unfold Strict.Enough at test
    omega
  have e : (univ.filter fun k => (hood (edge q) k).card=4) = {x,y} :=
    pair_of_card eq.1 (mem_filter.mpr ⟨mem_univ _,dx⟩)
      (mem_filter.mpr ⟨mem_univ _,dy⟩) ne
  have hit (j : Vertex) (hj : isFour (edge q) j=1) : j=x ∨ j=y := by
    have dj : (hood (edge q) j).card =4 := by unfold isFour at hj;split_ifs at hj <;> omega
    have u : j ∈ univ.filter (fun k => (hood (edge q) k).card=4) := mem_filter.mpr ⟨mem_univ _,dj⟩
    simpa only [e,mem_insert,mem_singleton] using u
  have bad : edge q i x = true ∧ edge q i y = true ∧ edge q x y = false := by
    rcases hit a eq.2.1 with rfl | rfl <;> rcases hit b eq.2.2 with rfl | rfl
    · exact (ab rfl).elim
    · exact ⟨ia,ib,nab⟩
    · exact ⟨ib,ia,(edge_sym _ _ _).trans nab⟩
    · exact (ab rfl).elim
  rcases Bool.or_eq_true_iff.mp off with adj | zero
  · have test : edge q x y = true := (Stars.parent_adj hq _ _).symm.trans
      ((bit_iff _ _).symm.trans adj)
    exact Bool.false_ne_true (bad.2.2.symm.trans test)
  · have bits : (Nat.land (parent q x) (parent q y)).testBit i.val = true := by
      rw [Nat.land_eq,Nat.testBit_and,Stars.parent_adj hq,Stars.parent_adj hq,
        edge_sym q x i,edge_sym q y i,bad.1,bad.2.1]
      rfl
    rw [Nat.beq_eq.mp zero] at bits
    simp at bits

theorem active (hq : layout q = true) (h : Nat.blt 0 (parent q i) = true) :
    ∃ j, edge q i j = true := by
  by_contra! none
  have eq : parent q i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 22
    · exact (Stars.parent_adj hq i ⟨k,hk⟩).trans (Bool.eq_false_iff.mpr (none _))
    · exact Nat.testBit_lt_two_pow ((slot_lt 22 _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)))
  exact (Nat.blt_eq.mp h).ne' eq

theorem sound {b : Flat} (hq : layout q = true) (h : inspect q w = true) :
    Strict.Opens 21 q (LowRank.Target 3 22 b) :=
  let ⟨p,all⟩ := Bool.and_eq_true_iff.mp h
  ⟨fun i hi => active hq ((allBelow_iff _ _).mp all _ hi),
    fun _ _ _ _ e => False.elim (no_pair hq p e)⟩

end T22.Split.PairSkip
#print axioms T22.Split.PairSkip.sound
