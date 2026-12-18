import T22.RankCensusShape
import T22.SplitPairSkip

/-! Verify a proposed mask of all degree-four vertices. The
population of its intersection with a row bounds the number of
four-markers of every split at that row. -/
noncomputable section
namespace T22.Split.LowRank.Shift
open CAP CAP.Enum Rank.Labels Layers Finset
open Stars (marked marked_mem pop_marked parent_adj)

def listed (q m : ℕ) :=
  allV fun j => Nat.beq (bit m j.val) (frontFour (parent q) j)

def sealed (n q m count high : ℕ) (i : Vertex) :=
  frcN (population (Nat.land (parent q i) m)) fun h =>
    Nat.blt (Nat.add 24 h) (Nat.add count (Nat.add (Nat.succ n) (min 2 high))) &&
      (Nat.blt h count || !Nat.beq (population (parent q i)) 6)

variable {q m n : ℕ} {i : Vertex}

theorem member (hq : layout q = true) (h : listed q m = true) (j : Vertex) :
    j ∈ marked m ↔ (hood (edge q) j).card = 4 := by
  have e := Nat.beq_eq.mp (allV_sound h j)
  rw [bit_of_test,frontFour_eq,parent_eq hq,isFour] at e
  rw [marked_mem]
  split at e <;> cases g : m.testBit j.val <;> simp_all

theorem count_eq (hq : layout q = true) (h : listed q m = true) :
    population m = fourCount (parent q) := by
  rw [pop_marked,fourCount_sound,parent_eq hq,fours]
  apply congrArg card
  ext j
  simp [member hq h j]

theorem marked_le (hq : layout q = true) (h : listed q m = true)
    {a b : Vertex} (ia : edge q i a = true) (ib : edge q i b = true) (ab : a ≠ b) :
    isFour (edge q) a + isFour (edge q) b ≤ population (Nat.land (parent q i) m) := by
  let s := marked (Nat.land (parent q i) m)
  have see {j : Vertex} (ij : edge q i j = true) (c : (hood (edge q) j).card = 4) : j ∈ s := by
    have t := marked_mem.mp ((member hq h j).mpr c)
    unfold s
    rw [marked_mem,Nat.land_eq,Nat.testBit_and,parent_adj hq,ij,t]
    rfl
  rw [pop_marked]
  unfold isFour
  split_ifs with ha hb
  · have sub : ({a,b} : Finset Vertex) ⊆ s := by
      intro k hk
      rcases mem_insert.mp hk with x|x
      · exact x.symm ▸ see ia ha
      · exact (mem_singleton.mp x).symm ▸ see ib hb
    have c : ({a,b} : Finset Vertex).card = 2 := by simp [ab]
    exact c.symm.trans_le (card_le_card sub)
  · exact card_pos.mpr ⟨_,see ia ha⟩
  · exact card_pos.mpr ⟨_,see ib (by assumption)⟩
  · exact Nat.zero_le _

theorem sealed_ok (hq : layout q = true) (h : listed q m = true)
    (s : sealed n q m (fourCount (parent q)) (seven (parent q)) i = true) :
    ¬ Strict.Permit (edge q) n i := by
  rintro ⟨a,b,ia,ib,ab,_,p⟩
  have t := marked_le hq h ia ib ab
  rw [sealed,Sym.forced,fourCount_sound,seven_sound,parent_eq hq] at s
  obtain ⟨main,side⟩ := Bool.and_eq_true_iff.mp s
  rcases p with en|⟨degree,mark⟩
  · unfold Strict.Enough at en
    rw [Nat.blt_eq,Nat.add_eq,Nat.add_eq,Nat.add_eq] at main
    omega
  · have hi := mark.trans t
    rw [pop_degree,parent_eq hq,degree] at side
    exact (Nat.blt_eq.mp ((Bool.or_eq_true_iff.mp side).resolve_right (by decide))).not_ge hi

end T22.Split.LowRank.Shift
#print axioms T22.Split.LowRank.Shift.sealed_ok
