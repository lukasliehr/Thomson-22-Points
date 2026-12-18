import T22.SplitShifted
import T22.SplitJointWindow

/-! The original marker checker can use up to two additional units
in the required marker count, paid for by actual seven-valent labels. -/
noncomputable section
namespace T22.Split.Boost
open Layers Stars Rank.Labels CAP CAP.Enum Finset
open Refined (Reserved checkMark banned)

def Target (n : ℕ) (dst : Flat) (g : ℕ) :=
  Refined.EligibleTarget n dst g ∨ ¬ JointLimit 3 n (edge g)

def boost (t : ℕ) := min 2 (population t)

variable {n q t m u p : ℕ} {a b i j : Vertex} {dst : Flat}

theorem size (res : Reserved 7 q t) (limit : Restrict.Bounds 3 0 n (edge q)) :
    boost t ≤ sevens (edge q) := by
  refine (min_le_right _ _).trans ?_
  rw [pop_marked]
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,le_antisymm (Refined.lowerSeven limit _)
    (res k (marked_mem.mp hk))⟩

theorem refuse (free : Vacant q n) (hn : n < 22) (ij : edge q i j = true)
    (h : ¬ JointLimit 3 (n+1) (Layers.star (edge q) n i j)) :
    ∃ z, Same (Layers.star (edge q) n i j) (edge z) ∧ Target (n+1) dst z :=
  let g := Layers.star (edge q) n i j
  have eq : edge (Refined.code g) = g := Refined.graph_star free hn ij
  ⟨Refined.code g,⟨Equiv.refl _,by rw [eq];exact fun _ _ => rfl⟩,
    Or.inr fun lim => h (eq ▸ lim : JointLimit 3 (n+1) g)⟩

theorem freeBit (hn : n < 22) (free : Vacant q n) (res : Reserved 7 q t)
    (first : First (marked m) (n + boost t + 1) a b)
    (corn : Corners (edge q) i j a b)
    (cap : ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ 7) :
    (Refined.avoid m (banned (n + boost t) m t) a).testBit b.val = false := by
  have light : t.testBit b.val = false := by
    have h := (Refined.raised hn free corn.2.2.2.1 corn.2.2.2.2).trans (cap b)
    exact Bool.eq_false_iff.mpr fun e => by have := res b e;omega
  have off : (banned (n + boost t) m t).testBit b.val = false := by
    unfold banned
    split
    next h =>
      have mem := first.2.2 (by
        have z := Nat.ble_eq.mp h
        rw [pop_marked,Nat.add_eq] at z
        omega)
      rw [Nat.xor_eq,Nat.testBit_xor,marked_mem.mp mem,mask_eq,Nat.testBit_two_pow_sub_one,
        decide_eq_true b.isLt];rfl
    next => exact light
  rw [Refined.avoid,Nat.lor_eq,Nat.testBit_or,off,Bool.false_or,Nat.land_eq,Nat.testBit_and,
    mask_eq,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨e,k⟩ := Bool.and_eq_true_iff.mp bad
  have := first.2.1 (marked_mem.mpr e)
  have := of_decide_eq_true k
  omega

theorem attempt (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (res : Reserved 7 q t)
    (h : checkMark dst q n m (banned (n + boost t) m t) p u = true)
    (first : First (marked m) (n+boost t+1) (center u) b)
    (ij : edge q i j = true) (corn : Corners (edge q) i j (center u) b)
    (best : Best (Layers.star (edge q) n i j) i (vertex n))
    (cap : Budget (Layers.star (edge q) n i j) (n+1))
    (low : ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ 7) :
    ∃ g, Same (Layers.star (edge q) n i j) (edge g) ∧ Refined.EligibleTarget (n+1) dst g := by
  have openBit := freeBit hn free res first corn low
  have find := (Refined.head_ok hq h).2
  obtain ⟨s,hs,rfl⟩ := find i corn.2.1
  obtain ⟨r,hr,rfl⟩ := find j corn.2.2.1
  rcases lt_trichotomy s r with l|e|g
  · exact Refined.single hq hn free h l hr ij corn openBit (.inl best) cap
  · rw [e] at ij
    exact (Sharing.distinct ij rfl).elim
  · rw [swapped] at best cap ⊢
    exact Refined.single hq hn free h g hs ((edge_sym q _ _).trans ij)
      ⟨corn.1,corn.2.2.1,corn.2.1,corn.2.2.2.2,corn.2.2.2.1⟩ openBit (.inr best) cap

theorem cover (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (res : Reserved 7 q t) (limit : Restrict.Bounds 3 0 n (edge q))
    (many : 25 ≤ (marked m).card + (n+boost t+1)) (three : 3 ≤ (marked m).card)
    (find : ∀ i ∈ marked m, ∃ u, center u=i ∧
      checkMark dst q n m (banned (n + boost t) m t) p u = true) :
    Three.Covers n q (Target (n+1) dst) := by
  have sel : Selected (edge q) (marked m) := fun a ha =>
    let ⟨_,e,h⟩ := find a ha
    e ▸ (Refined.head_ok hq h).1
  refine ⟨free,three.trans sel.bound,?_⟩
  intro pair i j a b ij corn _ best cap
  by_cases valid : JointLimit 3 (n+1) (Layers.star (edge q) n i j)
  · apply Exists.imp (p:=fun g => Same (Layers.star (edge q) n i j) (edge g) ∧
        Refined.EligibleTarget (n+1) dst g) (fun _ h => ⟨h.1,Or.inl h.2⟩)
    by_cases low : ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ 7
    · have rule := pressure hn free pair ij corn low valid (min_le_left 2 (population t)) (size res limit)
      have rule' : fours (edge q) + (n+boost t+1) ≤
          24 + isFour (edge q) a + isFour (edge q) b := by unfold boost;omega
      rcases sel.first many corn.1 rule' with h|h
      · obtain ⟨w,rfl,v⟩ := find a h.1
        exact attempt hq hn free res v h ij corn best cap low
      · obtain ⟨w,rfl,v⟩ := find b h.1
        exact attempt hq hn free res v h ij
          ⟨corn.1.symm,corn.2.2.2.1,corn.2.2.2.2,corn.2.1,corn.2.2.1⟩ best cap low
    · exact Refined.impossible free hn ij low
  · exact refuse free hn ij valid

end T22.Split.Boost
#print axioms T22.Split.Boost.cover
