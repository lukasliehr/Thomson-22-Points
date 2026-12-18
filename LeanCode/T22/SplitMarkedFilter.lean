import T22.SplitThreeCheck

/-! On a direct subdivision, each common marker acquires one new
neighbor. A marked vertex at the cap therefore cannot be the other marker. If the
two markers are both on the supplied four-list, the lower is responsible.
One mask encodes these two exclusions for the entire rectangle. -/
noncomputable section
namespace T22.Split.Refined
open Finset CAP CAP.Enum Layers Stars Rank.Labels

def Reserved (D q t : ℕ) : Prop :=
  ∀ k : Vertex, t.testBit k.val = true → D ≤ (hood (edge q) k).card

def avoid (m t : ℕ) (a : Vertex) :=
  Nat.lor t (Nat.land m (mask (Nat.succ a.val)))

def live (q m t : ℕ) (a i j : Vertex) :=
  !included (Nat.land (parent q i) (parent q j)) (avoid m t a)

def wide (q m t u : ℕ) :=
  let r := fun k => parent q (neighbor u k)
  included (Rect.box (r 0) (r 2) (r 1) (r 3)) (avoid m t (center u))

variable {n q t u m : ℕ} {a b i j : Vertex}

theorem raised (hn : n < 22) (free : Vacant q n) (ib : edge q i b = true)
    (jb : edge q j b = true) :
    (hood (edge q) b).card+1 ≤ (hood (Layers.star (edge q) n i j) b).card := by
  have bn := (Sharing.away_val free hn ib).2
  have bi := (Sharing.distinct ib).symm
  have bj := (Sharing.distinct jb).symm
  have off : vertex n ∉ hood (edge q) b := by simp [hood_mem,free b]
  have add : insert (vertex n) (hood (edge q) b) ⊆ hood (Layers.star (edge q) n i j) b := by
    apply insert_subset
    · exact hood_mem.mpr (by simp [Layers.star,bn,show (vertex n).val=n from Nat.mod_eq_of_lt hn,rim,ib,jb])
    · intro x hx
      have e := hood_mem.mp hx
      exact hood_mem.mpr (by simp [Layers.star,bn,(Sharing.away_val free hn e).2,e,bi,bj])
  rw [←card_insert_of_notMem off]
  exact card_le_card add

theorem permitted {D : ℕ} (hn : n < 22) (free : Vacant q n) (reserved : Reserved D q t)
    (first : First (marked m) (n+1) a b)
    (corn : Corners (edge q) i j a b)
    (cap : ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ D) :
    (avoid m t a).testBit b.val = false := by
  have hb := (raised hn free corn.2.2.2.1 corn.2.2.2.2).trans (cap b)
  have light : t.testBit b.val = false :=
    Bool.eq_false_iff.mpr fun hit => by have := reserved b hit;omega
  have select : (m.testBit b.val && decide (b.val < a.val+1)) = false :=
    Bool.eq_false_iff.mpr fun e =>
      have ⟨one,two⟩ := Bool.and_eq_true_iff.mp e
      have x := first.2.1 (marked_mem.mpr one)
      have l := of_decide_eq_true two
      by omega
  simp only [avoid,Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,light,
    Bool.false_or,mask_eq,Nat.testBit_two_pow_sub_one]
  exact select

theorem live_ok (hq : layout q = true) (ib : edge q i b = true)
    (jb : edge q j b = true) (ok : (avoid m t a).testBit b.val = false) :
    live q m t a i j = true :=
  have seen : (Nat.land (parent q i) (parent q j)).testBit b.val = true :=
    by rw [Nat.land_eq,Nat.testBit_and,parent_adj hq,parent_adj hq,ib,jb];rfl
  by rw [live,Bool.not_eq_true'];exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (ok.symm.trans (incl h _ seen))

theorem not_wide {s r : ℕ} (cross : Rect.Cross s r)
    (h : live q m t (center u) (neighbor u s) (neighbor u r) = true) :
    wide q m t u = false := by
  let R := fun k => parent q (neighbor u k)
  let box := Rect.box (R 0) (R 2) (R 1) (R 3)
  have sub (k : ℕ) (e : (R s &&& R r).testBit k = true) : box.testBit k = true := by
    simp only [box,Rect.box,Nat.lor_eq,Nat.land_eq,Nat.testBit_and,Nat.testBit_or,
      Bool.and_eq_true,Bool.or_eq_true] at e ⊢
    rcases cross with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  apply Bool.eq_false_iff.mpr
  intro cleared
  rw [live,Bool.not_eq_true'] at h
  apply Bool.false_ne_true
  refine h.symm.trans (Nat.beq_eq.mpr (Nat.eq_of_testBit_eq fun k => ?_))
  rw [Nat.lor_eq,Nat.testBit_or]
  by_cases e : (R s &&& R r).testBit k = true
  · have covered := incl (show included box (avoid m t (center u)) = true from cleared) k (sub k e)
    rw [covered,Bool.or_true]
  · exact (show ((R s &&& R r).testBit k || _) = _ by rw [Bool.eq_false_iff.mpr e,Bool.false_or])

end T22.Split.Refined
#print axioms T22.Split.Refined.permitted
#print axioms T22.Split.Refined.not_wide
