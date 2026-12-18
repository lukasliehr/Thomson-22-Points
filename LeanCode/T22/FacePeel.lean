import T22.FaceEight

/-! A square through an edge between valence-five vertices would
require two additional vertices on each side. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


namespace Side
variable (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A)
include s q h

theorem count_x : (hood G x ∩ A).card +
    (hood G x ∩ ((support G \ four x y z w) \ A)).card + 2 = (hood G x).card := by
  let C := hood G x \ four x y z w
  let D := hood G x ∩ A
  have sub : D ⊆ C := fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,h.away (mem_inter.mp hi).2⟩
  have eq : hood G x ∩ ((support G \ four x y z w) \ A) = C \ D := by
    ext i
    have act : i ∈ hood G x → i ∈ support G :=
      fun hi => s.m.vertex (s.m.rev (hood_mem.mp hi))
    simp only [C,D,mem_inter,mem_sdiff]
    tauto
  rw [eq,add_comm (hood G x ∩ A).card,card_sdiff_add_card_eq_card sub]
  have e := card_sdiff_add_card_inter (hood G x) (four x y z w)
  rw [q.neighbors s.m] at e
  exact e

theorem count_y : (hood G y ∩ A).card +
    (hood G y ∩ ((support G \ four x y z w) \ A)).card + 2 = (hood G y).card := by
  rw [q.rotate_set]
  exact count_x s (q.rot s.m) (q.rotate_set ▸ h)

omit s q in
theorem swap_side : Side G (four y x w z) A := by
  have e : four x y z w = four y x w z := by ext;simp [four,or_left_comm,or_comm]
  rw [← e]
  exact h

theorem opposite_side (ia : i ∈ A) (xi : G x i = true)
    (small : (hood G x ∩ A).card ≤ 1) : G w i = true := by
  let r := ((q.rot s.m).rot s.m).rot s.m
  have t : Side G (four w x y z) A :=
    by rw [show four w x y z = four x y z w by ext;simp [four,or_left_comm,or_comm]];exact h
  obtain ⟨u,au,wu,xu⟩ := t.near s r
  have eq := card_le_one.mp small _ (mem_inter.mpr ⟨hood_mem.mpr xu,au⟩)
    _ (mem_inter.mpr ⟨hood_mem.mpr xi,ia⟩)
  exact eq ▸ wu

theorem not_both :
    (hood G x ∩ A).card ≤ 1 → (hood G y ∩ A).card ≤ 1 → False := by
  intro a b
  obtain ⟨i,ai,xi,yi⟩ := h.near s q
  obtain ⟨j,aj,yj,zj⟩ := near s (q.rot s.m) (q.rotate_set ▸ h)
  have eq := card_le_one.mp b _ (mem_inter.mpr ⟨hood_mem.mpr yj,aj⟩)
    _ (mem_inter.mpr ⟨hood_mem.mpr yi,ai⟩)
  exact no_hub s q xi yi (eq ▸ zj) (h.opposite_side s q ai xi a)

theorem pair_shift (small : (hood G x ∩ A).card ≤ 1) (dy : (hood G y).card = 5) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ Square G a b z w := by
  have c := count_y s q h
  obtain ⟨v,vB,yv⟩ := (h.complement s.m).touch s (q.ring s.m) (q.conn s.m)
      (by simp [four] : y ∈ four x y z w)
  have lp := card_pos.mpr ⟨v,mem_inter.mpr ⟨hood_mem.mpr yv,vB⟩⟩
  have cap : (hood G y ∩ A).card ≤ 2 := by omega
  obtain ⟨a,aa,xa,ya⟩ := h.near s q
  obtain ⟨b,ab,yb,zb⟩ := near s (q.rot s.m) (q.rotate_set ▸ h)
  have wa := h.opposite_side s q aa xa small
  have az : G a z = false := Bool.eq_false_iff.mpr fun p => no_hub s q xa ya (s.m.rev p) wa
  have ne : a ≠ b := fun e => Bool.false_ne_true (az.symm.trans (e.symm ▸ s.m.rev zb))
  have eq : hood G y ∩ A = {a,b} := by
    refine (eq_of_subset_of_card_le ?_ (cap.trans_eq (by simp [ne]))).symm
    exact insert_subset (mem_inter.mpr ⟨hood_mem.mpr ya,aa⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hood_mem.mpr yb,ab⟩))
  have yes : G a b = true := by
    by_contra no
    have sub : hood G y ∩ hood G a ⊆ {x} := by
      intro t ht
      obtain ⟨yt,at'⟩ := mem_inter.mp ht
      rw [mem_singleton]
      by_cases ts : t ∈ four x y z w
      · have a₁ := mem_inter.mpr ⟨yt,ts⟩
        rw [q.rotate_set,(q.rot s.m).inside s.m,mem_insert,mem_singleton] at a₁
        exact a₁.resolve_left (fun e => Bool.false_ne_true (az.symm.trans (e ▸ hood_mem.mp at')))
      have a₁ := mem_inter.mpr ⟨yt,h.contain s.m aa (hood_mem.mp at') ts⟩
      rw [eq,mem_insert,mem_singleton] at a₁
      exact (no ((a₁.resolve_left (s.m.distinct (hood_mem.mp at')).symm) ▸ hood_mem.mp at')).elim
    have a₁ := card_le_card sub
    rw [s.m.adj _ _ ya,card_singleton] at a₁
    omega
  have na : a ≠ z := fun e => h.away aa (by simp [four,e])
  have nb : b ≠ w := fun e => h.away ab (by simp [four,e])
  have r : Square G a y z w := ⟨s.m.rev ya,q.b,q.c,wa,az,q.bd,na,q.yw⟩
  have bw : G b w = false :=
    Bool.eq_false_iff.mpr fun e => no_hub s r yes yb zb (s.m.rev e)
  exact ⟨a,b,aa,ab,yes,s.m.rev zb,q.c,wa,az,bw,na,nb⟩

theorem ten_aux (small : (hood G x ∩ A).card ≤ 1) (dy : (hood G y).card = 5) :
    10 ≤ A.card := by
  obtain ⟨a,b,aa,ab,t⟩ := h.pair_shift s q small dy
  have sub : four a b z w ⊆ four x y z w ∪ A := by
    intro u hu
    simp only [four,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> simp [four,aa,ab]
  have no : x ∉ four a b z w := by
    have xa : x ≠ a := fun e => h.away aa (by simp [four,e.symm])
    have xb : x ≠ b := fun e => h.away ab (by simp [four,e.symm])
    simp [four,xa,xb,q.xz,(s.m.distinct q.d).symm]
  obtain ⟨U,hu,ua⟩ := h.shrink s (q.ring s.m) (q.conn s.m) (t.ring s.m) sub
    (by simp [four]) no
  have cnt := hu.eight s t
  have sub' : insert a (insert b U) ⊆ A := insert_subset aa (insert_subset ab ua)
  have na : a ∉ U := fun ha => hu.away ha (by simp [four])
  have nb : b ∉ U := fun hb => hu.away hb (by simp [four])
  have n := card_le_card sub'
  rw [card_insert_of_notMem (by simp [na,s.m.distinct t.a]),card_insert_of_notMem nb] at n
  omega

theorem ten (dx : (hood G x).card = 5) (dy : (hood G y).card = 5) :
    10 ≤ A.card := by
  by_cases a : (hood G x ∩ A).card ≤ 1
  · exact h.ten_aux s q a dy
  by_cases b : (hood G y ∩ A).card ≤ 1
  · have rev : Square G y x w z :=
      ⟨s.m.rev q.a,s.m.rev q.d,s.m.rev q.c,s.m.rev q.b,q.bd,q.ac,q.yw,q.xz⟩
    exact ten_aux s rev (h.swap_side) b dx
  have t := h.count_x s q
  have u := h.count_y s q
  exact ((h.complement s.m).not_both s q (by omega) (by omega)).elim

end Side
end T22.Split.Layers
#print axioms T22.Split.Layers.Side.ten
