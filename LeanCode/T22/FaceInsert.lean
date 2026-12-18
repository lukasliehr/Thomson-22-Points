import T22.FaceMap

/-! Incidences forced by the triangular atlas. -/
noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing.Atlas
variable {T A : Atlas} {n : ℕ} {i j k x u y v : Label}

theorem Reverse.mono (p : T.Reverse A n) : ∀ {i j}, A.edge i j → T.edge i j := by
  induction p with
  | start => exact fun e => e
  | erase _ _ _ ih => exact fun e => ih (Or.inl e)

theorem common_corners (h : T.Regular) (e : T.edge i j) :
    T.nbr i ∩ T.nbr j ⊆ {T.turn i j, T.turn j i} :=
  fun k hk =>
    have hi := mem_nbr.mp (mem_inter.mp hk).1
    have hj := mem_nbr.mp (mem_inter.mp hk).2
    (h.clique i j k e hj (h.rev hi)).elim
      (fun t => mem_insert.mpr (Or.inl t.a.next.symm))
      (fun t => mem_insert.mpr (Or.inr (mem_singleton.mpr t.b.next.symm)))

theorem common_le (h : T.Regular) (e : T.edge i j) :
    (T.nbr i ∩ T.nbr j).card ≤ 2 :=
  (card_le_card (common_corners h e)).trans ((card_insert_le _ _).trans (by simp))

theorem common_two (h : T.Regular) (ht : T.Pure) (e : T.edge i j) :
    (T.nbr i ∩ T.nbr j).card = 2 :=
  have ⟨a,ha⟩ := ht i j e
  have ⟨b,hb⟩ := ht j i (h.rev e)
  have ne : a ≠ b := fun eq => ha.c.not_rev h (eq.symm ▸ hb.a)
  have sub : ({a,b} : Finset Label) ⊆ T.nbr i ∩ T.nbr j :=
    insert_subset (mem_inter.mpr ⟨mem_nbr.mpr (h.rev ha.c.edge),mem_nbr.mpr ha.b.edge⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr hb.b.edge,mem_nbr.mpr (h.rev hb.c.edge)⟩))
  le_antisymm (common_le h e) ((show ({a,b} : Finset Label).card = 2 by simp [ne]).symm.trans_le
    (card_le_card sub))

theorem Cut.final_sides (c : A.Cut x u y v) (h : T.Regular)
    (p : T.Reverse (A.split x u y v) n)
    (e : (A.split x u y v).edge i j) (f : ¬ A.edge i j)
    (ik : T.edge i k) (jk : T.edge j k) : A.edge i k :=
  have xy : T.edge x y := p.mono c.can_delete.1
  have sub : ({u,v} : Finset Label) ⊆ T.nbr x ∩ T.nbr y :=
    insert_subset (mem_inter.mpr ⟨mem_nbr.mpr (p.mono (Or.inl c.old.a.edge)),
      mem_nbr.mpr (p.mono (Or.inl (c.reg.rev c.old.b.edge)))⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr (p.mono (Or.inl (c.reg.rev c.old.d.edge))),
        mem_nbr.mpr (p.mono (Or.inl c.old.c.edge))⟩))
  have ne := (c.old.dist c.reg).2.2.2.2.1
  have eq : ({u,v} : Finset Label) = T.nbr x ∩ T.nbr y :=
    eq_of_subset_of_card_le sub ((common_le h xy).trans (by simp [ne]))
  have aux {a : Label} (xk : T.edge x a) (yk : T.edge y a) : A.edge x a ∧ A.edge y a :=
    have hm : a ∈ ({u,v} : Finset Label) :=
      eq.symm ▸ mem_inter.mpr ⟨mem_nbr.mpr xk,mem_nbr.mpr yk⟩
    (mem_insert.mp hm).elim
      (fun t => t.symm ▸ And.intro c.old.a.edge (c.reg.rev c.old.b.edge))
      (fun t => (mem_singleton.mp t).symm ▸ And.intro (c.reg.rev c.old.d.edge) c.old.c.edge)
  (Or.resolve_left e f).elim
    (fun t => t.1.symm ▸ (aux (t.1 ▸ ik) (t.2 ▸ jk)).1)
    (fun t => t.1.symm ▸ (aux (t.2 ▸ jk) (t.1 ▸ ik)).2)

theorem Reverse.independent (p : T.Reverse A n) (h : T.Regular) :
    ∀ {i j k}, T.edge i j → ¬ A.edge i j → T.edge i k → T.edge j k → A.edge i k := by
  induction p with
  | start => exact fun _ _ ik _ => ik
  | @erase A x u y v n c _ path ih =>
    exact fun {i j k} ij nij ik jk =>
      if e : (A.split x u y v).edge i j then c.final_sides h path e nij ik jk
      else Classical.byContradiction fun nk =>
        e (Or.inl (c.final_sides h path (ih ij e ik jk) nk ij (h.rev jk)))

end T22.Drawing.Atlas
