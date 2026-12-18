import T22.FaceCorner

/-! A smallest square side contains a vertex seeing no boundary
point. If the side had at most seven vertices, every other interior
vertex would be adjacent to it. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


namespace Minimal
variable (s : Surface G) (q : Square G x y z w)
  (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)

include s q h m

theorem anchor_bound (ia : i ∈ A) : (hood G i ∩ four x y z w).card ≤ 2 := by
  have sub : four x y z w ⊆ {x,z} ∪ ({y,w} : Finset Vertex) := by
    intro v hv
    simp [four] at hv ⊢
    tauto
  have bound (u v : Vertex) (p : G u i = true → G v i = true → False) :
      (hood G i ∩ {u,v}).card ≤ 1 := by
    rcases Bool.eq_false_or_eq_true (G i u) with e|e
    · have t : G i v = false := Bool.eq_false_iff.mpr fun q => p (s.m.rev e) (s.m.rev q)
      have b : hood G i ∩ {u,v} ⊆ {u} := by intro r hr; simp at hr ⊢;grind
      exact (card_le_card b).trans_eq (card_singleton _)
    · have b : hood G i ∩ {u,v} ⊆ {v} := by intro r hr; simp at hr ⊢;grind
      exact (card_le_card b).trans_eq (card_singleton _)
  have le := card_le_card (inter_subset_inter (Subset.refl (hood G i)) sub)
  rw [inter_union_distrib_left] at le
  exact le.trans ((card_union_le _ _).trans (Nat.add_le_add
    (bound x z (opposite s q h m ia)) (bound y w (opposite' s q h m ia))))

theorem deep : ∃ u ∈ A, hood G u ⊆ A := by
  obtain ⟨v,av,xv,yv⟩ := h.near s q
  have vz : G v z = false := Bool.eq_false_iff.mpr fun t => opposite s q h m av xv (s.m.rev t)
  have vw : G v w = false := Bool.eq_false_iff.mpr fun t => opposite' s q h m av yv (s.m.rev t)
  have vo := h.away av
  simp only [four,mem_insert,mem_singleton,not_or] at vo
  by_contra no
  replace no : ∀ i, i ∈ A → ¬hood G i ⊆ A := fun i hi t => no ⟨i,hi,t⟩
  have cover : hood G v ⊆ (hood G v ∩ hood G x) ∪ (hood G v ∩ hood G y) := by
    intro i vi
    have edge := hood_mem.mp vi
    by_cases xi : G x i = true
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨vi,hood_mem.mpr xi⟩))
    by_cases yi : G y i = true
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨vi,hood_mem.mpr yi⟩))
    have ix : i ≠ x := fun e => yi (e.symm ▸ s.m.rev q.a)
    have iy : i ≠ y := fun e => xi (e.symm ▸ q.a)
    have iz : i ≠ z := fun e => Bool.false_ne_true (vz.symm.trans (e ▸ edge))
    have iw : i ≠ w := fun e => Bool.false_ne_true (vw.symm.trans (e ▸ edge))
    have ai := h.contain s.m av edge (by simp [four,ix,iy,iz,iw])
    apply False.elim
    apply no i ai
    intro j ij
    have e := hood_mem.mp ij
    by_cases js : j ∈ four x y z w
    · simp only [four,mem_insert,mem_singleton] at js
      rcases js with rfl|rfl|rfl|rfl
      · exact (xi (s.m.rev e)).elim
      · exact (yi (s.m.rev e)).elim
      · have q' : Square G v y j i :=
          ⟨s.m.rev yv,q.b,s.m.rev e,s.m.rev edge,vz,Bool.eq_false_iff.mpr yi,
            vo.2.2.1,iy.symm⟩
        exact (m av q' (by simp [four])).elim
      · have q' : Square G v x j i :=
          ⟨s.m.rev xv,s.m.rev q.d,s.m.rev e,s.m.rev edge,vw,Bool.eq_false_iff.mpr xi,
            vo.2.2.2,ix.symm⟩
        exact (m av q' (by simp [four])).elim
    exact h.contain s.m ai e js
  have c := (s.low v (h.active av)).trans ((card_le_card cover).trans (card_union_le _ _))
  rw [s.m.adj v x (s.m.rev xv),s.m.adj v y (s.m.rev yv)] at c
  omega

omit q h in
theorem common_le (ia : i ∈ A) (ja : j ∈ A) (ne : i ≠ j) (e : G i j = false) :
    (hood G i ∩ hood G j).card ≤ 2 := by
  let T := hood G i ∩ hood G j
  have clique {v u} (hv : v ∈ T) (hu : u ∈ T) (ne' : v ≠ u) : G v u = true := by
    have ⟨a,b⟩ := mem_inter.mp hv
    have ⟨c,d⟩ := mem_inter.mp hu
    exact Bool.eq_true_of_not_eq_false fun z =>
      m ia (show Square G i v j u from ⟨hood_mem.mp a,s.m.rev (hood_mem.mp b),hood_mem.mp d,
        s.m.rev (hood_mem.mp c),e,z,ne,ne'⟩) (mem_union_right _ ja)
  by_cases two : ∃ u ∈ T, ∃ v ∈ T, u ≠ v
  · obtain ⟨u,hu,v,hv,uv⟩ := two
    have sub : T ⊆ {u,v} := by
      intro r hr
      rw [mem_insert,mem_singleton]
      by_contra! no
      have t := s.m.hood_free i u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 r (mem_inter.mp hr).1
        (clique hu hv uv) (clique hv hr no.2.symm)
      exact Bool.false_ne_true (t.symm.trans (clique hr hu no.1))
    exact (card_le_card sub).trans_eq (by simp [uv])
  have t : T.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    Classical.byContradiction fun ne' => two ⟨u,hu,v,hv,ne'⟩
  exact t.trans (by decide)

theorem universal (small : A.card ≤ 7) (ia : i ∈ A) (deep : hood G i ⊆ A)
    (ja : j ∈ A) (ne : i ≠ j) : G i j = true := by
  by_contra bad
  have ij : G i j = false := Bool.eq_false_iff.mpr bad
  have ii : i ∉ hood G i := by simp [s.m.loop]
  have ji : j ∉ hood G i := by simp [ij]
  have sub : insert i (insert j (hood G i)) ⊆ A := insert_subset ia (insert_subset ja deep)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (by simp [ne,ii]),card_insert_of_notMem ji]
    have := s.low i (h.active ia);omega)
  have cover : hood G j ⊆ (hood G j ∩ four x y z w) ∪ (hood G i ∩ hood G j) := by
    intro v hv
    refine mem_union.mpr ((mem_union.mp (h.hood_le s.m ja hv)).imp (fun k => mem_inter.mpr ⟨hv,k⟩)
      (fun k => mem_inter.mpr ⟨?_,hv⟩))
    rw [←eq,mem_insert,mem_insert] at k
    rcases k with rfl|rfl|a
    · exact (bad (s.m.rev (hood_mem.mp hv))).elim
    · simp [s.m.loop] at hv
    exact a
  have cnt := (s.low j (h.active ja)).trans ((card_le_card cover).trans (card_union_le _ _))
  have a := anchor_bound s q h m ja
  have b := common_le s m ia ja ne ij
  omega

end Minimal
end T22.Split.Layers
