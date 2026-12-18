import T22.FaceDeep

/-! At least eight vertices lie on either side of every induced
square in a surface of minimum degree five. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


namespace Minimal
variable (s : Surface G) (q : Square G x y z w)
  (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)
include s q h m

theorem meets (ia : i ∈ A) (b : 2 ≤ (hood G i ∩ four x y z w).card) :
    G x i = true ∨ G z i = true := by
  by_contra! bad
  have v : hood G i ∩ four x y z w ⊆ {y,w} := by
    intro j hj
    have t := s.m.rev (hood_mem.mp (mem_inter.mp hj).1)
    have l := (mem_inter.mp hj).2
    simp only [four,mem_insert,mem_singleton] at l ⊢
    rcases l with rfl|rfl|rfl|rfl
    · exact (bad.1 t).elim
    · exact .inl rfl
    · exact (bad.2 t).elim
    · exact .inr rfl
  have eq := eq_of_subset_of_card_le v ((by simp [q.yw] : ({y,w}:Finset Vertex).card ≤ 2).trans b)
  have t (j) (p : j ∈ ({y,w}:Finset Vertex)) : G j i = true :=
    s.m.rev (hood_mem.mp (mem_inter.mp (eq.symm ▸ p : j ∈ hood G i ∩ four x y z w)).1)
  exact opposite' s q h m ia (t y (by simp)) (t w (by simp))

theorem boundary_markers : ∃ v u b c : Vertex, ∀ i ∈ A, 2 ≤ (hood G i ∩ four x y z w).card →
    i ∈ ({v,u,b,c} : Finset Vertex) := by
  have q₁ := q.rot s.m
  have q₂ := q₁.rot s.m
  have q₃ := q₂.rot s.m
  have h₁ : Side G (four y z w x) A := q.rotate_set ▸ h
  have h₂ : Side G (four z w x y) A := q₁.rotate_set ▸ h₁
  have h₃ : Side G (four w x y z) A := q₂.rotate_set ▸ h₂
  obtain ⟨v,av,xv,yv⟩ := h.near s q
  obtain ⟨u,au,yu,zu⟩ := h₁.near s q₁
  obtain ⟨b,ab,zb,wb⟩ := h₂.near s q₂
  obtain ⟨c,ac,wc,xc⟩ := h₃.near s q₃
  refine ⟨v,u,b,c,fun i ai d => ?_⟩
  have v₁ := meets s q h m ai d
  have v₂ := meets s q₁ h₁ (q.rotate_set ▸ m) ai (q.rotate_set ▸ d)
  simp only [mem_insert,mem_singleton]
  rcases v₁ with a|a <;> rcases v₂ with d|d
  · exact .inl (h.unique s q ai av a d xv yv)
  · exact .inr (.inr (.inr (h₃.unique s q₃ ai ac d a wc xc)))
  · exact .inr (.inl (h₁.unique s q₁ ai au d a yu zu))
  · exact .inr (.inr (.inl (h₂.unique s q₂ ai ab a d zb wb)))

theorem eight : 8 ≤ A.card := by
  by_contra! small
  obtain ⟨v,av,hv⟩ := deep s q h m
  obtain ⟨u,b,c,d,cover⟩ := boundary_markers s q h m
  have low (i) (hi : i ∈ hood G v) : 2 ≤ (hood G i ∩ four x y z w).card := by
    have sub : hood G i ⊆ (hood G i ∩ four x y z w) ∪ insert v (hood G i ∩ hood G v) := by
      intro j ij
      rcases mem_union.mp (h.hood_le s.m (hv hi) ij) with e|e
      · exact mem_union_left _ (mem_inter.mpr ⟨ij,e⟩)
      by_cases jv : j = v
      · exact mem_union_right _ (mem_insert.mpr (.inl jv))
      exact mem_union_right _ (mem_insert.mpr (.inr (mem_inter.mpr ⟨ij,
        hood_mem.mpr (universal s q h m (by omega) av hv e (Ne.symm jv))⟩)))
    have cnt := (s.low i (h.active (hv hi))).trans ((card_le_card sub).trans (card_union_le _ _))
    have t := card_insert_le v (hood G i ∩ hood G v)
    rw [s.m.link_reg hi] at t
    omega
  have sub : hood G v ⊆ {u,b,c,d} := fun i hi => cover i (hv hi) (low _ hi)
  have t := (s.low v (h.active av)).trans (card_le_card sub)
  have s₁ := card_insert_le u ({b,c,d}:Finset Vertex)
  have s₂ := card_insert_le b ({c,d}:Finset Vertex)
  have s₃ := card_insert_le c ({d}:Finset Vertex)
  rw [card_singleton] at s₃
  omega

end Minimal

theorem Side.eight (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) :
    8 ≤ A.card := by
  induction A using Finset.strongInductionOn generalizing x y z w with
  | _ A ih =>
    by_cases m : Minimal G (four x y z w) A
    · exact Minimal.eight s q h m
    unfold Minimal at m
    push Not at m
    obtain ⟨a,aa,b,c,d,r,bc⟩ := m
    have sub : four a b c d ⊆ four x y z w ∪ A := by
      intro v hv
      simp only [four,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact mem_union_right _ aa
      · exact h.hood_le s.m aa (hood_mem.mpr r.a)
      · exact bc
      · exact h.hood_le s.m aa (hood_mem.mpr (s.m.rev r.d))
    have non : ¬ four x y z w ⊆ four a b c d := by
      intro le
      have e := eq_of_subset_of_card_le le ((r.size s.m).trans (q.size s.m).symm).le
      exact h.away aa (e.symm ▸ (by simp [four] : a ∈ four a b c d))
    obtain ⟨v,vi,vo⟩ := not_subset.mp non
    obtain ⟨U,hu,ua⟩ := h.shrink s (q.ring s.m) (q.conn s.m) (r.ring s.m) sub vi vo
    have lt : U ⊂ A :=
      ⟨ua,fun ba => hu.away (ba aa) (by simp [four])⟩
    exact (ih U lt r hu).trans (card_le_card ua)

end T22.Split.Layers
#print axioms T22.Split.Layers.Side.eight
