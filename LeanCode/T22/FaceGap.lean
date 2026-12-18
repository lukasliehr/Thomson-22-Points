import T22.SplitSevenLimit

/-!
A side of a separating induced square. Any new square made up of
these four vertices and that side, using at least one new vertex,
cuts off a strictly smaller side. This needs no classification of
small planar maps.
-/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


structure Side (G : AdjTable) (S A : Finset Vertex) : Prop where
  part : A ⊆ support G \ S
  some : A.Nonempty
  other : ∃ j ∈ support G \ S, j ∉ A
  closed : ClosedOn G (support G \ S) (· ∈ A)

structure Surface (G : AdjTable) : Prop where
  m : Mesh G
  sup : Linked G (support G)
  sep : Separates G
  low : ∀ i ∈ support G, 5 ≤ (hood G i).card

theorem make_side (s : Surface G) (cy : RingSet G S) :
    ∃ A, Side G S A := by
  have sep := s.sep S cy
  unfold Linked at sep
  push Not at sep
  obtain ⟨P,cl,i,hi,e,j,hj,n⟩ := sep
  exact ⟨(support G \ S).filter P,filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,e⟩⟩,
    ⟨j,hj,fun t => n (mem_filter.mp t).2⟩,fun u v a b uv up =>
      mem_filter.mpr ⟨b,cl u v a b uv (mem_filter.mp up).2⟩⟩

namespace Side
variable (h : Side G S A)
include h

theorem active (e : i ∈ A) : i ∈ support G := (mem_sdiff.mp (h.part e)).1

theorem away (e : i ∈ A) : i ∉ S := (mem_sdiff.mp (h.part e)).2

theorem complement (m : Mesh G) : Side G S ((support G \ S) \ A) :=
  ⟨sdiff_subset,
   let ⟨u,r,t⟩ := h.other
   ⟨u,mem_sdiff.mpr ⟨r,t⟩⟩,
   let ⟨u,r⟩ := h.some
   ⟨u,h.part r,fun f => (mem_sdiff.mp f).2 r⟩,
   fun u v p q uv gu => mem_sdiff.mpr ⟨q,fun gv =>
     (mem_sdiff.mp gu).2 (h.closed v u q p (m.rev uv) gv)⟩⟩

theorem contain (m : Mesh G) (e : i ∈ A) (edge : G i j = true) (out : j ∉ S) : j ∈ A :=
  h.closed i j (h.part e) (mem_sdiff.mpr ⟨m.vertex (m.rev edge),out⟩) edge e

theorem hood_le (m : Mesh G) (e : i ∈ A) : hood G i ⊆ S ∪ A :=
  fun _ t => mem_union.mpr (or_iff_not_imp_left.mpr (h.contain m e (hood_mem.mp t)))

theorem touch (s : Surface G) (cy : RingSet G S) (lk : Linked G S) (hi : i ∈ S) :
    ∃ j ∈ A, G i j = true := by
  by_contra bad
  obtain ⟨u,r⟩ := h.some
  have out : Mesh.OutsideOn G S (fun v => v ∉ A) i :=
    fun j t _ p => bad ⟨j,p,t⟩
  have cl : ClosedOn G (support G \ S) (fun v => v ∉ A) :=
    fun a b x y z k t => k (h.closed _ _ y x (s.m.rev z) t)
  exact s.m.reach_out cy lk s.sup hi cl out u (h.part r) r

theorem shrink (s : Surface G) (cy : RingSet G S) (lk : Linked G S)
    (new : RingSet G B) (sub : B ⊆ S ∪ A) (unused : i ∈ S) (off : i ∉ B) :
    ∃ U, Side G B U ∧ U ⊆ A := by
  have notB (v : Vertex) (hv : v ∉ S) (ha : v ∉ A) : v ∉ B :=
    fun e => ha ((mem_union.mp (sub e)).resolve_left hv)
  have iB : i ∈ support G \ B := by
    obtain ⟨v,_,iv⟩ := h.touch s cy lk unused
    exact mem_sdiff.mpr ⟨s.m.vertex iv,off⟩
  obtain ⟨V,d⟩ := make_side s new
  obtain ⟨U,u,iu⟩ : ∃ U, Side G B U ∧ i ∉ U :=
    if a : i ∈ V then ⟨_,d.complement s.m,fun z => (mem_sdiff.mp z).2 a⟩
    else ⟨V,d,a⟩
  let P := fun v => v ∈ A ∨ v ∉ U
  have cl : ClosedOn G (support G \ S) P := by
    intro v t hv ht e pv
    by_cases ta : t ∈ A
    · exact .inl ta
    have va : v ∉ A := fun va => ta (h.closed _ _ hv ht e va)
    exact .inr fun tu => pv.resolve_left va
      (u.contain s.m tu (s.m.rev e) (notB _ (mem_sdiff.mp hv).2 va))
  have around : Mesh.OutsideOn G S P i :=
    fun v iv outside => .inr fun vu => iu (u.contain s.m vu (s.m.rev iv) off)
  have outside := s.m.reach_out cy lk s.sup unused cl around
  refine ⟨U,u,fun v vu => ?_⟩
  by_cases vs : v ∈ S
  · obtain ⟨t,ht,e⟩ := (h.complement s.m).touch s cy lk vs
    have ts := (mem_sdiff.mp (mem_sdiff.mp ht).1).2
    have ta := (mem_sdiff.mp ht).2
    exact ((outside t (mem_sdiff.mp ht).1).resolve_left ta
      (u.contain s.m vu e (notB _ ts ta))).elim
  exact (outside v (mem_sdiff.mpr ⟨u.active vu,vs⟩)).resolve_right (not_not.mpr vu)

end Side
end T22.Split.Layers
