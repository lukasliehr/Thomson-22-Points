import T22.SplitSpoke

/-! Adapted to 22 labels from the server proofs in Thomson17-Verify, modules MapContract MapHoods MapOld MapHead MapQuotient. -/


/-! The graph quotient by an edge that lies on no induced square. -/
noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers

variable {G H : AdjTable} {S K : Finset Vertex} {f : Vertex → Vertex}

theorem Linked.map (hc : Linked G S)
    (edges : ∀ i j, i ∈ S → j ∈ S → G i j = true → f i = f j ∨ H (f i) (f j) = true) :
    Linked H (S.image f) := by
  intro P cl x hx px y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have h : ClosedOn G S (fun k => P (f k)) := by
    intro a b ha hb e t
    exact (edges _ _ ha hb e).elim (fun eq => by rw [← eq]; exact t)
      (fun h => cl _ _ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h t)
  exact hc _ h i hi px j hj

theorem Linked.union (hs : Linked G S) (hk : Linked G K) (h : (S ∩ K).Nonempty) :
    Linked G (S ∪ K) := by
  intro P cl x hx px y hy
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have c : ClosedOn G S P := fun _ _ ha hb =>
    cl _ _ (mem_union_left _ ha) (mem_union_left _ hb)
  have d : ClosedOn G K P := fun _ _ ha hb =>
    cl _ _ (mem_union_right _ ha) (mem_union_right _ hb)
  have pz : P z := (mem_union.mp hx).elim (fun h => hs _ c x h px _ a)
    (fun h => hk _ d x h px _ b)
  exact (mem_union.mp hy).elim (hs _ c z a pz y) (hk _ d z b pz y)

def fold (u v x : Vertex) := if x = v then u else x

namespace Contractible
variable {u v a b i j : Vertex} (h : Contractible G u v a b)
include h

theorem lift_edge (ij : G i j = true) :
    fold u v i = fold u v j ∨ merge G u v (fold u v i) (fold u v j) = true := by
  by_cases iv : i = v
  · subst i
    by_cases jv : j = v
    · simp [jv]
    by_cases ju : j = u
    · simp [fold,ju,h.distinct]
    exact Or.inr (by simp [fold,jv,h.merged_neighbor,ju,ij])
  by_cases jv : j = v
  · subst j
    by_cases iu : i = u
    · simp [fold,iu,h.distinct]
    rw [h.merged_sym]
    exact Or.inr (by simp [fold,iv,h.merged_neighbor,iu,(h.sym _ _).trans ij])
  by_cases e : i = j
  · exact Or.inl (by rw [e])
  right
  simp only [fold,if_neg iv,if_neg jv]
  unfold merge
  split_ifs <;> grind

theorem pull_edge (e : merge G u v i j = true) :
    ∃ x y, G x y = true ∧ fold u v x = i ∧ fold u v y = j := by
  unfold merge at e
  split at e
  · contradiction
  · rename_i hn
    obtain ⟨iv,jv,ij⟩ := (show i ≠ v ∧ j ≠ v ∧ i ≠ j by simpa only [not_or] using hn)
    split at e
    · rename_i eq; subst i
      rcases Bool.or_eq_true_iff.mp e with he|he
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold,jv]⟩
      · exact ⟨_,_,he,by simp [fold],by simp [fold,jv]⟩
    split at e
    · rename_i eq; subst j
      rcases Bool.or_eq_true_iff.mp e with he|he
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold,jv]⟩
      · exact ⟨_,_,he,by simp [fold,iv],by simp [fold]⟩
    · exact ⟨_,_,e,by simp [fold,iv],by simp [fold,jv]⟩

theorem subset_fold {x} (hx : x ∈ support G) : fold u v x ∈ support (merge G u v) := by
  by_cases xv : x = v
  · subst x;exact mem_support.mpr ⟨a,by rw [fold,if_pos rfl];exact h.mark_a⟩
  by_cases xu : x = u
  · subst x;exact mem_support.mpr ⟨a,by simp [fold,xv,h.mark_a]⟩
  obtain ⟨y,xy⟩ := mem_support.mp hx
  have ne : fold u v x ≠ fold u v y := by
    by_cases e : y = v
    · simp [fold,xv,e,xu]
    have neq : x ≠ y := fun t => by rw [t,h.loop] at xy; contradiction
    simp [fold,xv,e,neq]
  exact mem_support.mpr ⟨_,(h.lift_edge xy).resolve_left ne⟩

theorem image_support : support (merge G u v) = (support G).image (fold u v) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,xy⟩ := mem_support.mp hx
    obtain ⟨i,j,e,p,_⟩ := h.pull_edge xy
    exact mem_image.mpr ⟨i,mem_support.mpr ⟨j,e⟩,p⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h.subset_fold hi

theorem merge_support : support (merge G u v) = (support G).erase v := by
  rw [h.image_support]
  ext x;rw [mem_image,mem_erase]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases iv : i = v
    · rw [fold,if_pos iv];exact ⟨h.distinct,mem_support.mpr ⟨_,h.edge⟩⟩
    · rw [fold,if_neg iv];exact ⟨iv,hi⟩
  · rintro ⟨xv,hx⟩
    exact ⟨x,hx,if_neg xv⟩

theorem merge_conn (hc : Linked G (support G)) :
    Linked (merge G u v) (support (merge G u v)) := by
  rw [h.image_support]
  exact hc.map (fun i j _ _ e => h.lift_edge e)

theorem merge_off {x y} (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    merge G u v x y = G x y := by
  by_cases e : x = y
  · simp [merge,e,h.loop]
  simp [merge,xv,yv,e,xu,yu]

end Contractible
end T22.Split.Layers

end


/-! How one admissible contraction changes the local adjacency data. -/
noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers.Contractible
variable {G : AdjTable} {u v a b i j : Vertex}
variable (h : Contractible G u v a b)
include h

theorem merged_row (iu : i ≠ u) (iv : i ≠ v) :
    hood (merge G u v) i = (hood G i).image (fold u v) := by
  ext j
  rw [hood_mem,mem_image]
  constructor
  · intro ij
    obtain ⟨x,y,e,hx,hy⟩ := h.pull_edge ij
    have eq : x = i := by
      by_cases t : x = v
      · rw [fold,if_pos t] at hx;exact False.elim (iu hx.symm)
      · rwa [fold,if_neg t] at hx
    exact ⟨y,hood_mem.mpr (eq ▸ e),hy⟩
  · rintro ⟨y,hy,rfl⟩
    have l := h.lift_edge (hood_mem.mp hy)
    rw [show fold u v i = i from if_neg iv] at l
    have ne : i ≠ fold u v y := by
      by_cases yv : y = v
      · rw [fold,if_pos yv];exact iu
      · rw [fold,if_neg yv]
        exact fun e => by
          have t := hood_mem.mp hy;rw [e,h.loop] at t; contradiction
    exact l.resolve_left ne

theorem merged_head :
    hood (merge G u v) u = (hood G u).erase v ∪ (hood G v).erase u := by
  ext i
  rw [hood_mem,h.merged_neighbor,mem_union,mem_erase,mem_erase,hood_mem,hood_mem]
  by_cases e : i = u
  · simp [e,h.loop]
  by_cases t : i = v
  · simp [t,h.loop]
  simp [e,t]

theorem intersection : (hood G u).erase v ∩ (hood G v).erase u = {a,b} := by
  ext i
  simp only [mem_inter,mem_erase,hood_mem,mem_insert,mem_singleton]
  exact ⟨fun e => (h.common i).mp ⟨e.1.2,e.2.2⟩,
    fun e => let ⟨iu,iv,ui,vi⟩ := h.marker e; ⟨⟨iv,ui⟩,⟨iu,vi⟩⟩⟩

theorem merge_link (m : Mesh G) (i : Vertex) :
    Linked (merge G u v) (hood (merge G u v) i) := by
  by_cases iv : i = v
  · subst i
    intro _ _ x hx
    have t := hood_mem.mp hx
    simp [merge] at t
  by_cases iu : i = u
  · subst i
    have hv := m.erase_linked (m.link u) (fun _ e => m.link_reg e) (hood_mem.mpr h.edge)
    have hu := m.erase_linked (m.link v) (fun _ e => m.link_reg e) (hood_mem.mpr (m.rev h.edge))
    rw [h.merged_head]
    have lift {S : Finset Vertex} (hs : Linked G S) (su : u ∉ S) (sv : v ∉ S) :
        Linked (merge G u v) S :=
      fun P c => hs P (fun x y hx hy e => c x y hx hy
        ((h.merge_off (fun eq => su (eq ▸ hx)) (fun eq => sv (eq ▸ hx))
          (fun eq => su (eq ▸ hy)) (fun eq => sv (eq ▸ hy))).trans e))
    exact Linked.union (lift hv (by simp [m.loop]) (notMem_erase _ _))
      (lift hu (notMem_erase _ _) (by simp [m.loop])) (by rw [h.intersection];simp)
  rw [h.merged_row iu iv]
  exact (m.link i).map (fun _ _ _ _ e => h.lift_edge e)

theorem head_size : (hood (merge G u v) u).card + 4 =
    (hood G u).card + (hood G v).card := by
  rw [h.merged_head]
  have eq := card_union_add_card_inter ((hood G u).erase v) ((hood G v).erase u)
  rw [h.intersection,card_pair h.ab] at eq
  have hu := card_erase_add_one (hood_mem.mpr h.edge)
  have hv := card_erase_add_one (hood_mem.mpr ((h.sym _ _).trans h.edge))
  omega

omit h in
theorem card_fold (S : Finset Vertex) (u v : Vertex) (ne : u ≠ v) :
    (S.image (fold u v)).card + (if u ∈ S ∧ v ∈ S then 1 else 0) = S.card := by
  by_cases hv : v ∈ S
  · have e : S.image (fold u v) = insert u (S.erase v) := by
      ext i; rw [mem_image,mem_insert,mem_erase]
      constructor
      · rintro ⟨j,hj,rfl⟩
        by_cases jv : j = v
        · exact Or.inl (if_pos jv)
        exact Or.inr (by rw [fold,if_neg jv];exact ⟨jv,hj⟩)
      · rintro (rfl|⟨iv,hi⟩)
        · exact ⟨v,hv,if_pos rfl⟩
        · exact ⟨i,hi,if_neg iv⟩
    rw [e]
    by_cases hu : u ∈ S
    · rw [insert_eq_of_mem (mem_erase.mpr ⟨ne,hu⟩),if_pos ⟨hu,hv⟩]
      exact card_erase_add_one hv
    rw [card_insert_of_notMem (by simp [hu]),if_neg (fun e => hu e.1),add_zero]
    exact card_erase_add_one hv
  · have e : S.image (fold u v) = S := by
      ext i
      simp only [mem_image]
      exact ⟨fun ⟨x,hx,eq⟩ => by
        have xv : x ≠ v := fun e => hv (e ▸ hx)
        rw [fold,if_neg xv] at eq;exact eq ▸ hx,
        fun hi => ⟨i,hi,if_neg (fun (e : i = v) => hv (e ▸ hi))⟩⟩
    simp [e,hv]

theorem row_size (iu : i ≠ u) (iv : i ≠ v) :
    (hood (merge G u v) i).card + (if i = a ∨ i = b then 1 else 0) = (hood G i).card := by
  rw [h.merged_row iu iv]
  simpa only [hood_mem,h.sym i u,h.sym i v,h.common] using card_fold (hood G i) u v h.distinct

end T22.Split.Layers.Contractible

end


/-! Incidence is preserved by contraction away from the new vertex. -/
noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers.Contractible
variable {G : AdjTable} {u v a b i j : Vertex}
variable (h : Contractible G u v a b)
include h

theorem no_conflict (ij : G i j = true) (iv : i ≠ v) (ju : j ≠ u)
    (ui : G u i = true) (vj : G v j = true) :
    G v i = true ∨ G u j = true := by
  by_cases vi : G v i = true
  · exact Or.inl vi
  exact Or.inr (Bool.eq_true_of_not_eq_false
    (fun e => Bool.false_ne_true ((h.square i j iv ju ui (Bool.eq_false_iff.mpr vi) e vj).symm.trans ij)))

theorem both_forbidden (ij : G i j = true)
    (ui : G u i = true) (vi : G v i = true)
    (uj : G u j = true) (vj : G v j = true) : False := by
  have ji := (h.sym _ _).trans ij
  rcases (h.common _).mp ⟨ui,vi⟩ with rfl|rfl <;>
    rcases (h.common _).mp ⟨uj,vj⟩ with rfl|rfl <;>
    first | exact Bool.false_ne_true (h.nonedge.symm.trans ij)
          | exact Bool.false_ne_true (h.nonedge.symm.trans ji)
          | exact Bool.false_ne_true ((h.loop _).symm.trans ij)

theorem old_both (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (ij : G i j = true) :
    hood (merge G u v) i ∩ hood (merge G u v) j =
      (hood G i ∩ hood G j).image (fold u v) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ix,jx⟩ := mem_inter.mp hx
    rw [hood_mem,h.merged_sym] at ix jx
    by_cases xu : x = u
    · subst x
      obtain ⟨_,_,ei⟩ := h.merged_neighbor.mp ix
      obtain ⟨_,_,ej⟩ := h.merged_neighbor.mp jx
      have both : G u i = true ∧ G u j = true ∨ G v i = true ∧ G v j = true := by
        rcases ei with ui|vi <;> rcases ej with uj|vj
        · exact Or.inl ⟨ui,uj⟩
        · exact (h.no_conflict ij iv ju ui vj).elim
            (fun vi => Or.inr ⟨vi,vj⟩) (fun uj => Or.inl ⟨ui,uj⟩)
        · exact (h.no_conflict ((h.sym _ _).trans ij) jv iu uj vi).elim
            (fun vj => Or.inr ⟨vi,vj⟩) (fun ui => Or.inl ⟨ui,uj⟩)
        · exact Or.inr ⟨vi,vj⟩
      rcases both with ⟨ui,uj⟩|⟨vi,vj⟩
      · exact mem_image.mpr ⟨u,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans ui),
          hood_mem.mpr ((h.sym _ _).trans uj)⟩,if_neg h.distinct⟩
      · exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans vi),
          hood_mem.mpr ((h.sym _ _).trans vj)⟩,if_pos rfl⟩
    have xv : x ≠ v := fun e => merged_deleted (mem_support.mpr ⟨i,e ▸ ix⟩)
    rw [h.merge_off xu xv iu iv] at ix
    rw [h.merge_off xu xv ju jv] at jx
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hood_mem.mpr ((h.sym _ _).trans ix),
      hood_mem.mpr ((h.sym _ _).trans jx)⟩,if_neg xv⟩
  · rw [h.merged_row iu iv,h.merged_row ju jv]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
      mem_image_of_mem _ (mem_inter.mp hx).2⟩

theorem old_count (m : Mesh G) (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (ij : G i j = true) :
    (hood (merge G u v) i ∩ hood (merge G u v) j).card = 2 := by
  have ne : ¬(u ∈ hood G i ∩ hood G j ∧ v ∈ hood G i ∩ hood G j) := by
    simp only [mem_inter,hood_mem]
    exact fun e => h.both_forbidden ij (m.rev e.1.1) (m.rev e.2.1) (m.rev e.1.2) (m.rev e.2.2)
  have ht := card_fold (hood G i ∩ hood G j) u v h.distinct
  rw [if_neg ne,add_zero,m.adj _ _ ij] at ht
  rw [h.old_both iu iv ju jv ij,ht]
end T22.Split.Layers.Contractible

end


/-! The link of the merged vertex is obtained by joining two paths
    at their two common endpoints. -/
noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers.Contractible
variable {G : AdjTable} {u v a b i : Vertex}
variable (h : Contractible G u v a b)
include h

theorem neighbor_split (iu : i ≠ u) (iv : i ≠ v) :
    hood (merge G u v) u ∩ hood (merge G u v) i =
      ((hood G u ∩ hood G i).erase v) ∪ ((hood G v ∩ hood G i).erase u) := by
  ext j
  by_cases ju : j = u
  · simp [ju,h.loop,merge]
  by_cases jv : j = v
  · simp [jv,h.loop,merge]
  rw [mem_inter,hood_mem,hood_mem,h.merge_off iu iv ju jv,h.merged_neighbor]
  simp [ju,jv,or_and_right]

theorem adjacent_count (m : Mesh G) (e : merge G u v u i = true) :
    (hood (merge G u v) u ∩ hood (merge G u v) i).card = 2 := by
  obtain ⟨iu,iv,or⟩ := h.merged_neighbor.mp e
  rw [h.neighbor_split iu iv]
  by_cases both : G u i = true ∧ G v i = true
  · have left := card_erase_add_one (mem_inter.mpr
      ⟨hood_mem.mpr h.edge,hood_mem.mpr (m.rev both.2)⟩)
    have right := card_erase_add_one (mem_inter.mpr
      ⟨hood_mem.mpr (m.rev h.edge),hood_mem.mpr (m.rev both.1)⟩)
    rw [m.adj _ _ both.1] at left
    rw [m.adj _ _ both.2] at right
    have dis : Disjoint ((hood G u ∩ hood G i).erase v) ((hood G v ∩ hood G i).erase u) := by
      rw [disjoint_left]
      intro j hj hk
      simp only [mem_erase,mem_inter,hood_mem] at hj hk
      exact h.both_forbidden hj.2.2 both.1 both.2 hj.2.1 hk.2.1
    rw [card_union_of_disjoint dis]; omega
  rcases or with ui|vi
  · have sub : (hood G v ∩ hood G i).erase u ⊆ (hood G u ∩ hood G i).erase v := by
      intro j hj
      simp only [mem_erase,mem_inter,hood_mem] at hj ⊢
      have uj := (h.no_conflict hj.2.2 iv hj.1 ui hj.2.1).resolve_left (fun vi => both ⟨ui,vi⟩)
      exact ⟨(m.distinct hj.2.1).symm,uj,hj.2.2⟩
    have ne : v ∉ hood G u ∩ hood G i := fun t => both ⟨ui,m.rev (hood_mem.mp (mem_inter.mp t).2)⟩
    rw [union_eq_left.mpr sub,erase_eq_of_notMem ne,m.adj _ _ ui]
  · have sub : (hood G u ∩ hood G i).erase v ⊆ (hood G v ∩ hood G i).erase u := by
      intro j hj
      simp only [mem_erase,mem_inter,hood_mem] at hj ⊢
      have vj := (h.no_conflict (m.rev hj.2.2) hj.1 iu hj.2.1 vi).resolve_right (fun ui => both ⟨ui,vi⟩)
      exact ⟨(m.distinct hj.2.1).symm,vj,hj.2.2⟩
    have ne : u ∉ hood G v ∩ hood G i := fun t => both ⟨m.rev (hood_mem.mp (mem_inter.mp t).2),vi⟩
    rw [union_eq_right.mpr sub,erase_eq_of_notMem ne,m.adj _ _ vi]

theorem merge_adj (m : Mesh G) (i j) (ij : merge G u v i j = true) :
    (hood (merge G u v) i ∩ hood (merge G u v) j).card = 2 := by
  by_cases iu : i = u
  · subst i; exact h.adjacent_count m ij
  by_cases ju : j = u
  · subst j; rw [inter_comm];exact h.adjacent_count m ((h.merged_sym _ _).trans ij)
  have iv : i ≠ v := fun e => merged_deleted (mem_support.mpr ⟨j,e ▸ ij⟩)
  have jv : j ≠ v := fun e => merged_deleted (mem_support.mpr ⟨i,e ▸ (h.merged_sym _ _).trans ij⟩)
  exact h.old_count m iu iv ju jv ((h.merge_off iu iv ju jv).symm.trans ij)

end T22.Split.Layers.Contractible

end


noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers.Contractible
variable {G : AdjTable} {u v a b i : Vertex}
variable (h : Contractible G u v a b)
include h

theorem common_degree (m : Mesh G) (ui : G u i = true) (vi : G v i = true) :
    5 ≤ (hood G i).card := by
  have uv := h.distinct
  have left : ∃ x, x ≠ v ∧ G u x = true ∧ G i x = true := by
    have ht := card_erase_add_one (mem_inter.mpr ⟨hood_mem.mpr h.edge,hood_mem.mpr (m.rev vi)⟩)
    rw [m.adj _ _ ui] at ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((hood G u ∩ hood G i).erase v).card by omega)
    exact ⟨x,by simpa only [mem_erase,mem_inter,hood_mem] using hx⟩
  have right : ∃ y, y ≠ u ∧ G v y = true ∧ G i y = true := by
    have ht := card_erase_add_one (mem_inter.mpr ⟨hood_mem.mpr (m.rev h.edge),hood_mem.mpr (m.rev ui)⟩)
    rw [m.adj _ _ vi] at ht
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((hood G v ∩ hood G i).erase u).card by omega)
    exact ⟨y,by simpa only [mem_erase,mem_inter,hood_mem] using hy⟩
  obtain ⟨x,xv,ux,ix⟩ := left
  obtain ⟨y,yu,vy,iy⟩ := right
  have vx : G v x = false := Bool.eq_false_iff.mpr fun e => h.both_forbidden ix ui vi ux e
  have uy : G u y = false := Bool.eq_false_iff.mpr fun e => h.both_forbidden iy ui vi e vy
  have xy := h.square x y xv yu ux vx uy vy
  have xr : x ≠ y := fun e => Bool.false_ne_true (uy.symm.trans (e ▸ ux))
  have hx : (hood G x ∩ hood G i).card = 2 := m.adj _ _ (m.rev ix)
  have sub : ({u,v,x,y} : Finset Vertex) ⊆ hood G i := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rw [hood_mem]
    rcases hz with e|e|e|e
    · exact e.symm ▸ m.rev ui
    · exact e.symm ▸ m.rev vi
    · exact e.symm ▸ ix
    · exact e.symm ▸ iy
  have cs : ({u,v,x,y} : Finset Vertex).card = 4 := by
    simp [uv,m.distinct ux,yu.symm,xv.symm,m.distinct vy,xr]
  by_contra bad
  have eq : ({u,v,x,y} : Finset Vertex) = hood G i :=
    eq_of_subset_of_card_le sub (by omega)
  have one : hood G x ∩ hood G i ⊆ {u} := by
    intro z hz
    rw [← eq,mem_inter,hood_mem,mem_insert,mem_insert,mem_insert,mem_singleton] at hz
    rw [mem_singleton]
    have e := hz.1
    rcases hz.2 with p|p|p|p
    · exact p
    · rw [p,m.sym,vx] at e;contradiction
    · rw [p,m.loop] at e;contradiction
    · rw [p,xy] at e;contradiction
  have := card_le_card one
  rw [card_singleton] at this
  omega

theorem merge_mesh (m : Mesh G) : Mesh (merge G u v) := by
  refine ⟨h.merged_sym,fun i => by simp [merge],?_,h.merge_adj m,h.merge_link m⟩
  intro i hi
  rw [h.merge_support,mem_erase] at hi
  by_cases iu : i = u
  · subst i
    have := h.head_size
    have hu := m.min u (m.vertex h.edge)
    have hv := m.min v (m.vertex (m.rev h.edge))
    omega
  have he := h.row_size iu hi.1
  split at he
  · rename_i mark
    have hm := (h.common i).mpr mark
    have := h.common_degree m hm.1 hm.2
    omega
  · rw [add_zero] at he
    rw [he]; exact m.min i hi.2


theorem weight (hw : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    (∑ i ∈ support (merge G u v), (hood (merge G u v) i).card) + 12 =
      6 * (support (merge G u v)).card := by
  have vs := mem_support.mpr ⟨_,(h.sym _ _).trans h.edge⟩
  have us := mem_erase.mpr ⟨h.distinct,mem_support.mpr ⟨_,h.edge⟩⟩
  let S := ((support G).erase v).erase u
  let f := fun i => (hood G i).card
  let k := fun i => (hood (merge G u v) i).card
  have mem (i) (e : i = a ∨ i = b) : i ∈ S :=
    let ⟨iu,iv,ui,_⟩ := h.marker e
    mem_erase.mpr ⟨iu,mem_erase.mpr ⟨iv,mem_support.mpr ⟨_,(h.sym _ _).trans ui⟩⟩⟩
  have cnt (i) (hi : i ∈ S) : k i + ((if i = a then 1 else 0) + (if i = b then 1 else 0)) = f i := by
    have ht := h.row_size (mem_erase.mp hi).1 (mem_erase.mp (mem_erase.mp hi).2).1
    by_cases ia : i = a
    · simpa [f,k,ia,h.ab] using ht
    · simpa [f,k,ia] using ht
  have eq := sum_congr (s₁ := S) rfl cnt
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (mem a (Or.inl rfl)),if_pos (mem b (Or.inr rfl))] at eq
  have e₁ : (∑ i ∈ S, f i) + f u = ∑ i ∈ (support G).erase v, f i := sum_erase_add _ f us
  have e₂ : (∑ i ∈ (support G).erase v, f i) + f v = ∑ i ∈ support G, f i := sum_erase_add _ f vs
  have e₃ : (∑ i ∈ S, k i) + k u = ∑ i ∈ (support G).erase v, k i := sum_erase_add _ k us
  have e₄ : k u + 4 = f u + f v := h.head_size
  have len := card_erase_add_one vs
  rw [h.merge_support]
  change (∑ i ∈ (support G).erase v, k i) + 12 = _
  change (∑ i ∈ support G, f i) + 12 = _ at hw
  change S.sum k + (1 + 1) = S.sum f at eq
  rw [← e₂,← e₁,← len] at hw
  rw [← e₃]
  change ((S.sum k + k u) + 12) = _
  change ((S.sum f + f u) + f v) + 12 = _ at hw
  omega

end T22.Split.Layers.Contractible


end
