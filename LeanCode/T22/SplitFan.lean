import T22.SplitSkip

/-! A cheap prefilter for a whole family. Suppose an old contractible
edge has a valence-four endpoint and a second endpoint of lower degree
than the pivot. If both endpoints avoid the pivot and its neighbors,
this same edge remains strictly preferable after *any* split there.
The two neighbors shared by the old edge need not be fixed. -/
noncomputable section
open T22.Rank.Labels Finset
namespace T22.Split.Layers

def Shortcut (G : AdjTable) (i : Vertex) :=
  ∃ x y a b, Mesh.Good G x y ∧ Corners G x y a b ∧
    x ≠ i ∧ y ≠ i ∧ G i x = false ∧ G i y = false ∧
    (hood G x).card = 4 ∧ (hood G y).card < (hood G i).card

variable {G H : AdjTable} {x y a b u v i : Vertex}

theorem Shortcut.rename {p : Equiv.Perm Vertex}
    (ep : ∀ i j, G i j = H (p i) (p j)) (h : Shortcut G i) : Shortcut H (p i) :=
  let ⟨x,y,a,b,g,c,xi,yi,ix,iy,dx,dy⟩ := h
  ⟨p x,p y,p a,p b,transfer_good ep g,transfer_corners ep c,p.injective.ne xi,p.injective.ne yi,
   (ep i x).symm.trans ix,(ep i y).symm.trans iy,(degree_rename ep x).symm.trans dx,
   ((degree_rename ep y).symm.trans_lt dy).trans_eq (degree_rename ep i)⟩

namespace Contractible
variable (h : Contractible H u v a b)

include h

theorem pivot_degree : 4 ≤ (hood H u).card ∧ 4 ≤ (hood H v).card :=
  let ⟨s,sv,us,vs⟩ := h.left
  let ⟨t,tu,ut,vt⟩ := h.right
  have aa := h.marker (Or.inl rfl : a = a ∨ a = b)
  have bb := h.marker (Or.inr rfl : b = a ∨ b = b)
  have sa : s ≠ a := fun eq => Bool.false_ne_true (vs.symm.trans (eq.symm ▸ aa.2.2.2))
  have sb : s ≠ b := fun eq => Bool.false_ne_true (vs.symm.trans (eq.symm ▸ bb.2.2.2))
  have ta : t ≠ a := fun eq => Bool.false_ne_true (ut.symm.trans (eq.symm ▸ aa.2.2.1))
  have tb : t ≠ b := fun eq => Bool.false_ne_true (ut.symm.trans (eq.symm ▸ bb.2.2.1))
  have A : ({s,a,b,v} : Finset Vertex) ⊆ hood H u :=
    insert_subset (hood_mem.mpr us) (insert_subset (hood_mem.mpr aa.2.2.1)
      (insert_subset (hood_mem.mpr bb.2.2.1) (singleton_subset_iff.mpr (hood_mem.mpr h.edge))))
  have B : ({t,a,b,u} : Finset Vertex) ⊆ hood H v :=
    insert_subset (hood_mem.mpr vt) (insert_subset (hood_mem.mpr aa.2.2.2)
      (insert_subset (hood_mem.mpr bb.2.2.2)
        (singleton_subset_iff.mpr (hood_mem.mpr ((h.sym v u).trans h.edge)))))
  ⟨by simpa [sa,sb,sv,h.ab,aa.2.1,bb.2.1] using card_le_card A,
   by simpa [ta,tb,tu,h.ab,aa.1,bb.1] using card_le_card B⟩

theorem away_row (xu : x ≠ u) (xv : x ≠ v) (ux : merge H u v u x = false) :
    merge H u v x = H x :=
  have out : H u x = false ∧ H v x = false :=
    ⟨Bool.eq_false_iff.mpr fun t => Bool.false_ne_true
        (ux.symm.trans (h.merged_neighbor.mpr ⟨xu,xv,.inl t⟩)),
     Bool.eq_false_iff.mpr fun t => Bool.false_ne_true
        (ux.symm.trans (h.merged_neighbor.mpr ⟨xu,xv,.inr t⟩))⟩
  funext fun j =>
    if ju : j = u then by rw [ju,h.merged_sym,ux,h.sym x u,out.1]
    else if jv : j = v then by simp [merge,jv,h.sym x v,out.2]
    else h.merge_off xu xv ju jv

theorem keep_good (g : Mesh.Good (merge H u v) x y)
    (xu : x ≠ u) (yu : y ≠ u) (ux : merge H u v u x = false)
    (uy : merge H u v u y = false) :
    Mesh.Good H x y ∧ merge H u v x = H x ∧ merge H u v y = H y :=
  have xv : x ≠ v := fun e => merged_deleted (u:=u) (v:=v) (H:=H)
    (mem_support.mpr ⟨y,e ▸ g.1⟩)
  have yv : y ≠ v := fun e => merged_deleted (u:=u) (v:=v) (H:=H)
    (mem_support.mpr ⟨x,e ▸ ((h.merged_sym y x).trans g.1)⟩)
  have rx := h.away_row xu xv ux
  have ry := h.away_row yu yv uy
  have off {a j} (r : merge H u v a = H a) (z : merge H u v u a = false)
      (t : H a j = true) : j ≠ u ∧ j ≠ v :=
    have l : merge H u v a j = true := (congrFun r j).trans t
    ⟨fun e => Bool.false_ne_true (z.symm.trans ((h.merged_sym _ _).trans (e ▸ l))),
      fun e => merged_deleted (u:=u) (v:=v) (H:=H)
        (mem_support.mpr ⟨a,(h.merged_sym _ _).trans (e ▸ l)⟩)⟩
  ⟨⟨(congrFun rx y).symm.trans g.1,fun i j iy jx xi yi xj yj =>
    have a := off rx ux xi
    have b := off ry uy yj
    (h.merge_off a.1 a.2 b.1 b.2).symm.trans
      (g.2 i j iy jx ((congrFun rx _).trans xi) ((congrFun ry _).trans yi)
         ((congrFun rx _).trans xj) ((congrFun ry _).trans yj))⟩,rx,ry⟩

theorem no_shortcut (best : Best H u v) :
    ¬ Shortcut (merge H u v) u :=
  fun ⟨x,y,c,d,g,k,xu,yu,ux,uy,dx,dy⟩ =>
    have ⟨good,rx,ry⟩ := h.keep_good g xu yu ux uy
    have old : Corners H x y c d :=
      by simpa only [Corners,rx,ry] using k
    have x4 : (hood H x).card = 4 := by simpa only [hood,rx] using dx
    have yl : (hood H y).card < (hood (merge H u v) u).card :=
      (show (hood H y).card = (hood (merge H u v) y).card by rw [hood,hood,ry]) ▸ dy
    have lo := best _ _ h.corners _ _ _ _ good old
    have top (i) : (hood H i).card ≤ 22 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have ht := h.head_size
    have ⟨hu,hv⟩ := h.pivot_degree
    by
      simp only [rank,priority,x4] at lo
      have h1 := top c
      have h2 := top d
      have h3 := top y
      omega

end Contractible
end T22.Split.Layers
