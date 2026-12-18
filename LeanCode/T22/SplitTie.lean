import T22.SplitFan

/-! A parent-local test for ties in the two endpoint degrees.
The degrees of the two common neighbors need not be unchanged, but
each of the two proposed markers receives precisely one additional
neighbor. Strict inequality must hold for every eligible pair of markers. -/
noncomputable section
namespace T22.Split.Layers
open Finset T22.Rank.Labels
open scoped Classical

def newVal (G : AdjTable) (a b c : Vertex) :=
  (hood G c).card + if c = a ∨ c = b then 1 else 0

def Wins (G : AdjTable) (i c d : Vertex) :=
  ∀ a b, a ≠ b → G i a = true → G i b = true → G a b = false →
    priority 4 (hood G i).card (newVal G a b c) (newVal G a b d) <
    priority 4 (hood G i).card ((hood G a).card + 1) ((hood G b).card + 1)

def EqualEnds (G : AdjTable) (i : Vertex) :=
  ∃ x y c d, Mesh.Good G x y ∧ Corners G x y c d ∧
    x ≠ i ∧ y ≠ i ∧ G i x = false ∧ G i y = false ∧
    (hood G x).card = 4 ∧ (hood G y).card = (hood G i).card ∧ Wins G i c d

variable {G H : AdjTable} {x y i j a b c d : Vertex}

theorem Wins.move {p : Equiv.Perm Vertex} (ep : ∀ i j, G i j = H (p i) (p j)) (h : Wins G i c d) :
    Wins H (p i) (p c) (p d) :=
  fun a b ab ia ib e =>
    have w := h (p.symm a) (p.symm b) (p.symm.injective.ne ab)
      ((ep _ _).trans (by simpa only [p.apply_symm_apply] using ia))
      ((ep _ _).trans (by simpa only [p.apply_symm_apply] using ib))
      ((ep _ _).trans (by simpa only [p.apply_symm_apply] using e))
    by simpa only [newVal,degree_rename ep,p.apply_symm_apply,Equiv.eq_symm_apply] using w

theorem EqualEnds.rename {p : Equiv.Perm Vertex} (ep : ∀ i j, G i j = H (p i) (p j))
    (h : EqualEnds G i) : EqualEnds H (p i) :=
  let ⟨x,y,a,b,g,c,xi,yi,ix,iy,dx,dy,w⟩ := h
  ⟨p x,p y,p a,p b,transfer_good ep g,transfer_corners ep c,p.injective.ne xi,p.injective.ne yi,
    (ep i x).symm.trans ix,(ep i y).symm.trans iy,(degree_rename ep x).symm.trans dx,
    ((degree_rename ep y).symm.trans dy).trans (degree_rename ep i),w.move ep⟩

theorem fixed_sum {u v w s r : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v)
    (hs : w + 4 = u + v) :
    priority 4 w s r ≤ priority u v s r :=
  by unfold priority;omega

namespace Contractible
variable (h : Contractible H i j a b)
include h

theorem common_val (eq : x = a ∨ x = b) :
    (hood H x).card = (hood (merge H i j) x).card + 1 :=
  let ⟨p,q,_⟩ := h.marker eq
  (h.row_size p q).symm.trans (by rw [if_pos eq])

theorem side_val (ux : merge H i j i x = false)
    (xc : merge H i j x c = true) : (hood H c).card = newVal (merge H i j) a b c :=
  have ci : c ≠ i := fun e => Bool.false_ne_true (ux.symm.trans
    ((h.merged_sym i x).trans (e ▸ xc)))
  have cj : c ≠ j := fun e => merged_deleted (H:=H) (u:=i) (v:=j)
    (mem_support.mpr ⟨x,(h.merged_sym j x).trans (e ▸ xc)⟩)
  (h.row_size ci cj).symm

theorem no_tie (best : Best H i j) : ¬ EqualEnds (merge H i j) i :=
  fun ⟨x,y,c,d,g,k,xu,yu,ux,uy,dx,dy,w⟩ =>
    have ⟨good,rx,ry⟩ := h.keep_good g xu yu ux uy
    have old : Corners H x y c d := by simpa only [Corners,rx,ry] using k
    have x4 : (hood H x).card = 4 := by simpa only [hood,rx] using dx
    have yl : (hood H y).card = (hood (merge H i j) i).card :=
      (show (hood H y).card = (hood (merge H i j) y).card by rw [hood,hood,ry]).trans dy
    have lo := best a b h.corners x y c d good old
    have ⟨p,q⟩ := h.pivot_degree
    have win := w a b h.ab h.mark_a h.mark_b h.marked_nonedge
    have cmp : rank H x y c d < rank H i j a b :=
      by
        rw [rank,rank,x4,yl,h.side_val ux k.2.1,h.side_val ux k.2.2.2.1,
          h.common_val (.inl rfl : a=a ∨ a=b),h.common_val (.inr rfl : b=a ∨ b=b)]
        exact win.trans_le (fixed_sum p q h.head_size)
    cmp.not_ge lo

end Contractible
end T22.Split.Layers
#print axioms T22.Split.Layers.Contractible.no_tie
