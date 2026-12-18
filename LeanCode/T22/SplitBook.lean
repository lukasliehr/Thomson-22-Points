import T22.SplitBetter

/-! Minimum-priority contractions survive exchanges of the detached
endpoints, reversal of cyclic order and arbitrary relabelling. -/
noncomputable section
open Finset T22.Rank.Labels
namespace T22.Split.Layers

variable {G H : AdjTable} {x y a b u v c d : Vertex} {p : Equiv.Perm Vertex}

theorem Best.swap (h : Best G x y) : Best G y x :=
  fun a b e u v c d hg t =>
    have e' : Corners G x y a b := ⟨e.1,e.2.2.1,e.2.1,e.2.2.2.2,e.2.2.2.1⟩
    have cost : rank G y x a b = rank G x y a b :=
      by rw [rank,rank,priority,priority,min_comm (hood G y).card,max_comm (hood G y).card]
    cost.trans_le (h a b e' u v c d hg t)

theorem degree_rename (ep : ∀ i j, H i j = G (p i) (p j)) (i : Vertex) :
    (hood H i).card = (hood G (p i)).card :=
  card_bij (fun j _ => p j)
    (fun j hj => hood_mem.mpr ((ep i j).symm.trans (hood_mem.mp hj)))
    (fun _ _ _ _ e => p.injective e)
    (fun j hj => ⟨p.symm j,hood_mem.mpr ((ep _ _).trans (by simpa using hood_mem.mp hj)),
        p.apply_symm_apply _⟩)

theorem transfer_good (ep : ∀ i j, H i j = G (p i) (p j)) (h : Mesh.Good H x y) :
    Mesh.Good G (p x) (p y) :=
  ⟨(ep x y).symm.trans h.1, fun i j iv ju =>
    by simpa only [ep,p.apply_symm_apply] using (h.2 (p.symm i) (p.symm j)
      (fun e => iv ((p.apply_symm_apply i).symm.trans (congrArg p e)))
      (fun e => ju ((p.apply_symm_apply j).symm.trans (congrArg p e))))⟩

theorem transfer_corners (ep : ∀ i j, H i j = G (p i) (p j)) (r : Corners H x y a b) :
    Corners G (p x) (p y) (p a) (p b) :=
  ⟨p.injective.ne r.1,(ep x a).symm.trans r.2.1,(ep y a).symm.trans r.2.2.1,
    (ep x b).symm.trans r.2.2.2.1,(ep y b).symm.trans r.2.2.2.2⟩

theorem Best.move (ep : ∀ i j, H i j = G (p i) (p j)) (h : Best G (p x) (p y)) : Best H x y :=
  fun a b z u v c d g t => by simpa only [rank,degree_rename ep] using (
    h _ _ (transfer_corners ep z) _ _ _ _ (transfer_good ep g) (transfer_corners ep t))

inductive Preferred : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) : Preferred 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b) (selected : Best H u v)
      (size : (support (merge H u v)).card = n)
      (prev : Preferred n (merge H u v)) : Preferred (n+1) H

theorem Preferred.stack {n : ℕ} (h : Preferred n G) : Stack n G := by
  induction h with
  | oct a => exact .oct a
  | contract e _ size _ ih => exact .contract e size ih

end T22.Split.Layers
