import T22.FaceMapSize
import T22.FaceMapCounts

/-!
# A15 and the combinatorial part of A16

A rotation map records the drawing on each component. A fan supplies
signed incidences. A facial-triangle hypothesis fixes the choice of the
small side of each graph triangle. The numerical C07 inputs consist of
two pole bounds and four weighted affine inequalities.
-/

noncomputable section
open Finset T22.DrawingCounts
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F}

theorem Contacts.corner_turn (h : Contacts Y M) {i j k : Label} (t : Triangle M i j k) :
    h.atlas.turn i j = k :=
  (h.tri t).a.next

theorem Contacts.edge_common (h : Contacts Y M) (hf : Facial Y M) : EdgeCommon Y :=
  fun i j hij =>
    have sub : neighbors Y i ∩ neighbors Y j ⊆ {h.atlas.turn i j, h.atlas.turn j i} :=
      fun k hk =>
        have sides := mem_inter.mp hk
        have tri := hf i j k hij sides.2 (h.reverse sides.1)
        tri.elim
          (fun t => mem_insert.mpr (Or.inl (h.corner_turn t).symm))
          (fun t => mem_insert.mpr (Or.inr (mem_singleton.mpr (h.corner_turn t.turn).symm)))
    (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

structure Completed (h : Contacts Y M) (T : Atlas) (d : ℕ) : Prop where
  sphere : T.Sphere
  triangles : T.Pure
  insertions : d ≤ 6
  edges : d + Fintype.card E = 60
  path : T.Reverse h.atlas d
  darts : ∑ i, T.degree i = 120

theorem Contacts.structural (h : Contacts Y M) (K : Fan M) (fac : Facial Y M)
    (hp : PoleTests Y) (hu : energy Y ≤ 185.28753615)
    (hc : CountSums (stats h (valid_degrees hp hu) K)) :
    Reduced (stats h (valid_degrees hp hu) K) ∧
    (∀ i j, Reach Y i j) ∧
    (∀ f, (boundary M f).card = 3 ∨ (boundary M f).card = 4) ∧
    (∀ f, Set.InjOn M.src ↑(boundary M f)) ∧
    numFaces M 4 + Fintype.card E = 60 ∧
    ∃ T d, Completed h T d :=
  have hd := valid_degrees hp hu
  have hr := DrawingCounts.reduce hd _ hu hc (h.edge_common fac)
  have ⟨T,n,hs,ht,hn,he,path⟩ := h.completed hd K hr fac
  ⟨hr, reduced_connected h hd K hr, small_faces h hd K hr,
    fun f => h.simple_boundary hd ((small_faces h hd K hr f).elim
      (fun e => e.le.trans (by decide)) (fun e => e.le)),
    quad_count h hd K hr,
    T,n,hs,ht,hn,he,path,h.root_degree_sum hd K hr fac path ht hs⟩

end T22.Drawing
