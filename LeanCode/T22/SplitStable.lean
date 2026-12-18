import T22.SplitRectPage

/-! A local contraction witness can serve many candidate subdivisions.
It reads the two original adjacency rows, and only requires absence of
edges between the two exclusive sets. New edges all touch the added
vertex. Deleting an old edge outside the two rows is harmless. -/
noncomputable section
namespace T22.Split.Sharing
open Layers Stars Finset T22.Rank.Labels

def Stable (G : AdjTable) (x y c d : Vertex) :=
  Mesh.Good G x y ∧ Corners G x y c d ∧ (hood G x).card = 4

variable {q n : ℕ} {x y i j a b c d : Vertex}

theorem distinct (h : edge q i j = true) : i ≠ j :=
  fun e => by rw [e] at h;simp [edge] at h

theorem away (free : Vacant q n) (e : edge q i j = true) : i ≠ vertex n ∧ j ≠ vertex n :=
  ⟨fun h => Bool.false_ne_true ((free j).symm.trans ((edge_sym q _ _).trans (h ▸ e))),
    fun h => Bool.false_ne_true ((free i).symm.trans (h ▸ e))⟩

theorem away_val (free : Vacant q n) (hn : n < 22) (e : edge q i j = true) :
    i.val ≠ n ∧ j.val ≠ n :=
  have v : (vertex n).val = n := Nat.mod_eq_of_lt hn
  ⟨fun t => (away free e).1 (Fin.ext (t.trans v.symm)),
   fun t => (away free e).2 (Fin.ext (t.trans v.symm))⟩

theorem keep (free : Vacant q n) (hn : n < 22) (xy : edge q x y = true)
    (hidden : rim (edge q) i j x = false) :
    Layers.star (edge q) n i j x = edge q x := by
  have xv := (away_val free hn xy).1
  have xi : x ≠ i := fun e => by simp [rim,e] at hidden
  have xj : x ≠ j := fun e => by simp [rim,e] at hidden
  funext z
  by_cases v : z.val=n
  · have ez : z=vertex n := Fin.ext (v.trans (Nat.mod_eq_of_lt hn).symm)
    have z0 : edge q x z = false := ez.symm ▸ free x
    simp [Layers.star,xv,v,hidden,z0]
  · simp [Layers.star,xv,v,xi,xj]

theorem survives (free : Vacant q n) (hn : n < 22)
    (h : Stable (edge q) x y c d)
    (hx : rim (edge q) i j x = false) (hy : rim (edge q) i j y = false) :
    Stable (Layers.star (edge q) n i j) x y c d := by
  have rx := keep free hn h.1.1 hx
  have ry := keep free hn ((edge_sym q _ _).trans h.1.1) hy
  unfold Stable Mesh.Good
  rw [rx,ry]
  refine ⟨⟨h.1.1,fun u v uy vx xu yu xv yv => ?_⟩,?_,?_⟩
  · have uv := h.1.2 u v uy vx xu yu xv yv
    simp [Layers.star,uv,(away_val free hn xu).2,(away_val free hn yv).2]
  · simpa only [Corners,rx,ry] using h.2.1
  · simpa only [hood,rx] using h.2.2

theorem preserve_pivot (free : Vacant q n) (hn : n < 22) (ij : edge q i j = true) :
    (hood (edge q) i).card ≤ (hood (Layers.star (edge q) n i j) i).card := by
  apply card_le_card_of_injOn (Equiv.swap j (vertex n))
  · intro z hz
    have iz := hood_mem.mp hz
    have hi := (away_val free hn ij).1
    apply hood_mem.mpr
    by_cases eq : z=j
    · rw [eq,Equiv.swap_apply_left]
      simp [Layers.star,hi,show (vertex n).val=n from Nat.mod_eq_of_lt hn,rim]
    · rw [Equiv.swap_apply_of_ne_of_ne eq (away free iz).2]
      simp [Layers.star,hi,(away_val free hn iz).2,iz,eq,distinct ij]
  · exact (Equiv.swap j (vertex n)).injective.injOn

theorem support_four (free : Vacant q n) (hn : n < 22) (ij : edge q i j = true)
    (h : Corners (edge q) i j a b) :
    let H := Layers.star (edge q) n i j
    Corners H i (vertex n) a b ∧ 4 ≤ (hood H (vertex n)).card := by
  let H := Layers.star (edge q) n i j
  have fresh : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have mark (v : Vertex) (iv : edge q i v = true) (jv : edge q j v = true) :
      H i v = true ∧ H (vertex n) v = true := by
    simp [H,Layers.star,fresh,rim,(away_val free hn iv).1,(away_val free hn iv).2,
      (distinct jv).symm,distinct ij,iv,jv]
  have ma := mark a h.2.1 h.2.2.1
  have mb := mark b h.2.2.2.1 h.2.2.2.2
  have sub : ({i,j,a,b} : Finset Vertex) ⊆ hood H (vertex n) := by
    simp only [insert_subset_iff,singleton_subset_iff,hood_mem,ma.2,mb.2]
    simp [H,Layers.star,fresh,rim]
  refine ⟨⟨h.1,ma.1,ma.2,mb.1,mb.2⟩,?_⟩
  simpa [distinct ij,distinct h.2.1,distinct h.2.2.1,distinct h.2.2.2.1,
    distinct h.2.2.2.2,h.1] using card_le_card sub

theorem blocks (free : Vacant q n) (hn : n < 22) (ij : edge q i j = true)
    (corn : Corners (edge q) i j a b) (h : Stable (edge q) x y c d)
    (hx : rim (edge q) i j x = false) (hy : rim (edge q) i j y = false)
    (low : (hood (edge q) y).card < (hood (edge q) i).card)
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) :
    ¬ Best (Layers.star (edge q) n i j) i (vertex n) := by
  let H := Layers.star (edge q) n i j
  have good := survives free hn h hx hy
  have d0 := preserve_pivot free hn ij
  have pr := support_four free hn ij corn
  have small : (hood H y).card < (hood H i).card := by
    have e : (hood H y).card = (hood (edge q) y).card := by
      simp only [hood,H,keep free hn ((edge_sym q _ _).trans h.1.1) hy]
    exact e.trans_lt (low.trans_le d0)
  intro best
  have blocked := best a b pr.1 x y c d good.1 good.2.1
  have four := good.2.2
  have added := pr.2
  have C := cap.1 c
  have D := cap.1 d
  unfold rank priority at blocked
  unfold H at small
  omega

end T22.Split.Sharing
#print axioms T22.Split.Sharing.blocks
