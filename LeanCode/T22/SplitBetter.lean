import T22.SplitLinked

/-! A strictly better **other** contraction suffices to skip an inverse split.
There is no choice of orientation when comparing the four degrees. Ties
survive. The representative on which a better edge is found can differ
from the one used to build the contraction stack. -/
noncomputable section
open Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers
variable {G H : AdjTable} {x y a b u v c d : Vertex}

def priority (i j k l : ℕ) :=
  ((min i j * 32 + max i j) * 32 + min k l) * 32 + max k l

def rank (G : AdjTable) (x y a b : Vertex) :=
  priority (hood G x).card (hood G y).card (hood G a).card (hood G b).card

def Corners (G : AdjTable) (x y a b : Vertex) : Prop :=
  a ≠ b ∧ G x a = true ∧ G y a = true ∧ G x b = true ∧ G y b = true

def Best (G : AdjTable) (x y : Vertex) : Prop :=
  ∀ a b, Corners G x y a b →
    ∀ u v c d, Mesh.Good G u v → Corners G u v c d →
      rank G x y a b ≤ rank G u v c d

theorem Contractible.corners (h : Contractible G x y a b) : Corners G x y a b :=
  ⟨h.ab, ((h.common a).mpr (.inl rfl)).1, ((h.common a).mpr (.inl rfl)).2,
    ((h.common b).mpr (.inr rfl)).1, ((h.common b).mpr (.inr rfl)).2⟩

theorem Contractible.same_cost (h : Contractible G x y a b) (e : Corners G x y c d) :
    rank G x y a b = rank G x y c d :=
  have hc := (h.common c).mp ⟨e.2.1,e.2.2.1⟩
  have hd := (h.common d).mp e.2.2.2
  have rev : rank G x y a b = rank G x y b a :=
    by rw [rank,rank,priority,priority,min_comm (hood G a).card,max_comm (hood G a).card]
  hc.elim
    (fun ca => hd.elim (fun da => (e.1 (ca.trans da.symm)).elim)
      (fun db => by rw [ca,db]))
    (fun cb => hd.elim (fun da => by rw [cb,da];exact rev)
      (fun db => (e.1 (cb.trans db.symm)).elim))

theorem Mesh.minimal (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v a b, Contractible G u v a b ∧ Best G u v :=
  let score := fun p : Vertex × Vertex × Vertex × Vertex => rank G p.1 p.2.1 p.2.2.1 p.2.2.2
  let D := univ.filter fun p : Vertex × Vertex × Vertex × Vertex =>
    Contractible G p.1 p.2.1 p.2.2.1 p.2.2.2
  have member (x y a b) (h : Contractible G x y a b) : (x,y,a,b) ∈ D :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  let ⟨i,j,k,l,e⟩ := m.contract sup sep hn weight
  let ⟨p,hp,low⟩ := exists_min_image D score ⟨_,member i j k l e⟩
  have h : Contractible G p.1 p.2.1 p.2.2.1 p.2.2.2 := (mem_filter.mp hp).2
  ⟨_,_,_,_,h, fun _ _ h₀ u v _ _ hg h₁ =>
    let ⟨s,t,w⟩ := m.contract_of_good hg
    (h.same_cost h₀).symm.trans_le ((low _ (member u v s t w)).trans_eq (w.same_cost h₁))⟩

end T22.Split.Layers
