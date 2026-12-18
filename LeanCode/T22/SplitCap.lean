import T22.SplitMinFive
import T22.SplitFamilies

/-! The preferred contraction never increases a maximum valence of eight.
An order-22 filter can therefore be applied before expanding parent rows. -/
noncomputable section
open Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

def Limited (G : AdjTable) := ∀ i, (hood G i).card ≤ 8

variable {G H : AdjTable} {x y a b : Vertex}

theorem Mesh.option (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (high : Limited G)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v, Mesh.Good G u v ∧
      ((hood G u).card = 4 ∨ ((hood G u).card = 5 ∧ (hood G v).card ≤ 7)) :=
  if h : ∀ i ∈ support G, 5 ≤ (hood G i).card then
    let ⟨u,v,e,hu,hv⟩ := m.small_good sup sep hn h high weight
    ⟨u,v,e,Or.inr ⟨hu,hv⟩⟩
  else
    let ⟨i,ht⟩ := not_forall.mp h
    let ⟨active,ne⟩ := Classical.not_imp.mp ht
    have d : (hood G i).card = 4 := by have := m.min i active; omega
    let ⟨j,e⟩ := m.at_min sup sep hn active (by omega)
      fun i hi => d.trans_le (m.min i hi)
    ⟨i,j,e,.inl d⟩

theorem priority_bound {x y a b u v c d : ℕ}
    (sel : priority x y a b ≤ priority u v c d) (hx : x ≤ 8)
    (hy : y ≤ 8) (hv : v ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8)
    (alt : u = 4 ∨ (u = 5 ∧ v ≤ 7)) : x + y ≤ 12 := by
  unfold priority at sel
  omega

theorem Contractible.merge_limit (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (high : Limited G)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    Limited (merge G x y) :=
  let ⟨u,v,e,alt⟩ := m.option sup sep hn high weight
  let ⟨c,d,k⟩ := m.contract_of_good e
  have rank := best a b h.corners u v c d e k.corners
  have small := priority_bound rank (high x) (high y) (high v) (high c) (high d) alt
  fun i =>
    if ix : i = x then by rw [ix];have := h.head_size;omega
    else if iy : i = y then by simp [iy,hood,merge]
    else (Nat.le_add_right _ _).trans ((h.row_size ix iy).trans_le (high _))

end T22.Split.Layers
#print axioms T22.Split.Layers.Contractible.merge_limit
