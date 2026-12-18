import T22.SplitFocus

/-! Propagate the bound on valence-four vertices through all contractions.
The merged pivot replaces at least one of the minimum-degree endpoints.
Only the two marked neighbors can become new valence-four vertices. -/
noncomputable section
open Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

def fours (G : AdjTable) := (univ.filter fun i => (hood G i).card = 4).card
def isFour (G : AdjTable) (i : Vertex) : ℕ := if (hood G i).card = 4 then 1 else 0
def Budget (G : AdjTable) (k : ℕ) := Limited G ∧ fours G + k ≤ 26

variable {G H : AdjTable} {x y a b : Vertex}

theorem flags (G : AdjTable) : ∑ i, isFour G i = fours G :=
  by simp only [isFour,sum_boole,Nat.cast_id,fours]

theorem priority4 {x y a b v c d : ℕ}
    (sel : priority x y a b ≤ priority 4 v c d) (hx : 4 ≤ x)
    (hy : 4 ≤ y) (hv : v ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) :
    x = 4 ∨ y = 4 := by
  unfold priority at sel
  omega

theorem Contractible.has_four (h : Contractible G x y a b) (best : Best G x y)
    (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (high : Limited G) (pos : 0 < fours G) :
    (hood G x).card = 4 ∨ (hood G y).card = 4 :=
  let ⟨u,hu⟩ := card_pos.mp (show 0 < (univ.filter fun i => (hood G i).card = 4).card from pos)
  have eq := (mem_filter.mp hu).2
  let ⟨_,t⟩ := card_pos.mp (show 0 < (hood G u).card from by omega)
  let ⟨v,e⟩ := m.at_min sup sep hn (m.vertex (hood_mem.mp t)) (by omega)
    fun i hi => eq.trans_le (m.min i hi)
  let ⟨c,d,k⟩ := m.contract_of_good e
  have prior := best a b h.corners u v c d e k.corners
  have ⟨hx,hy⟩ := h.pivot_degree
  priority4 (c := (hood G c).card) (d := (hood G d).card) (v := (hood G v).card)
    (a := (hood G a).card) (b := (hood G b).card)
    (by simpa only [rank,eq] using prior) hx hy (high v) (high c) (high d)

theorem Contractible.pivots (h : Contractible G x y a b) :
    isFour (merge G x y) x + 1 ≤ isFour G x + isFour G y ∨
      (isFour (merge G x y) x = 0 ∧ isFour G x = 0 ∧ isFour G y = 0) :=
  have ⟨hx,hy⟩ := h.pivot_degree
  have he := h.head_size
  by unfold isFour; split_ifs <;> omega

theorem Contractible.change_fours (h : Contractible G x y a b) :
    fours (merge G x y) + isFour G x + isFour G y ≤
      fours G + isFour (merge G x y) x + 1 + 1 :=
  have point (i : Vertex) :
      isFour (merge G x y) i + (if i = x then isFour G x else 0) +
        (if i = y then isFour G y else 0) ≤
      isFour G i + (if i = x then isFour (merge G x y) x else 0) +
        (if i = a then 1 else 0) + (if i = b then 1 else 0) :=
    if ix : i = x then by simp [ix,h.distinct,add_comm] ; omega
    else if iy : i = y then by
      have z : isFour (merge G x y) y = 0 := by simp [isFour,hood,merge]
      simp [iy,h.distinct.symm,z] ; omega
    else
      have row := h.row_size ix iy
      if e : i = a ∨ i = b then
        have t : isFour (merge G x y) i ≤ 1 := by unfold isFour; split <;> omega
        have one : 1 ≤ (if i = a then 1 else 0) + (if i = b then 1 else 0) :=
          e.elim (fun z => by rw [if_pos z]; omega) (fun z => by rw [if_pos z]; omega)
        by simp only [if_neg ix,if_neg iy,add_zero]; omega
      else
        have eq : (hood (merge G x y) i).card = (hood G i).card :=
          by simpa only [if_neg e,add_zero] using row
        by simp [ix,iy,isFour,eq,show i ≠ a from fun h => e (.inl h),
          show i ≠ b from fun h => e (.inr h)]
  have e := sum_le_sum (s := univ) fun i _ => point i
  by simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,flags] using e

theorem Contractible.merge_budget {n : ℕ} (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (high : Budget G (n+1)) (hn' : n < 22)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    Budget (merge G x y) n :=
  have counts := h.change_fours
  have hf := high.2
  ⟨h.merge_limit best m sup sep hn high.1 weight,
   h.pivots.elim (fun e => by omega) fun e =>
    have z : ¬ 0 < fours G := fun p =>
      (h.has_four best m sup sep hn high.1 p).elim
       (fun hx => by have := e.2.1; simp [isFour,hx] at this)
       (fun hy => by have := e.2.2; simp [isFour,hy] at this)
    by omega⟩

end T22.Split.Layers

#print axioms T22.Split.Layers.Contractible.merge_budget
