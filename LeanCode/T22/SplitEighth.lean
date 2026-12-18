import T22.SplitSevenLimit
import T22.SplitFour

/-! The preferred contraction never increases the number of eights.
In particular a seven-valence cap is inherited at every order. -/
noncomputable section
namespace T22.Split.Layers
open Finset Rank.Labels

def eighth (G : AdjTable) (i : Vertex) : ℕ := if (hood G i).card = 8 then 1 else 0
def eights (G : AdjTable) := (univ.filter fun i => (hood G i).card = 8).card

theorem flags8 (G : AdjTable) : ∑ i, eighth G i = eights G :=
  by simp only [eighth,sum_boole,Nat.cast_id,eights]

variable {G : AdjTable} {x y a b : Vertex}
namespace Contractible
variable (h : Contractible G x y a b)
include h

theorem no_extra_eight (best : Best G x y) (m : Mesh G) (sup : Linked G (support G))
    (sep : Separates G) (hn : 6 < (support G).card) (cap : Limited G)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card)
    (top : (hood (merge G x y) x).card = 8) :
    (hood G x).card = 8 ∨ (hood G y).card = 8 := by
  have hs := h.head_size
  by_cases low : ∀ i ∈ support G, 5 ≤ (hood G i).card
  · obtain ⟨u,v,e,hu,hv⟩ := m.six_good sup sep hn low weight
    obtain ⟨c,d,alternative⟩ := m.contract_of_good e
    have cheaper := best a b h.corners u v c d e alternative.corners
    have lx := low x (m.vertex h.edge)
    have ly := low y (m.vertex (m.rev h.edge))
    have A := cap c
    have B := cap d
    unfold rank priority at cheaper
    omega
  · obtain ⟨i,not⟩ := not_forall.mp low
    obtain ⟨active,ne⟩ := Classical.not_imp.mp not
    have d : (hood G i).card=4 := by have := m.min i active;omega
    have pos : 0 < fours G := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,d⟩⟩
    have four := h.has_four best m sup sep hn cap pos
    omega

theorem eights_mono (best : Best G x y) (m : Mesh G) (sup : Linked G (support G))
    (sep : Separates G) (hn : 6 < (support G).card) (cap : Limited G)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    eights (merge G x y) ≤ eights G := by
  have pt (i : Vertex) :
      eighth (merge G x y) i + (if i = y then eighth G y else 0) ≤
        eighth G i + (if i = x then eighth G y else 0) := by
    by_cases ix : i=x
    · subst i
      have inc := h.no_extra_eight best m sup sep hn cap weight
      rw [if_neg h.distinct,if_pos rfl]
      unfold eighth
      split_ifs <;> omega
    by_cases iy : i=y
    · subst i
      have zero : eighth (merge G x y) y = 0 := by simp [eighth,hood,merge]
      simp [zero,ix]
    have limit := cap i
    have row := h.row_size ix iy
    simp only [if_neg ix,if_neg iy,add_zero]
    unfold eighth
    split_ifs <;> omega
  have e := sum_le_sum (s:=univ) fun i _ => pt i
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,flags8,add_le_add_iff_right] using e

theorem merge_seven (best : Best G x y) (m : Mesh G) (sup : Linked G (support G))
    (sep : Separates G) (hn : 6 < (support G).card) (cap : ∀ i, (hood G i).card ≤ 7)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∀ i, (hood (merge G x y) i).card ≤ 7 := by
  have max8 : Limited G := fun i => (cap i).trans (by decide)
  intro i
  have upper := h.merge_limit best m sup sep hn max8 weight i
  by_cases ix : i=x
  · subst i
    have inc := h.no_extra_eight best m sup sep hn max8 weight
    have := cap x
    have := cap y
    omega
  by_cases iy : i=y
  · simp [iy,hood,merge]
  exact (Nat.le_add_right _ _).trans ((h.row_size ix iy).trans_le (cap i))

end Contractible
end T22.Split.Layers
#print axioms T22.Split.Layers.Contractible.merge_seven
#print axioms T22.Split.Layers.Contractible.eights_mono
