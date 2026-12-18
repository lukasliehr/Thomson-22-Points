import T22.Split17Tight

/-!
# Pruning preferred inverse splits before constructing their children

At most two degree-four vertices of the merged graph are the result of
lowered valence at one of the markers. If the parent already has three
fours, at least one four survives in the child. The priority comparison
therefore forces contraction at a degree-four endpoint. As the budget
gets tight, the markers must be among the parent's fours.
-/
noncomputable section
open Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

variable {G H : AdjTable} {x y a b : Vertex}

theorem Contractible.four_required (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (high : Limited G) (pos : 3 ≤ fours (merge G x y)) :
    (hood G x).card = 4 ∨ (hood G y).card = 4 :=
  have counts := h.change_fours
  have aux := h.pivots
  h.has_four best m sup sep hn high (by omega)

theorem Contractible.charge_markers (h : Contractible G x y a b) :
    fours (merge G x y) + isFour G x + isFour G y ≤
      fours G + isFour (merge G x y) x +
        isFour (merge G x y) a + isFour (merge G x y) b :=
  have point (i : Vertex) :
      isFour (merge G x y) i + (if i = x then isFour G x else 0) +
        (if i = y then isFour G y else 0) ≤
      isFour G i + (if i = x then isFour (merge G x y) x else 0) +
        (if i = a then isFour (merge G x y) a else 0) + (if i = b then isFour (merge G x y) b else 0) :=
    if ix : i = x then by simp [ix,h.distinct,add_comm] ; omega
    else if iy : i = y then by
      have z : isFour (merge G x y) y = 0 := by simp [isFour,hood,merge]
      simp [iy,h.distinct.symm,z] ; omega
    else
      have row := h.row_size ix iy
      if e : i = a ∨ i = b then
        have one : isFour (merge G x y) i ≤ (if i = a then isFour (merge G x y) a else 0) + (if i = b then isFour (merge G x y) b else 0) :=
          e.elim (fun z => by rw [if_pos z,z]; omega) (fun z => by rw [if_pos z,z]; omega)
        by simp only [if_neg ix,if_neg iy,add_zero]; omega
      else
        have eq : (hood (merge G x y) i).card = (hood G i).card :=
          by simpa only [if_neg e,add_zero] using row
        by simp [ix,iy,isFour,eq,show i ≠ a from fun h => e (.inl h),
          show i ≠ b from fun h => e (.inr h)]
  have e := sum_le_sum (s := univ) fun i _ => point i
  by simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,flags] using e


theorem Contractible.markers_required {n : ℕ} (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (cap : Budget G (n+1)) (small : n < 22) :
    fours (merge G x y) + n ≤ 24 + isFour (merge G x y) a + isFour (merge G x y) b :=
  have ch := h.charge_markers
  have bound := cap.2
  h.pivots.elim (fun e => by omega) fun e =>
    have z : ¬ 0 < fours G := fun p =>
      (h.has_four best m sup sep hn cap.1 p).elim
       (fun hx => by have := e.2.1; simp [isFour,hx] at this)
       (fun hy => by have := e.2.2; simp [isFour,hy] at this)
    by omega

theorem Contractible.saturated {n : ℕ} (h : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (cap : Budget G (n+1)) (small : n < 22)
    (sat : fours (merge G x y) + n = 26) :
    ((hood G x).card = 4 ∨ (hood G y).card = 4) ∧
    (hood (merge G x y) a).card = 4 ∧ (hood (merge G x y) b).card = 4 :=
  have z := h.markers_required best m sup sep hn cap small
  ⟨h.four_required best m sup sep hn cap.1 (by omega),
    by unfold isFour at z;split_ifs at z <;> omega⟩

end T22.Split.Layers
