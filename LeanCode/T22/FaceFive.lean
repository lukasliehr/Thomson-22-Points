import T22.FacePeel

/-! Every edge between vertices of valence five is contractible in
a spherical triangulation of minimum valence five on at most 22
vertices. At least one such edge exists by double counting. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


namespace Mesh
variable (m : Mesh G)
include m

theorem five_edge (sup : Linked G (support G)) (sep : Separates G)
    (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (dx : (hood G x).card = 5) (dy : (hood G y).card = 5)
    (xy : G x y = true) : Good G x y := by
  have s : Surface G := ⟨m,sup,sep,low⟩
  refine ⟨xy,?_⟩
  intro w z wy zx xw yw xz yz
  apply Bool.eq_false_iff.mpr
  intro wz
  have q : Square G x y z w := ⟨xy,yz,m.rev wz,m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨A,h⟩ := make_side s (q.ring m)
  have a := h.ten s q dx dy
  have b := (h.complement m).ten s q dx dy
  have cnt := card_sdiff_add_card_eq_card h.part
  have bd := card_sdiff_add_card_eq_card (Side.perimeter s q)
  have cap : (support G).card ≤ 22 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [q.size m] at bd
  omega

theorem independent_hood (i : Vertex)
    (none : ∀ a ∈ A, ∀ b ∈ A, G a b = false) :
    2*(hood G i ∩ A).card ≤ (hood G i).card := by
  let X := hood G i ∩ A
  let Y := hood G i \ X
  have subX : X ⊆ hood G i := inter_subset_left
  have subY : Y ⊆ hood G i := sdiff_subset
  have deg (x) (hx : x ∈ X) : (hood G x ∩ Y).card = 2 := by
    have eq : hood G x ∩ Y = hood G x ∩ hood G i := by
      ext j
      simp only [Y,mem_inter,mem_sdiff]
      exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,fun t =>
        Bool.false_ne_true ((none x (mem_inter.mp hx).2 j (mem_inter.mp t).2).symm.trans (hood_mem.mp e.1))⟩⟩
    rw [eq,m.link_reg (subX hx)]
  have cnt (y) (hy : y ∈ Y) : (hood G y ∩ X).card ≤ 2 :=
    (card_le_card (inter_subset_inter (Subset.refl _) subX)).trans_eq (m.link_reg (subY hy))
  have le : X.card*2 ≤ Y.card*2 := by
    have h : (∑ x ∈ X, (hood G x ∩ Y).card) = X.card*2 := (sum_congr rfl deg).trans (by simp)
    rw [←h,m.reverse_edges]
    exact (sum_le_sum cnt).trans_eq (by simp)
  have hc := card_sdiff_add_card_eq_card subX
  change Y.card + X.card = _ at hc
  change 2 * X.card ≤ _
  omega

theorem pair_good (sup : Linked G (support G)) (sep : Separates G)
    (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ x y, Good G x y ∧ (hood G x).card = 5 ∧ (hood G y).card = 5 := by
  let S := small G
  have sub : S ⊆ support G := filter_subset _ _
  have ds (x) (hx : x ∈ S) : (hood G x).card = 5 := (mem_filter.mp hx).2
  have cap : (support G).card ≤ 22 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have bound : 12 ≤ S.card := by
    have h (i) (hi : i ∈ support G) :
        6 ≤ (hood G i).card + (if (hood G i).card = 5 then 1 else 0) :=
      by have := low i hi;split <;> omega
    have le := sum_le_sum h
    simp only [sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at le
    unfold S small
    omega
  by_contra hn
  have none (x) (a : x ∈ S) (y) (b : y ∈ S) : G x y = false :=
    Bool.eq_false_iff.mpr fun e =>
      hn ⟨x,y,m.five_edge sup sep low (ds x a) (ds y b) e,ds x a,ds y b⟩
  have sum (x) (a : x ∈ S) : (hood G x ∩ support G).card = 5 := by
    have ht : hood G x ⊆ support G := fun _ u => m.vertex (m.rev (hood_mem.mp u))
    rw [inter_eq_left.mpr ht,ds _ a]
  have eq : (∑ i ∈ support G, (hood G i ∩ S).card) = S.card*5 := by
    rw [m.reverse_edges]
    exact (sum_congr rfl sum).trans (by simp)
  have row (i) (_hi : i ∈ support G) :
      2*(hood G i ∩ S).card + (if i ∈ S then 5 else 0) ≤ (hood G i).card := by
    split
    · rename_i u
      have d : hood G i ∩ S = ∅ := eq_empty_of_forall_notMem fun j hj =>
        Bool.false_ne_true ((none i u j (mem_inter.mp hj).2).symm.trans (hood_mem.mp (mem_inter.mp hj).1))
      simp [d,ds _ u]
    · simp only [add_zero];exact m.independent_hood i none
  have t := sum_le_sum row
  have f : (support G).filter (· ∈ S) = S :=
    by rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [sum_add_distrib,← mul_sum,eq] at t
  rw [← sum_filter,f,sum_const,smul_eq_mul] at t
  omega

end Mesh
end T22.Split.Layers
#print axioms T22.Split.Layers.Mesh.pair_good
