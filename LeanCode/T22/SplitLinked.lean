import T22.SplitReduce

/-! Recover connectedness of every contraction stack even if no contact
drawing was specified. This allows a fresh choice of parent at each order. -/
noncomputable section
namespace T22.Split.Layers
open Finset T22.Rank.Labels

theorem oct_route : ∀ i j : Vertex, i.val < 6 → j.val < 6 →
    ∃ k, octahedral i k = true ∧ octahedral k j = true := by decide +kernel

theorem oct_link {H : AdjTable} (h : Same octahedral H) :
    Linked H (support H) :=
  let ⟨p,ep⟩ := h
  have low (i : Vertex) (hi : i ∈ support H) : (p.symm i).val < 6 :=
    let ⟨j,hj⟩ := mem_support.mp hi
    have a : octahedral (p.symm i) (p.symm j) = true :=
      (ep _ _).trans (by simp only [p.apply_symm_apply,hj])
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1
  fun P cl i hi pi j hj =>
    let ⟨k,a,b⟩ := oct_route (p.symm i) (p.symm j) (low i hi) (low j hj)
    have e : H i (p k) = true := by simpa only [ep,p.apply_symm_apply] using a
    have f : H (p k) j = true := by simpa only [ep,p.apply_symm_apply] using b
    have hk : p k ∈ support H := mem_support.mpr ⟨j,f⟩
    cl _ _ hk hj f (cl _ _ hi hk e pi)

theorem Contractible.lift_link {H : AdjTable} {u v a b : Vertex}
    (h : Contractible H u v a b) (prev : Linked (merge H u v) (support (merge H u v))) :
    Linked H (support H) :=
  fun P cl i hi pi j hj =>
    have hu := mem_support.mpr (show ∃ z, H u z = true from ⟨v,h.edge⟩)
    have hvu := (h.sym v u).trans h.edge
    have hv := mem_support.mpr (show ∃ z, H v z = true from ⟨u,hvu⟩)
    have e (k) : P (fold u v k) ↔ P k :=
      if he : k = v then
        have z : P u ↔ P v := ⟨cl _ _ hu hv h.edge,cl _ _ hv hu hvu⟩
        by simpa only [he,fold,if_true] using z
      else by simp only [fold,if_neg he]
    have c : ClosedOn (merge H u v) (support (merge H u v)) P :=
      fun x y _ _ xy px =>
        let ⟨s,t,st,eqs,eqt⟩ := h.pull_edge xy
        have hs : s ∈ support H := mem_support.mpr ⟨_,st⟩
        have ht : t ∈ support H := mem_support.mpr ⟨_,(h.sym t s).trans st⟩
        eqt ▸ (e t).mpr (cl _ _ hs ht st ((e s).mp (eqs.symm ▸ px)))
    (e j).mp (prev _ c _ (h.subset_fold hi) ((e i).mpr pi) _ (h.subset_fold hj))

theorem Stack.linked {n : ℕ} {H : AdjTable} (s : Stack n H) :
    Linked H (support H) := by
  induction s with
  | oct h => exact oct_link h
  | contract c _ _ ih => exact c.lift_link ih

end T22.Split.Layers
