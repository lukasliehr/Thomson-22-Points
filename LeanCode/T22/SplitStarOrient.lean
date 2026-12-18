import T22.SplitStar

/-! Orient the added degree-four vertex as the fresh label. This fixes
the direction once per contraction, before comparing any permutations. -/
noncomputable section
namespace T22.Split.Layers
open Finset T22.Rank.Labels
variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}
theorem Vacant.rename {G : AdjTable} (h : Vacant q n) (e : Same (edge q) G)
    (sym : ∀ i j, G i j = G j i) (hv : v ∉ support G) : ∃ p : Equiv.Perm Vertex,
    p (vertex n) = v ∧ ∀ i j, edge q i j = G (p i) (p j) := by
  obtain ⟨p,hp⟩ := e
  have t : p (vertex n) ∉ support G := by
    rw [← matches_support hp,mem_support]
    exact fun ⟨j,hj⟩ => Bool.false_ne_true ((h j).symm.trans ((edge_sym q _ _).trans hj))
  exact ⟨p.trans (Equiv.swap (p (vertex n)) v),Equiv.swap_apply_left _ _,
    fun i j => (hp i j).trans (away_swap G sym t hv _ _).symm⟩

namespace Contractible
variable (h : Contractible H u v a b)
include h
theorem selected_single (rule : Pivot (fours (merge H u v)) n H u v) (best : Best H u v) (hn : n < 22) 
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Vacant q n) (high : 3 ≤ fours (T22.Rank.Labels.edge q)) : 
    ∃ (i u v : Vertex) (C : Vertex → Bool), ¬Excluded (T22.Rank.Labels.edge q) i ∧
       ActiveCut (T22.Rank.Labels.edge q) i u v C ∧
       fours (T22.Rank.Labels.edge q) + n ≤ 24 + isFour (T22.Rank.Labels.edge q) u + isFour (T22.Rank.Labels.edge q) v ∧
       ∃ c, (hood (detached (T22.Rank.Labels.edge q) n i u v C c) (vertex n)).card = 4 ∧
       CountWitnesses (fours (T22.Rank.Labels.edge q)) n H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c) := by
  obtain ⟨p,fresh,ep⟩ := hq.rename e h.merged_sym merged_deleted
  have c := h.rename p
  have t : T22.Rank.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have count : fours (T22.Rank.Labels.edge q) = fours (merge H u v) :=
      (T22.Split.counts (σ:=p) (f:=fun i => (hood (T22.Rank.Labels.edge q) i).card)
       (t:=fun i => (hood (merge H u v) i).card) (degree_rename ep)).1
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),?_,?_,?_,?_⟩
  · exact fun t => t.elim
      (fun e => h.no_shortcut best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
      (fun e => h.no_tie best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
  · rw [t]; exact c.active
  · have see (x : Vertex) (hx : x=a ∨ x=b) :
        isFour (T22.Rank.Labels.edge q) (p.symm x) = five H x := by
      have v := h.common_val hx
      unfold isFour five
      rw [degree_rename ep,p.apply_symm_apply]
      split_ifs <;> omega
    rw [count,see a (.inl rfl),see b (.inr rfl)]
    exact rule.markers a b h.corners
  · rw [t]
    obtain ⟨k,kg⟩ : ∃ k, (hood H (p (exchange (p.symm u) (p.symm v) k (p.symm v)))).card = 4 :=
      (rule.endpoint (high.trans_eq count)).elim
        (fun l => ⟨false,by simpa [exchange] using l⟩)
        (fun l => ⟨true,by simpa [exchange] using l⟩)
    let r := exchange (p.symm u) (p.symm v) k
    have hr : ∀ i j, detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k i j =
        H (p (r i)) (p (r j)) := c.positions hv k
    have eq : fours (merge (pull H p) (p.symm u) (p.symm v)) = fours (merge H u v) :=
      by rw [←t];exact (T22.Split.counts (σ:=p) (f:=fun i => (hood (T22.Rank.Labels.edge q) i).card)
             (t:=fun i => (hood (merge H u v) i).card) (degree_rename ep)).1
    have rule' := eq.symm ▸ rule
    have ev : vertex n = p.symm v := by rw [← fresh,p.symm_apply_apply]
    have cc : (hood (detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k) (vertex n)).card = 4 :=
      (degree_rename (p:=r.trans p) hr _).trans (by rw [ev]; exact kg)
    refine ⟨k,cc,⟨⟨r.trans p,hr⟩,Best.move (p := r.trans p) hr ?_⟩,Pivot.move (p:=r.trans p) hr ?_⟩
    all_goals cases k <;> simp only [ev,r,exchange,Equiv.trans_apply,if_false,if_true,
      Bool.false_eq_true,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply,
      p.apply_symm_apply] <;> first | exact best | exact best.swap | exact rule' | exact rule'.swap


end Contractible

end T22.Split.Layers
#print axioms T22.Split.Layers.Contractible.selected_single
