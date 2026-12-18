import T22.SplitStrictShape
noncomputable section
namespace T22.Split.Layers
open Rank.Labels
variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}
namespace Contractible
variable (h : Contractible H u v a b)
include h
theorem selected_permit (eligible : Strict.Permit (merge H u v) n u) (rule : Pivot (fours (merge H u v)) n H u v) (best : Best H u v) (hn : n < 22) (size : (support (merge H u v)).card = n)
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Prefix n q) : 
    ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ¬Excluded (T22.Rank.Labels.edge q) i ∧
       Strict.Permit (T22.Rank.Labels.edge q) n i ∧
       ActiveCut (T22.Rank.Labels.edge q) i u v C ∧
       ∀ c, CountWitnesses (fours (T22.Rank.Labels.edge q)) n H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c) := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym merged_deleted
  have c := h.rename p
  have t : T22.Rank.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,?_,?_,fun k => ?_⟩
  · exact fun t => t.elim
      (fun e => h.no_shortcut best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
      (fun e => h.no_tie best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
  · apply Strict.Permit.move (p:=p) _ ep
    simpa only [p.apply_symm_apply] using eligible
  · rw [t]; exact c.active
  · rw [t]

    let r := exchange (p.symm u) (p.symm v) k
    have hr : ∀ i j, detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k i j =
        H (p (r i)) (p (r j)) := c.positions hv k
    have eq : fours (merge (pull H p) (p.symm u) (p.symm v)) = fours (merge H u v) :=
      by rw [←t];exact (T22.Split.counts (σ:=p) (f:=fun i => (hood (T22.Rank.Labels.edge q) i).card)
             (t:=fun i => (hood (merge H u v) i).card) (degree_rename ep)).1
    have rule' := eq.symm ▸ rule
    have ev : vertex n = p.symm v := by rw [← fresh,p.symm_apply_apply]
    refine ⟨⟨⟨r.trans p,hr⟩,Best.move (p := r.trans p) hr ?_⟩,Pivot.move (p:=r.trans p) hr ?_⟩
    all_goals cases k <;> simp only [ev,r,exchange,Equiv.trans_apply,if_false,if_true,
      Bool.false_eq_true,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply,
      p.apply_symm_apply] <;> first | exact best | exact best.swap | exact rule' | exact rule'.swap


end Contractible


end T22.Split.Layers

namespace T22.Split.Strict
open Layers Rank.Labels Finset
variable {H : AdjTable} {u v x y : Vertex} {n q : ℕ}

theorem Opens.advance {children : Graph → Prop} (w : Opens n q children)
    (hn : n < 22) (c : Contractible H u v x y) (best : Best H u v)
    (rule : Pivot (fours (merge H u v)) (n+1) H u v)
    (size : (support (merge H u v)).card=n)
    (same : Same (edge q) (merge H u v))
    (cap : Restrict.Bounds 3 0 (n+1) H) (forms : Form H) (lim : JointLimit 3 (n+1) H) :
    ∃ g, Same (edge g) H ∧ children g := by
  have high := permission c (Refined.lowerSeven cap) lim (forms _ _ _ _ c.corners best)
  obtain ⟨i,a,b,C,hi,live,per,cut,graphs⟩ := c.selected_permit high rule.forget_one best hn size same w.1
  have free := w.1.vacant hn size same
  obtain ⟨R,hc,test⟩ := w.2 free i hi live per
  obtain ⟨s,r,z,l,other,⟨eq,best'⟩,pv⟩ := pivot_choice hn cut graphs hc
  let L := SliceArc.mk free hn hi hc z l
  have sa := L.mark s (.inl rfl)
  have rb := L.mark r (.inr rfl)
  have ne : R.order.fn (vertex s) ≠ R.order.fn (vertex r) :=
    fun e => by
      have pos := congrArg (Layers.pos R) e
      rw [L.position (by omega : s < R.d),L.position l] at pos
      omega
  have shape := forms.move eq _ _ _ _ ⟨ne,sa.1,sa.2.1,rb.1,rb.2.1⟩ best'
  obtain ⟨g,t,m⟩ := test s r z l other best' (cap.budget.forget_one.pull eq) pv shape
  exact ⟨g,transfer t eq,m⟩

end T22.Split.Strict
#print axioms T22.Split.Strict.Opens.advance
